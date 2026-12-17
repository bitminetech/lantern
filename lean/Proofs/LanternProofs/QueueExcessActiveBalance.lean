import LanternReference.QueueExcessActiveBalance

namespace Lantern.Reference.QueueExcessActiveBalance

open Lantern.Contract Lantern.Models
open EthLib.Consensus (queueExcessActiveBalance appendWithinLimit getBalance getValidator BeaconState)
open EthLib.Serialization.Ssz (withinBound)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {a : Args} {m f g b : Memory} {i j : Nat} {q : Address}

theorem minimum (p : Preset) :
    (NodePending.toEthLibPreset p).MIN_ACTIVATION_BALANCE = UInt64.ofNat threshold := by
  cases p <;> decide

theorem Entry.bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.pos < 2^64 ∧ a.balance < 2^64 ∧ a.count+1 < 2^63 ∧
    a.state+8 ≤ valRef a ∧ valRef a+16 = header a ∧ header a+16 ≤ base a ∧
    base a+24 ≤ src a ∧ src a+128 ≤ cell a ∧ cell a+8 ≤ a.state+a.start ∧
    a.start ≤ offset a ∧ offset a ≤ a.next ∧ a.next ≤ a.extent ∧
    a.next < 2^64 ∧ a.state+a.start ≤ dst a ∧ dst a + room a = a.state+a.next := by
  have pos : a.pos < 2^64 := by rw [← he.indexEq];exact QueueExcessActiveBalance.u64At_lt ..
  have bal : a.balance < 2^64 := by rw [← he.balanceEq];exact QueueExcessActiveBalance.u64At_lt ..
  have next : a.next < 2^64 := by rw [← he.nextEq];exact QueueExcessActiveBalance.u64At_lt ..
  have layout : 24 ≤ balRef (shape a) ∧ balRef (shape a)+16 ≤ head (shape a) ∧
      head (shape a)+24 ≤ NodePending.fixedBytes a.preset a.fork := by
    rcases he.era with h | h | h <;> unfold shape <;> rw [h] <;> cases a.preset <;> decide
  have sf := he.stateFit
  have := he.fixed
  have := he.valid
  have := he.registry
  have := he.balances
  have := he.live
  have := he.fits
  unfold Fits at sf
  unfold valRef header base src cell dst room
  unfold offset at *
  omega

theorem enough (he : Entry m a) :
    space a ↔ a.count >>> (shape a).bits = 0 ∧ 192 ≤ room a := by
  have := he.bounds
  have eq : limit a = if a.fork = .gloas then none else some 134217728 := by
    unfold limit
    cases a.fork <;> cases a.preset <;> decide
  rw [space,eq,Nat.shiftRight_eq_div_pow]
  unfold shape
  cases a.fork <;> cases a.preset <;> simp [Shape.bits,withinBound] <;> omega

theorem shiftNat (he : Entry m a) :
    addr a.count >>> (shape a).bits = addr (a.count >>> (shape a).bits) := by
  have := he.bounds.2.2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega))]

theorem shifted (he : Entry m a) :
    addr (a.count >>> (shape a).bits) = 0 ↔ a.count >>> (shape a).bits = 0 := by
  have := he.bounds.2.2.2.1
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega))]
  rfl

theorem Entry.roomEq (he : Entry m a) : addr a.next - addr (offset a) = addr (room a) := by
  have : room a + offset a = a.next := Nat.sub_add_cancel he.live
  rw [← this]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]


theorem Entry.space (he : Entry m a) (ok : Good a) : dst a+192 ≤ a.state+a.extent := by
  have := he.bounds
  have := ok.fits.2
  omega

theorem Entry.written (he : Entry m a) (w : Writable a q) : Within a.state a.extent q := by
  have := he.bounds
  have := he.space w.1
  rcases w.2 with h|h|h <;> simp only [Within,prevCount] at h ⊢ <;> omega

theorem Good.count (ok : Good a) (h : Within (base a + 8) 8 q) : Writable a q :=
  ⟨ok,.inl h⟩
theorem Good.balance (ok : Good a) (h : Within (cell a) 8 q) : Writable a q :=
  ⟨ok,.inr (.inl h)⟩
theorem Good.data (ok : Good a) (hi : i < 24) (h : Within (dst a + 8*i) 8 q) : Writable a q :=
  ⟨ok,.inr (.inr (by unfold Within at *;omega))⟩

theorem postError (nz : threshold < a.balance) (no : ¬space a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_right (fun h => no (h nz))]
  exact ⟨rfl,rfl⟩

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  have res := h.1
  unfold result at res
  split at res
  · exact (bad res.1).elim
  · rw [res.2];simp

private theorem outside {x y : Nat} (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


/-- The queue entry is built one word at a time using the pre-call validator. -/
def word (m : Memory) (a : Args) (i : Nat) : Nat :=
  if i < 10 then u64At m (src a + 8*i)
  else if i = 10 then a.balance - threshold else if i = 11 then 192 else 0

structure Filled (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  count : HoldsU64 f (base a+8) (a.count+1)
  bal : u64At f (cell a) = threshold
  data : ∀ j, j < i → u64At f (dst a+8*j) = word m a j

theorem start (he : Entry m a) (ok : Good a)
    (cnt : Write m (base a+8) (a.count+1) b) (bal : Write b (cell a) threshold f) :
    Filled m a 0 f := by
  have := he.bounds
  exact ⟨fun q h => (bal.frame q (fun z => h (ok.balance z))).trans
    (cnt.frame q (fun z => h (ok.count z))),⟨cnt.holds.1,
      (outside (by unfold Fits;omega) (by omega) bal.frame).trans cnt.holds.2⟩,bal.holds.2,by simp⟩

theorem Filled.valEq (h : Filled m a i f) (he : Entry m a) :
    u64At f (valRef a) = a.vals := by
  have := he.bounds
  rw [← he.valsEq]
  apply readCongr
  intro k hk
  apply h.frame
  intro w
  rcases w.2 with hw|hw|hw <;> unfold Within at hw <;>
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hw <;> (try unfold prevCount at hw) <;> omega

theorem Filled.next (h : Filled m a i f) (he : Entry m a) (ok : Good a)
    (lt : i < 24) (w : Write f (dst a + 8*i) (word m a i) g) : Filled m a (i+1) g := by
  have := he.bounds
  have := he.space ok
  refine ⟨fun q n => (w.frame q (fun b => n (ok.data lt b))).trans (h.frame q n),
    ⟨h.count.1,?_⟩,?_,?_⟩
  · exact (outside (by unfold Fits;omega) (by omega) w.frame).trans h.count.2
  · exact (outside (by unfold Fits;omega) (by omega) w.frame).trans h.bal
  intro j hj
  by_cases same : j = i
  · subst j;exact w.holds.2
  exact (outside (by unfold Fits;omega) (by omega) w.frame).trans (h.data j (by omega))

theorem Filled.copy (h : Filled m a i f) (he : Entry m a) (ok : Good a)
    (lt : i < 10) (w : Write f (dst a+8*i) (u64At f (src a+8*i)) g) : Filled m a (i+1) g := by
  apply h.next he ok (by omega)
  rw [word,ite_eq_left lt]
  have := he.bounds
  have eq : u64At f (src a+8*i) = u64At m (src a+8*i) := by
    apply readCongr
    intro k hk
    apply h.frame
    intro hw
    rcases hw.2 with z|z|z <;> unfold Within at z <;>
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z <;> (try unfold prevCount at z) <;> omega
  rw [← eq];exact w


private def sigMem : Memory := fun q => if q = 0 then 192 else 0

private theorem signature (h : Filled m a 24 f) : (Vector.ofFn (n := 96) fun i => byteAt f (dst a + 88 + i.val)) =
      EthLib.Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY := by
    have known : (Vector.ofFn (n := 96) fun i => byteAt sigMem (0+i.val)) =
        EthLib.Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY := by
      apply Vector.ext
      intro j hj
      simp only [Vector.getElem_ofFn,EthLib.Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY,
        EthLib.Cryptography.Bls.G2.infinityBytes,Vector.getElem_set,Vector.getElem_replicate]
      by_cases hz : j = 0
      · subst j;rfl
      have ne : addr (0+j) ≠ 0 := by
        rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        simpa using hz
      simp only [byteAt,sigMem,ite_eq_right ne,ite_eq_right (Ne.symm hz)];rfl
    have words : ∀ k : Fin 12, u64At sigMem (8*k.val) = if k.val = 0 then 192 else 0 := by
      intro k
      by_cases z : k.val = 0
      · rw [z];rfl
      rw [ite_eq_right z]
      change _ = u64At (fun _ => 0) 0
      apply readCongr
      intro j hj
      have nz : addr (8*k.val+j) ≠ 0 := by
        rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (0 : BitVec 64).toNat = 0 from rfl]
        omega
      exact ite_eq_right nz
    refine Eq.trans ?_ known
    apply congrArg Vector.ofFn
    funext i
    have eq : u64At f (dst a+8*(11+i.val/8)) = u64At sigMem (8*(i.val/8)) := by
      rw [h.data _ (by omega),word,ite_eq_right (by omega),ite_eq_right (by omega),
        words ⟨i.val/8, by omega⟩]
      simp
    have z := eqBytes eq (i.val%8) (by omega)
    rw [show dst a+8*(11+i.val/8)+i.val%8 = dst a+88+i.val by omega,
        show 8*(i.val/8)+i.val%8 = 0+i.val by omega] at z
    exact congrArg UInt8.ofBitVec z

private theorem record (h : Filled m a 24 f) (v : EthLib.Consensus.Validator) (key : Key m a v) :
    pending f (dst a) = ⟨v.pubkey,v.withdrawalCredentials,UInt64.ofNat (a.balance-threshold),
      EthLib.Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY,0⟩ := by
  have bytes (i : Nat) (hi : i < 80) : byteAt f (dst a+i) = byteAt m (src a+i) := by
    have eq := h.data (i/8) (by omega)
    rw [word,ite_eq_left (by omega)] at eq
    have z := eqBytes eq (i%8) (by omega)
    rw [show dst a+8*(i/8)+i%8 = dst a+i by omega,show src a+8*(i/8)+i%8 = src a+i by omega] at z
    exact congrArg UInt8.ofBitVec z
  have sig := signature h
  have amt : u64At f (dst a+80) = a.balance-threshold := by
    simpa only [word,show 8*10 = 80 from rfl,show ¬(10:Nat)<10 by decide,ite_false,ite_true] using h.data 10 (by decide)
  have slot : u64At f (dst a+184) = 0 := by
    simpa [word] using h.data 23 (by decide)
  have pk : (Vector.ofFn (n := 48) fun i => byteAt f (dst a+i.val)) =
      Vector.ofFn fun i => byteAt m (src a+i.val) := by
    apply congrArg Vector.ofFn
    funext i
    exact bytes _ (by omega)
  have cred : (Vector.ofFn (n := 32) fun i => byteAt f (dst a+48+i.val)) =
      Vector.ofFn fun i => byteAt m (src a+48+i.val) := by
    apply congrArg Vector.ofFn
    funext i
    rw [Nat.add_assoc,Nat.add_assoc]
    exact bytes _ (by omega)
  unfold ProcessDepositRequest.pending
  rw [pk,cred,amt,sig,slot,key.1,key.2];rfl

theorem unchanged (he : Entry m a) (no : ¬threshold < a.balance) : Post m a 0 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_left (show sufficient a from fun h => (no h).elim)]
  refine ⟨rfl,?_⟩
  intro st era v hb _ _ sz
  have hp := he.bounds
  have get : getBalance st (UInt64.ofNat a.pos) = .ok (UInt64.ofNat a.balance) := by
    unfold getBalance
    rw [UInt64.toNat_ofNat_of_lt' hp.2.1,hb]
  have low : ¬ (NodePending.toEthLibPreset a.preset).MIN_ACTIVATION_BALANCE < UInt64.ofNat a.balance := by
    rw [minimum,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' hp.2.2.1,
      UInt64.toNat_ofNat_of_lt' (by decide : threshold < 2^64)]
    exact no
  refine ⟨st,?_,?_,?_,?_⟩
  · unfold queueExcessActiveBalance
    rw [get]
    simp only [bind,Except.bind,ite_eq_right low];rfl
  · rw [he.balanceEq];exact hb
  · rw [ite_eq_right no]
  · rw [sz];exact ⟨by omega,he.countEq⟩

theorem Filled.finish (h : Filled m a 24 f) (he : Entry m a) (ok : Good a) : Post m a 0 f := by
  refine ⟨?_,h.frame⟩
  rw [result,ite_eq_left (show sufficient a from fun _ => ok.fits)]
  refine ⟨rfl,?_⟩
  intro st era v hb hv key sz
  have hp := he.bounds
  have ix := UInt64.toNat_ofNat_of_lt' hp.2.1
  have get : getBalance st (UInt64.ofNat a.pos) = .ok (UInt64.ofNat a.balance) := by
    unfold getBalance;rw [ix,hb]
  have val : getValidator st (UInt64.ofNat a.pos) = .ok v := by
    unfold getValidator;rw [ix,hv]
  have high : (NodePending.toEthLibPreset a.preset).MIN_ACTIVATION_BALANCE < UInt64.ofNat a.balance := by
    rw [minimum,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' hp.2.2.1,
      UInt64.toNat_ofNat_of_lt' (by decide : threshold < 2^64)]
    exact ok.excess
  have lim : withinBound (EthLib.Serialization.Ssz.forkLimit .glamsterdam
      (forkToEthLib a.fork) (NodePending.toEthLibPreset a.preset).PENDING_DEPOSITS_LIMIT.toNat none)
      ((st.pendingDeposits era).data.size + 1) = true := by
    rw [sz];exact ok.fits.1
  have inside : a.pos < st.balances.data.size := by
    apply Classical.byContradiction
    intro bad
    rw [Array.getElem?_eq_none (by omega)] at hb
    contradiction
  have amount : UInt64.ofNat a.balance - (NodePending.toEthLibPreset a.preset).MIN_ACTIVATION_BALANCE =
      UInt64.ofNat (a.balance-threshold) := by
    rw [minimum]
    have := ok.excess
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub,UInt64.toNat_ofNat_of_lt' hp.2.2.1,
      UInt64.toNat_ofNat_of_lt' (by decide : threshold < 2^64),
      UInt64.toNat_ofNat_of_lt' (by omega : a.balance - threshold < 2^64)]
    omega
  unfold queueExcessActiveBalance
  rw [get]
  simp only [bind,Except.bind,high,ite_true,val,appendWithinLimit,dite_eq_left lim,BeaconState.setBalance,
    ix,dite_eq_left inside]
  refine ⟨_,rfl,?_,?_,?_⟩
  · simp [BeaconState.putBalance,inside,h.bal,minimum]
  · rw [ite_eq_left ok.excess,record h v key,← amount];rfl
  · simp only [Array.size_push,sz]
    exact h.count

end Lantern.Reference.QueueExcessActiveBalance
