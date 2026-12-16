import LanternReference.ProcessDepositRequest

namespace Lantern.Reference.ProcessDepositRequest
open Lantern.Models Lantern.Contract
open EthLib.Consensus (recordDepositRequestsStart processDepositRequest addPendingDeposit appendWithinLimit)

set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

variable {m b f : Memory} {a : Args} {i j k n p : Nat}

theorem off (a : Args) : head (shape a) = AppendPendingDeposit.field a.toArgs := by
  unfold head shape AppendPendingDeposit.field NodePending.depositsRef
  cases a.preset <;> cases a.fork <;> rfl

theorem first (a : Args) : (shape a).first = true ↔
    .pectra ≤ forkToEthLib a.fork ∧ forkToEthLib a.fork < .fusaka := by
  unfold shape
  cases a.preset <;> cases a.fork <;> decide

theorem limits (he : Entry m a) :
    104 ≤ head (shape a) ∧ head (shape a)+24 ≤ a.start ∧ head (shape a)%8 = 0 ∧
    destOff a ≤ a.next ∧ a.next ≤ a.extent ∧ a.state+a.extent ≤ 2^64 ∧ a.count < 2^63 := by
  have hl : 104 ≤ head (shape a) := by cases shape a <;> decide
  have h := he.input.bounds
  rw [off] at *
  unfold destOff
  omega

theorem enough (he : Entry m a) :
    sufficient a ↔ a.count >>> (shape a).bits = 0 ∧ 192 ≤ room a := by
  have := (limits he).2.2.2.2.2.2
  change AppendPendingDeposit.allowed a.toArgs = true ∧ 192 ≤ room a ↔ _
  rw [AppendPendingDeposit.allowed_eq,Nat.shiftRight_eq_div_pow]
  change (a.fork = .gloas ∨ a.count < 134217728) ∧ 192 ≤ room a ↔ _
  unfold shape
  cases a.fork <;> cases a.preset <;> simp [Shape.bits] <;> omega

def expected (m : Memory) (a : Args) := if update m a then index m a else prior m a

private theorem startIndex (m : Memory) (a : Args) (s : StateAt a)
    (era : .pectra ≤ forkToEthLib a.fork) (before : forkToEthLib a.fork < .hegota)
    (h : s.depositRequestsStartIndex ⟨era,before⟩ = UInt64.ofNat (prior m a)) :
    let t := recordDepositRequestsStart s (request m a).index
    t.pendingDeposits era = s.pendingDeposits era ∧ t.slot = s.slot ∧
    (t.depositRequestsStartIndex ⟨era,before⟩).toNat = expected m a := by
  have pr : (UInt64.ofNat (prior m a)).toNat = prior m a :=
    Nat.mod_eq_of_lt (u64At_lt ..)
  have ix : (request m a).index.toNat = index m a := Nat.mod_eq_of_lt (u64At_lt ..)
  have eq : UInt64.ofNat (prior m a) = EthLib.Consensus.UNSET_DEPOSIT_REQUESTS_START_INDEX ↔
      prior m a = 2^64-1 := by
    constructor
    · intro z;rw [← pr,z];rfl
    · intro z;rw [z];rfl
  dsimp only
  unfold recordDepositRequestsStart expected update
  split
  · next hf =>
    rw [h]
    split
    · next hp => rw [ite_eq_left ⟨(first a).mpr hf,eq.mp hp⟩]; exact ⟨rfl,rfl,ix⟩
    · next hp => rw [ite_eq_right (fun z => hp (eq.mpr z.2)),h,pr]; exact ⟨rfl,rfl,rfl⟩
  · next hf => rw [ite_eq_right (fun z => hf ((first a).mp z.1)),h,pr];exact ⟨rfl,rfl,rfl⟩

theorem matchesResult (ok : sufficient a)
    (nc : HoldsU64 f (prevCount a) (a.count+1))
    (ni : HoldsU64 f (indexPtr a) (expected m a))
    (row : pending f (prev a) = ⟨(request m a).pubkey,(request m a).withdrawalCredentials,
      (request m a).amount,(request m a).signature,UInt64.ofNat (slot m a)⟩) :
    Matches m a f := by
  intro s era before sz hslot priorEq
  let t := recordDepositRequestsStart s (request m a).index
  obtain ⟨queue,cur,idx⟩ := startIndex m a s era before priorEq
  have lim : EthLib.Serialization.Ssz.withinBound (AppendPendingDeposit.limit a.toArgs)
      ((t.pendingDeposits era).data.size + 1) = true := by
    unfold t
    rw [queue,sz]
    exact ok.1
  unfold ref processDepositRequest addPendingDeposit appendWithinLimit
  dsimp only
  change EthLib.Serialization.Ssz.withinBound (EthLib.Serialization.Ssz.forkLimit .glamsterdam
    (forkToEthLib a.fork) (NodePending.toEthLibPreset a.preset).PENDING_DEPOSITS_LIMIT.toNat none)
    ((t.pendingDeposits era).data.size + 1) = true at lim
  unfold t at lim
  rw [dite_eq_left lim]
  refine ⟨_,rfl,?_,?_,?_⟩
  · change (t.pendingDeposits era).data.push ⟨_,_,_,_,t.slot⟩ = _
    unfold t
    rw [queue,cur,hslot,row]
  · change HoldsU64 f (prevCount a) ((t.pendingDeposits era).data.push _).size
    unfold t
    rw [Array.size_push,queue,sz]
    exact nc
  · change HoldsU64 f (indexPtr a) (t.depositRequestsStartIndex ⟨era,before⟩).toNat
    unfold t
    rw [idx]
    exact ni

theorem postError (h : ¬sufficient a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem rollback {status : Nat} (h : result m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  unfold result at h
  split at h
  · exact (bad h.1).elim
  · exact fun q _ => congrFun h.2 q

theorem headerEq (he : Entry m a) : u64At m (base a) = a.start ∧
    u64At m (prevCount a) = a.count ∧ u64At m (base a+16) = a.next := by
  unfold prevCount base
  rw [off]
  exact ⟨he.input.startEq,he.input.countEq,he.input.nextEq⟩

theorem wrap (v : Nat) (h : v < 2^64) : addr v + 1#64 = 0 ↔ v = 2^64-1 := by
  rw [show (1#64) = addr 1 from rfl,← BitVec.ofNat_add,← BitVec.toNat_inj,BitVec.toNat_ofNat]
  change (v+1) % 2^64 = 0 ↔ _
  omega

theorem shiftNat (he : Entry m a) :
    addr a.count >>> (shape a).bits = addr (a.count >>> (shape a).bits) := by
  have := (limits he).2.2.2.2.2.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega))]

theorem shifted (he : Entry m a) :
    addr (a.count >>> (shape a).bits) = 0 ↔ a.count >>> (shape a).bits = 0 := by
  have := (limits he).2.2.2.2.2.2
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega))]
  rfl

structure Bounds (a : Args) : Prop where
  lo : a.state+56 ≤ indexPtr a
  before : indexPtr a+56 = prevCount a
  after : prevCount a+16 ≤ prev a
  high : prev a+192 ≤ a.state+a.extent
  lim : a.state+a.extent ≤ 2^64
  fit : a.deposit+192 ≤ 2^64
  apart : Apart a.state a.extent a.deposit 192
  out : Apart a.out 8 a.state a.extent

theorem bounds (he : Entry m a) (ok : sufficient a) : Bounds a := by
  have h := limits he
  have roomOk := ((enough he).mp ok).2
  unfold room at roomOk
  refine ⟨?_,?_,?_,?_,he.input.stateFit,he.input.depositFit,he.input.separate,he.apart⟩ <;>
    simp only [prev,indexPtr,prevCount,base,destOff] at * <;> omega

def Mutable (a : Args) (p n : Nat) := a.state ≤ p ∧ p+n ≤ a.state+a.extent
def Inside (a : Args) (p n : Nat) :=
  Mutable a p n ∨ (a.deposit ≤ p ∧ p+n ≤ a.deposit+192)

theorem Mutable.inside (h : Mutable a p n) : Inside a p n := .inl h
theorem Mutable.wr (h : Mutable a p n) (q : Address) (hq : Within p n q) : Writable a q := by
  right
  unfold Mutable Within at *
  omega

theorem Inside.fits (h : Inside a p n) (he : Entry m a) : Fits p n := by
  have := he.input.stateFit
  have := he.input.depositFit
  unfold Fits Inside Mutable at *
  omega

theorem Inside.rd (h : Inside a p n) (q : Address) (hq : Within p n q) : Readable a q := by
  unfold Inside Mutable Readable Within at *
  omega

theorem Inside.atByte (h : Inside a p n) (he : Entry m a) (hi : i < n) :
    Readable a (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  apply h.rd
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mutable.fits (h : Mutable a p n) (he : Entry m a) : Fits p n := h.inside.fits he

theorem Mutable.atByte (h : Mutable a p n) (he : Entry m a) (hi : i < n) :
    Writable a (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  apply h.wr
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem fixedInside (he : Entry m a) {p} (hp : a.state ≤ p ∧ p+8 ≤ base a+24) :
    Mutable a p 8 := by
  have := limits he
  unfold base at hp
  unfold Mutable
  unfold destOff at *
  omega

theorem prevInside (h : Bounds a) (hi : i+n ≤ 192) :
    Mutable a (prev a+i) n := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  unfold Mutable
  omega

theorem currInside (a : Args) (hi : i+n ≤ 192) :
    Inside a (a.deposit+i) n := by right;omega

theorem samePrior {m' : Memory} (he : Entry m a)
    (h : ∀ q, Readable a q → m q = m' q) : prior m a = prior m' a := by
  have := limits he
  have hi : Mutable a (indexPtr a) 8 := fixedInside he (by unfold base indexPtr;omega)
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h
  unfold addr;rw [BitVec.ofNat_add]
  exact hi.inside.atByte he hj

theorem preserve {v w} (h : HoldsU64 b p v) (hp : Fits p 8) (sep : Apart p 8 w n)
    (fr : ∀ q, ¬Within w n q → f q = b q) : HoldsU64 f p v := by
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro x hx
  apply fr
  unfold Fits Apart Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


structure Prefix (m : Memory) (a : Args) (i v : Nat) (b : Memory) : Prop where
  cnt : HoldsU64 b (prevCount a) (a.count+1)
  idx : HoldsU64 b (indexPtr a) v
  copied : ∀ x < i, b (addr (prev a+x)) = m (addr (a.deposit+x))
  frame : ∀ q, ¬Within (prevCount a) 8 q → ¬Within (prev a) i q →
    ¬(update m a ∧ Within (indexPtr a) 8 q) → b q = m q

variable {v : Nat}

theorem start (hb : Bounds a) (w : Write m (prevCount a) (a.count+1) b) :
    Prefix m a 0 (prior m a) b := by
  rcases hb with ⟨_,_,_,_,_,_,_,_⟩
  exact ⟨w.holds,preserve (v := prior m a) ⟨u64At_lt ..,rfl⟩
    (by unfold Fits;omega) (by unfold Apart;omega) w.frame,by simp,fun q h _ _ => w.frame q h⟩

theorem Prefix.source (h : Prefix m a i v b) (hb : Bounds a) {x : Nat} (hi : i ≤ 184) (hx : x < 192) :
    b (addr (a.deposit+x)) = m (addr (a.deposit+x)) := by
  rcases hb with ⟨_,_,_,_,_,_,sep,_⟩
  unfold Apart at sep
  apply h.frame <;> simp only [Within,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a.deposit+x < 2^64 by omega)] <;> omega

theorem Prefix.sourceWord (h : Prefix m a i v b) (hb : Bounds a) (hi : i+8 ≤ 192) :
    u64At b (a.deposit+i) = u64At m (a.deposit+i) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro x hx
  rw [Nat.add_assoc]
  exact h.source hb (by omega) (by omega)

theorem Prefix.slotWord (h : Prefix m a i v b) (hb : Bounds a) (hi : i ≤ 184) :
    u64At b (a.state+48) = slot m a := by
  rcases hb with ⟨_,_,_,_,_,_,_,_⟩
  apply GetMaxPayloadGasLimit.u64At_congr
  intro x hx
  apply h.frame <;> simp only [Within,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a.state+48+x < 2^64 by omega)] <;> omega

theorem Prefix.copy (h : Prefix m a i v b) (hb : Bounds a) (hi : i+n ≤ 184)
    (val : ∀ x < n, f (addr (prev a+i+x)) = m (addr (a.deposit+i+x)))
    (fr : ∀ q, ¬Within (prev a+i) n q → f q = b q) :
    Prefix m a (i+n) v f := by
  rcases hb with ⟨_,_,_,_,_,_,_,_⟩
  refine ⟨preserve h.cnt ?_ ?_ fr,preserve h.idx ?_ ?_ fr,?_,?_⟩
  · unfold Fits;omega
  · unfold Apart;omega
  · unfold Fits;omega
  · unfold Apart;omega
  · intro x hx
    by_cases lt : x < i
    · refine (fr _ ?_).trans (h.copied x lt)
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa only [Nat.add_assoc,Nat.add_sub_of_le (show i ≤ x by omega)] using val (x-i) (by omega)
  · intro q l d r
    unfold Within at *
    exact (fr q (by omega)).trans (h.frame q l (by unfold Within;omega) r)

theorem Prefix.copyWord (h : Prefix m a i v b) (hb : Bounds a) (hi : i+8 ≤ 184)
    (w : Write b (prev a+i) (u64At b (a.deposit+i)) f) :
    Prefix m a (i+8) v f :=
  h.copy hb hi (AppendPendingDeposit.eqBytes (w.holds.2.trans (h.sourceWord hb (by omega)))) w.frame

theorem Prefix.updateIndex (h : Prefix m a i (prior m a) b) (hb : Bounds a) (hi : i ≤ 184)
    (yes : update m a) (w : Write b (indexPtr a) (index m a) f) :
    Prefix m a i (expected m a) f := by
  rcases hb with ⟨_,_,_,_,_,_,_,_⟩
  rw [expected,ite_eq_left yes]
  refine ⟨preserve h.cnt (by unfold Fits;omega) (by unfold Apart;omega) w.frame,w.holds,?_,?_⟩
  · intro x hx
    refine (w.frame _ ?_).trans (h.copied x hx)
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact fun q l d r => (w.frame q (fun hw => r ⟨yes,hw⟩)).trans (h.frame q l d r)

theorem Prefix.skipIndex (h : Prefix m a i (prior m a) b) (no : ¬update m a) :
    Prefix m a i (expected m a) b := by rwa [expected,ite_eq_right no]

/-- After publishing the slot, only the optional Electra index store and result remain. -/
structure Filled (m : Memory) (a : Args) (v : Nat) (b : Memory) : Prop where
  cnt : HoldsU64 b (prevCount a) (a.count+1)
  idx : HoldsU64 b (indexPtr a) v
  copied : ∀ x < 184, b (addr (prev a+x)) = m (addr (a.deposit+x))
  last : HoldsU64 b (prev a+184) (slot m a)
  frame : ∀ q, ¬changed m a q → b q = m q

theorem Prefix.putSlot (h : Prefix m a 184 v b) (hb : Bounds a)
    (w : Write b (prev a+184) (slot m a) f) : Filled m a v f := by
  rcases hb with ⟨_,_,_,_,_,_,_,_⟩
  refine ⟨preserve h.cnt (by unfold Fits;omega) (by unfold Apart;omega) w.frame,
    preserve h.idx (by unfold Fits;omega) (by unfold Apart;omega) w.frame,?_,w.holds,?_⟩
  · intro x hx
    refine (w.frame _ ?_).trans (h.copied x hx)
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro q hq
    refine (w.frame _ ?_).trans (h.frame q ?_ ?_ (fun g => hq (.inr (.inr (.inr g))))) <;>
      unfold changed Within at * <;> omega

theorem Filled.source (h : Filled m a v b) (he : Entry m a) (hb : Bounds a) :
    u64At b (a.deposit+184) = index m a := by
  rcases hb with ⟨_,_,_,_,_,_,sep,apart⟩
  have ho := he.outDeposit
  apply GetMaxPayloadGasLimit.u64At_congr
  intro x hx
  apply h.frame
  unfold Apart at sep apart ho
  unfold changed Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.updateIndex (h : Filled m a (prior m a) b) (hb : Bounds a)
    (yes : update m a) (w : Write b (indexPtr a) (index m a) f) :
    Filled m a (expected m a) f := by
  rcases hb with ⟨_,_,_,_,_,_,_,_⟩
  rw [expected,ite_eq_left yes]
  refine ⟨preserve h.cnt (by unfold Fits;omega) (by unfold Apart;omega) w.frame,w.holds,?_,
    preserve h.last (by unfold Fits;omega) (by unfold Apart;omega) w.frame,?_⟩
  · intro x hx
    refine (w.frame _ ?_).trans (h.copied x hx)
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact fun q g => (w.frame q (fun hw => g (.inr (.inr (.inr ⟨yes,hw⟩))))).trans (h.frame q g)

theorem Filled.skipIndex (h : Filled m a (prior m a) b) (no : ¬update m a) :
    Filled m a (expected m a) b := by rwa [expected,ite_eq_right no]


theorem Filled.finish (h : Filled m a (expected m a) b) (he : Entry m a) (ok : sufficient a)
    (w : Write b a.out 0 f) : Post m a 0 f := by
  rcases bounds he ok with ⟨_,_,_,_,_,_,_,apart⟩
  unfold Apart at apart
  have frame (q : Address) (g : ¬changed m a q) : f q = m q :=
    (w.frame q (fun hw => g (.inl hw))).trans (h.frame q g)
  constructor
  · rw [result,ite_eq_left ok]
    refine ⟨rfl,w.holds,matchesResult ok
      (preserve h.cnt (by unfold Fits;omega) (by unfold Apart;omega) w.frame)
      (preserve h.idx (by unfold Fits;omega) (by unfold Apart;omega) w.frame) ?_, frame⟩
    have cp (x : Nat) (hx : x < 184) :
        f (addr (prev a+x)) = m (addr (a.deposit+x)) := by
      refine (w.frame _ ?_).trans (h.copied x hx)
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have eq (k : Nat) (hk : k+8 ≤ 184) :
        u64At f (prev a+k) = u64At m (a.deposit+k) := by
      apply AppendPendingDeposit.readCongr
      intro x hx
      simpa only [Nat.add_assoc] using cp (k+x) (by omega)
    have bytes (k n : Nat) (hk : k+n ≤ 184) :
        (Vector.ofFn fun i : Fin n => byteAt f (prev a+k+i.val)) =
        (Vector.ofFn fun i : Fin n => byteAt m (a.deposit+k+i.val)) := by
      congr 1
      funext i
      simpa only [byteAt,Nat.add_assoc] using congrArg UInt8.ofBitVec (cp (k+i.val) (by omega))
    have last := preserve h.last (by unfold Fits;omega) (by unfold Apart;omega) w.frame
    simp only [pending,request,bytes 48 32 (by decide),bytes 88 96 (by decide),eq 80 (by decide),last.2]
    have key := bytes 0 48 (by decide)
    simp only [Nat.add_zero] at key
    rw [key]
  · intro q g
    apply frame
    unfold Writable at g
    unfold changed Within at *
    omega

end Lantern.Reference.ProcessDepositRequest
