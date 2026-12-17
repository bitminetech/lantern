import LanternReference.ApplyWithdrawals

namespace Lantern.Reference.ApplyWithdrawals

open Lantern.Contract Lantern.Models
open EthLib.Consensus (applyWithdrawal applyWithdrawals getBalance decreaseBalance getBuilder)
open EthLib.Base.Uint64 (saturatingSub toNat_saturatingSub)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {a : Args} {m f g : Memory} {x y i j k n : Nat} {q : Address}

theorem activeIff (a : Args) : active a ↔ .glamsterdam ≤ forkToEthLib a.fork := by
  unfold active shape;cases a.preset <;> cases a.fork <;> decide

theorem Entry.bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.list+a.listBytes ≤ 2^64 ∧ 24+48*a.count ≤ a.listBytes ∧
    a.count ≤ 16 ∧ a.state+8 ≤ balHead a ∧ balHead a+16 ≤ valBase a ∧
    valBase a + 8*a.vals ≤ a.state+a.extent ∧ a.vals < 2^64 ∧
    (a.state+a.extent ≤ a.list ∨ a.list+a.listBytes ≤ a.state) := by
  have st := he.stateFit
  have lt := he.listFit
  have ap := he.apart
  have := he.used
  have := he.bound
  have := he.fixed
  have := he.fits
  have : (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat ≤ 16 := by cases a.preset <;> decide
  have : 8 ≤ balRef (shape a) ∧ balRef (shape a)+16 ≤ fixedBytes a.preset a.fork := by
    unfold shape;cases a.preset <;> cases a.fork <;> decide
  unfold Fits at st lt
  unfold Apart at ap
  unfold balHead valBase
  omega

theorem Entry.bBounds (he : Entry m a) (onB : active a) :
    a.state+8 ≤ buildHead a ∧ buildHead a+16 ≤ valBase a ∧
    valBase a + 8*a.vals+72 ≤ buildBase a ∧
    a.state+a.builders+96*a.size ≤ a.state+a.extent ∧ a.size < 2^64 := by
  have st := he.stateFit
  unfold Fits at st
  have := he.order onB
  have := he.fixed
  have := he.buildFits onB
  have : 8 ≤ buildRef (shape a) ∧ buildRef (shape a)+16 ≤ fixedBytes a.preset a.fork := by
    have h := (activeIff a).mp onB
    unfold shape;revert h;cases a.preset <;> cases a.fork <;> decide
  unfold buildHead valBase buildBase
  omega

theorem Entry.cursorBounds (he : Entry m a) (hi : i < a.count) :
    a.list ≤ cursor a i ∧ cursor a i + 72 ≤ a.list + a.listBytes ∧ cursor a i % 8 = 0 := by
  have := he.used
  have := he.listAligned
  unfold cursor;omega

theorem Entry.valBounds (he : Entry m a) (hi : k < a.vals) :
    a.state ≤ valCell a k ∧ valCell a k+8 ≤ a.state+a.extent ∧ valCell a k % 8 = 0 := by
  have := he.bounds
  have := he.aligned
  have := he.stateAligned
  have valAl : valBase a % 8 = 0 := by unfold valBase;omega
  unfold valCell;omega

theorem Entry.buildBounds (he : Entry m a) (h : active a) (hi : k < a.size) :
    a.state ≤ buildCell a k ∧ buildCell a k+8 ≤ a.state+a.extent ∧ buildCell a k % 8 = 0 := by
  have := he.buildFits h
  have := he.buildAligned h
  have := he.stateAligned
  unfold buildCell buildBase;omega

theorem Entry.cellBounds (he : Entry m a) (ok : valid a i) :
    a.state ≤ cell a i ∧ cell a i+8 ≤ a.state+a.extent ∧ cell a i % 8 = 0 := by
  unfold valid at ok
  unfold cell
  split
  · next h => rw [ite_eq_left h] at ok;exact he.buildBounds h.1 ok
  · next h => rw [ite_eq_right h] at ok;exact he.valBounds ok

theorem Entry.written (he : Entry m a) (hq : Writable a q) : Within a.state a.extent q := by
  obtain ⟨i,_,ok,h⟩ := hq
  have := he.cellBounds ok
  unfold Within at *;omega

theorem Entry.rawEq (he : Entry m a) (hi : i < a.count) :
    u64At m (cursor a i+32) = raw a i := by
  unfold raw;rw [← he.records i hi]
  exact (UInt64.toNat_ofNat_of_lt' (u64At_lt m (cursor a i+32))).symm

theorem Entry.amountEq (he : Entry m a) (hi : i < a.count) :
    u64At m (cursor a i+64) = amount a i := by
  unfold amount;rw [← he.records i hi]
  exact (UInt64.toNat_ofNat_of_lt' (u64At_lt m (cursor a i+64))).symm

theorem values (a : Args) (i : Nat) :
    raw a i < 2^64 ∧ builder a i < 2^64 ∧ amount a i < 2^64 :=
  ⟨UInt64.toNat_lt _,UInt64.toNat_lt _,UInt64.toNat_lt _⟩

theorem markedIff (a : Args) (i : Nat) :
    marked a i ↔ (addr (raw a i) &&& addr flag) ≠ 0 := by
  unfold marked raw EthLib.Consensus.isBuilderIndex
  generalize (item a i).validatorIndex = x
  simp only [bne_iff_ne,ne_eq]
  apply not_congr
  rw [show addr x.toNat = x.toBitVec by simp [addr]]
  constructor
  · intro h;exact congrArg UInt64.toBitVec h
  · intro h;exact UInt64.eq_of_toBitVec_eq h

theorem clear (h : marked a i) : addr (raw a i) - addr flag = addr (builder a i) := by
  rw [markedIff] at h
  unfold raw at *
  unfold builder EthLib.Consensus.convertValidatorIndexToBuilderIndex
  generalize (item a i).validatorIndex = x at *
  have eq (v : UInt64) : addr v.toNat = v.toBitVec := by simp [addr]
  rw [eq] at h
  rw [eq,eq,UInt64.toBitVec_and,UInt64.toBitVec_not]
  change (x.toBitVec &&& 1099511627776#64) ≠ 0#64 at h
  change x.toBitVec - 1099511627776#64 = x.toBitVec &&& ~~~1099511627776#64
  have hmask40 : (0x10000000000#64 : BitVec 64).getLsbD 40 = true := by decide
  have hmask_ne : ∀ j : Nat, j ≠ 40 → (0x10000000000#64 : BitVec 64).getLsbD j = false := by
    intro j hj
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    change ¬(((2 ^ 40) / 2 ^ j) % 2 = 1)
    rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · rw [Nat.pow_div (Nat.le_of_lt hlt) (by decide)]
      have hpos : 0 < 40 - j := by omega
      rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
      omega
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hgt)]
      omega

  have bit : x.toBitVec.getLsbD 40 = true := by
    by_cases no : x.toBitVec.getLsbD 40 = false
    case neg => cases e : x.toBitVec.getLsbD 40 <;> simp_all only [not_true_eq_false]
    exfalso
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and,BitVec.getLsbD_zero]
    by_cases e : j = 40
    · subst j;rw [no];rfl
    · rw [hmask_ne j e,Bool.and_false]
  have sum : (x.toBitVec &&& ~~~1099511627776#64) + 1099511627776#64 = x.toBitVec := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not]
      by_cases e : j = 40
      · subst j;simp only [hmask40,bit];rfl
      · rw [hmask_ne j e];simp [hj]
    · rw [BitVec.and_assoc,show (~~~1099511627776#64 &&& 1099511627776#64) = 0#64 by decide];simp
  exact (congrArg (fun v => v - 1099511627776#64) sum).symm.trans (BitVec.add_sub_cancel ..)

theorem cellVal (no : ¬isBuild a i) : cell a i = valCell a (raw a i) := ite_eq_right no
theorem cellBuild (yes : isBuild a i) : cell a i = buildCell a (builder a i) := ite_eq_left yes

theorem checkedNext (p : validThrough a i) (h : valid a i) : validThrough a (i+1) := by
  intro j hj
  by_cases eq : j = i
  · subst j;exact h
  exact p j (by omega)


theorem extend (st : StateAt a) (hi : i < a.count) :
    applyWithdrawals st (a.items.extract 0 (i+1)) =
      (applyWithdrawals st (a.items.extract 0 i) >>= fun t => applyWithdrawal t (item a i)) := by
  have h : i < a.items.size := hi
  rw [Array.extract_succ_right (by omega) h]
  unfold applyWithdrawals item
  rw [Array.foldlM_push,Array.getElem?_eq_getElem h];rfl

private theorem successValid {st t : StateAt a} (sz : Sizes a st)
    (ok : applyWithdrawal st (item a i) = .ok t) : valid a i ∧ Sizes a t := by
  unfold applyWithdrawal at ok
  split at ok
  · next yes =>
    have b : isBuild a i := ⟨(activeIff a).mpr yes.1,yes.2⟩
    rw [valid,ite_eq_left b]
    by_cases good : builder a i < a.size
    · have hit : (EthLib.Consensus.convertValidatorIndexToBuilderIndex (item a i).validatorIndex).toNat <
          (st.builders yes.1).data.size := by rw [sz.builders];exact good
      dsimp only [getBuilder] at ok
      rw [Array.getElem?_eq_getElem hit] at ok
      dsimp only [bind,Except.bind,EthLib.Consensus.BeaconState.setBuilder] at ok
      rw [dite_eq_left hit] at ok
      cases ok
      exact ⟨good,sz.vals,fun h => by simp only [EthLib.Consensus.BeaconState.putBuilder,Array.size_set,sz.builders]⟩
    · have miss : (st.builders yes.1).data.size ≤ builder a i := by rw [sz.builders];omega
      dsimp only [getBuilder] at ok
      unfold builder at miss
      rw [Array.getElem?_eq_none miss] at ok
      contradiction
  · next no =>
    have b : ¬isBuild a i := fun h => no ⟨(activeIff a).mp h.1,h.2⟩
    rw [valid,ite_eq_right b]
    unfold decreaseBalance getBalance at ok
    by_cases good : raw a i < a.vals
    · have hit : (item a i).validatorIndex.toNat < st.balances.data.size := by rw [sz.vals];exact good
      rw [Array.getElem?_eq_getElem hit] at ok
      dsimp only [bind,Except.bind,EthLib.Consensus.BeaconState.setBalance] at ok
      rw [dite_eq_left hit] at ok
      cases ok
      exact ⟨good,⟨by simp only [EthLib.Consensus.BeaconState.putBalance,Array.size_set,sz.vals],sz.builders⟩⟩
    · have miss : st.balances.data.size ≤ (item a i).validatorIndex.toNat := by
        rw [sz.vals];exact Nat.le_of_not_lt good
      rw [Array.getElem?_eq_none miss] at ok
      contradiction

private theorem successAll {st t : StateAt a} (sz : Sizes a st) (hn : n ≤ a.count)
    (ok : applyWithdrawals st (a.items.extract 0 n) = .ok t) : validThrough a n ∧ Sizes a t := by
  induction n generalizing t with
  | zero =>
    have init : st = t := by
      simp [applyWithdrawals] at ok
      exact Except.ok.inj ok
    subst t;exact ⟨by intro j hj;omega,sz⟩
  | succ n ih =>
    rw [extend st (by omega)] at ok
    cases eq : applyWithdrawals st (a.items.extract 0 n) with
    | error e => rw [eq] at ok;contradiction
    | ok mid =>
      rw [eq] at ok
      obtain ⟨p,shape⟩ := ih (by omega) eq
      obtain ⟨v,sizes⟩ := successValid (i := n) (t := t) shape ok
      exact ⟨checkedNext p v,sizes⟩

theorem postError (no : ¬allValid a) : Post m a 31 m := by
  refine ⟨.inr ⟨rfl,no,rfl,?_⟩,fun _ _ => rfl⟩
  intro st sz
  cases eq : applyWithdrawals st a.items with
  | error e => exact ⟨_,rfl⟩
  | ok t =>
    have all := successAll (n := a.count) (t := t) sz (Nat.le_refl _) (by simpa [Args.count] using eq)
    exact (no all.1).elim

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  rcases h.1 with ⟨rfl,_⟩|⟨_,_,rfl,_⟩
  · exact (bad rfl).elim
  · exact fun _ _ => rfl

private theorem keep (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


private theorem apartCells (he : Entry m a) (onB : active a) (hv : i < a.vals) (_hb : j < a.size) :
    valCell a i + 8 ≤ buildCell a j := by
  have := he.order onB
  unfold valCell valBase buildCell buildBase;omega

private theorem stepBuilder (he : Entry m a) {st : StateAt a} (h : Represents f a st)
    (yes : isBuild a i) (ok : builder a i < a.size)
    (wr : Write f (buildCell a (builder a i))
      (u64At f (buildCell a (builder a i))-amount a i) g) :
    ∃ t, applyWithdrawal st (item a i) = .ok t ∧ Represents g a t := by
  have hb := he.bounds
  have hg := (activeIff a).mp yes.1
  have inside : builder a i < (st.builders hg).data.size := by rw [h.builders];exact ok
  let b := (st.builders hg).data[builder a i]
  let b' := {b with balance := saturatingSub b.balance (item a i).amount}
  let t := st.putBuilder hg (builder a i) inside b'
  have eq : applyWithdrawal st (item a i) = .ok t := by
    unfold applyWithdrawal
    rw [dite_eq_left (show .glamsterdam ≤ forkToEthLib a.fork ∧
        EthLib.Consensus.isBuilderIndex (item a i).validatorIndex = true from ⟨hg,yes.2⟩)]
    dsimp only [getBuilder]
    have hit := inside
    unfold builder at hit
    rw [Array.getElem?_eq_getElem hit]
    dsimp only [bind,Except.bind,EthLib.Consensus.BeaconState.setBuilder]
    rw [dite_eq_left hit];rfl
  refine ⟨t,eq,⟨⟨h.vals,?_⟩,?_,?_⟩⟩
  · intro p
    simp only [t,EthLib.Consensus.BeaconState.putBuilder,Array.size_set,h.builders]
  · intro k hk
    have v : k < st.balances.data.size := hk
    have kv : k < a.vals := h.vals ▸ v
    have := he.valBounds kv
    exact (h.balance k v).trans (keep (by unfold Fits;omega) (.inl (apartCells he yes.1 kv ok)) wr.frame).symm
  · intro p k hk
    have kv : k < (st.builders hg).data.size := by
      simpa only [t,EthLib.Consensus.BeaconState.putBuilder,Array.size_set] using hk
    dsimp only [t,EthLib.Consensus.BeaconState.putBuilder]
    by_cases same : builder a i = k
    · subst k
      refine Eq.trans (congrArg (fun v : EthLib.Consensus.Builder => v.balance.toNat) (Array.getElem_set_self (v := b') inside)) ?_
      simp only [b',b,toNat_saturatingSub,h.funds]
      exact wr.holds.2.symm
    · refine Eq.trans (congrArg (fun v : EthLib.Consensus.Builder => v.balance.toNat) (Array.getElem_set_ne (v := b') inside kv same)) ?_
      have := he.buildBounds yes.1 (show k < a.size by rw [← h.builders hg];exact kv)
      exact (h.funds hg k kv).trans (keep (by unfold Fits;omega) (by unfold buildCell;omega) wr.frame).symm

private theorem stepValidator (he : Entry m a) {st : StateAt a} (h : Represents f a st)
    (no : ¬isBuild a i) (ok : raw a i < a.vals)
    (wr : Write f (valCell a (raw a i))
      (u64At f (valCell a (raw a i))-amount a i) g) :
    ∃ t, applyWithdrawal st (item a i) = .ok t ∧ Represents g a t := by
  have hb := he.bounds
  have inside : raw a i < st.balances.data.size := by rw [h.vals];exact ok
  let b := saturatingSub st.balances.data[raw a i] (item a i).amount
  let t := st.putBalance (raw a i) inside b
  have eq : applyWithdrawal st (item a i) = .ok t := by
    unfold applyWithdrawal
    rw [dite_eq_right (show ¬(.glamsterdam ≤ forkToEthLib a.fork ∧
        EthLib.Consensus.isBuilderIndex (item a i).validatorIndex = true) from
        fun x => no ⟨(activeIff a).mpr x.1,x.2⟩)]
    unfold decreaseBalance getBalance
    have hit := inside
    unfold raw at hit
    rw [Array.getElem?_eq_getElem hit]
    dsimp only [bind,Except.bind,EthLib.Consensus.BeaconState.setBalance]
    rw [dite_eq_left hit];rfl
  refine ⟨t,eq,⟨⟨?_,h.builders⟩,?_,?_⟩⟩
  · simp only [t,EthLib.Consensus.BeaconState.putBalance,Array.size_set,h.vals]
  · intro k hk
    have kv : k < st.balances.data.size := by
      simpa only [t,EthLib.Consensus.BeaconState.putBalance,Array.size_set] using hk
    dsimp only [t,EthLib.Consensus.BeaconState.putBalance]
    by_cases same : raw a i = k
    · subst k
      refine Eq.trans (congrArg UInt64.toNat (Array.getElem_set_self (v := b) inside)) ?_
      simp only [b,toNat_saturatingSub,h.balance]
      exact wr.holds.2.symm
    · refine Eq.trans (congrArg UInt64.toNat (Array.getElem_set_ne (v := b) inside kv same)) ?_
      have := he.valBounds (show k < a.vals by rw [← h.vals];exact kv)
      exact (h.balance k kv).trans (keep (by unfold Fits;omega) (by unfold valCell;omega) wr.frame).symm
  · intro p k hk
    have v : k < (st.builders p).data.size := hk
    have kv : k < a.size := (h.builders p) ▸ v
    have onB := (activeIff a).mpr p
    have := he.buildBounds onB kv
    exact (h.funds p k v).trans (keep (by unfold Fits;omega) (.inr (apartCells he onB ok kv)) wr.frame).symm

structure Applied (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  agrees : ∀ st : StateAt a, Represents m a st →
    ∃ t, applyWithdrawals st (a.items.extract 0 n) = .ok t ∧ Represents f a t

theorem start (m : Memory) (a : Args) : Applied m a 0 m :=
  ⟨fun _ _ => rfl,fun st rep => ⟨st,by simp [applyWithdrawals];rfl,rep⟩⟩

theorem Applied.step (h : Applied m a i f) (he : Entry m a) (hi : i < a.count)
    (ok : valid a i) (wr : Write f (cell a i) (after f a i) g) : Applied m a (i+1) g := by
  refine ⟨fun q no => (wr.frame q (fun w => no ⟨i,hi,ok,w⟩)).trans (h.frame q no),?_⟩
  intro st hs
  obtain ⟨mid,tr,rep⟩ := h.agrees st hs
  rw [extend st hi,tr]
  change ∃ t, applyWithdrawal mid (item a i) = .ok t ∧ Represents g a t
  unfold after cell at wr
  unfold valid at ok
  by_cases b : isBuild a i
  · simp only [ite_eq_left b] at ok wr
    exact stepBuilder he rep b ok wr
  · simp only [ite_eq_right b] at ok wr
    exact stepValidator he rep b ok wr

theorem Applied.finish (h : Applied m a a.count f) (ok : allValid a) : Post m a 0 f := by
  exact ⟨.inl ⟨rfl,ok,fun st hs => by simpa [Args.count] using h.agrees st hs⟩,h.frame⟩

theorem Applied.input (h : Applied m a n f) (he : Entry m a) (lo : a.list ≤ x)
    (hi : x+8 ≤ a.list+a.listBytes) : u64At f x = u64At m x := by
  have := he.bounds
  apply readCongr
  intro j hj
  apply h.frame
  intro w
  have p := he.written w
  unfold Within at p
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at p
  omega

/-- The balance read by the next withdrawal can reflect an earlier withdrawal
    from the same cell. Track that dependence for the ISA branch traces. -/
def remaining (m : Memory) (a : Args) (j : Nat) : Nat → Nat
  | 0 => u64At m (cell a j)
  | n+1 => if cell a n = cell a j then remaining m a j n - amount a n else remaining m a j n

structure Paid (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop extends Applied m a n f where
  current : ∀ j, j < a.count → valid a j → u64At f (cell a j) = remaining m a j n

theorem beginPay (m : Memory) (a : Args) : Paid m a 0 m := ⟨start m a,fun _ _ _ => rfl⟩

theorem Paid.step (h : Paid m a i f) (he : Entry m a) (hi : i < a.count)
    (ok : valid a i) (wr : Write f (cell a i) (after f a i) g) : Paid m a (i+1) g := by
  refine ⟨h.toApplied.step he hi ok wr,?_⟩
  intro j hj v
  rw [remaining]
  split
  · next eq =>
    rw [← eq,wr.holds.2,after,h.current i hi ok]
    have e : remaining m a i i = remaining m a j i := (h.current i hi ok).symm.trans (by rw [eq,h.current j hj v])
    rw [e]
  · next ne =>
    have := he.bounds
    have := he.cellBounds ok
    have := he.cellBounds v
    exact (keep (by unfold Fits;omega) (by omega) wr.frame).trans (h.current j hj v)

theorem sameRemaining (he : Entry m a) (hm : ∀ p, Readable a p → m p = f p)
    (ok : valid a i) (n : Nat) : remaining m a i n = remaining f a i n := by
  induction n with
  | zero =>
    have := he.cellBounds ok
    have := he.bounds
    apply readCongr
    intro j hj
    apply hm
    left;unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  | succ n ih => rw [remaining,remaining,ih]

theorem Paid.rawEq (h : Paid m a n f) (he : Entry m a) (hi : i < a.count) :
    u64At f (cursor a i+32) = raw a i := by
  have := he.cursorBounds hi
  rw [h.input he (by omega) (by omega),he.rawEq hi]

theorem Paid.amountEq (h : Paid m a n f) (he : Entry m a) (hi : i < a.count) :
    u64At f (cursor a i+64) = amount a i := by
  have := he.cursorBounds hi
  rw [h.input he (by omega) (by omega),he.amountEq hi]

theorem afterBound (f : Memory) (a : Args) (i : Nat) : after f a i < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le ..) (u64At_lt ..)

end Lantern.Reference.ApplyWithdrawals
