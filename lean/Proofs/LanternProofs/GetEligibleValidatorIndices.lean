import LanternReference.GetEligibleValidatorIndices

namespace Lantern.Reference.GetEligibleValidatorIndices

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Validator isEligibleValidator getPreviousEpoch getEligibleValidatorIndices
  isActiveValidator liftAccessor liftArith TransitionError)
open EthLib.Base.Uint64 (ofNatChecked addChecked toNat_saturatingSub)

set_option maxHeartbeats 650000

variable {a : Args} {m f g t : Memory} {i j n k x y : Nat} {q : Address}

theorem Entry.bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.out+a.room ≤ 2^64 ∧ 8 ≤ a.room ∧
    a.state+56 ≤ headAt a ∧ headAt a+16 ≤ cursor a 0 ∧
    cursor a a.count ≤ a.state+a.extent ∧ need a < 2^64 ∧
    (a.state+a.extent ≤ a.out ∨ a.out+a.room ≤ a.state) := by
  have sf := he.stateFit
  have ofit := he.outFit
  have := he.header
  have := he.apart
  have := he.fits
  have := he.fixed
  have : 56 ≤ valRef (shape a) ∧ valRef (shape a)+16 ≤ fixedBytes a.preset a.fork := by
    unfold shape;cases a.preset <;> cases a.fork <;> decide
  unfold Fits Apart at *
  unfold headAt cursor need
  omega

theorem Entry.num (he : Entry m a) : a.count < 2^64 := by
  have := he.bounds
  unfold need at this
  omega

theorem Entry.range (he : Entry m a) (hi : i < a.count) :
    a.state ≤ cursor a i ∧ cursor a i+128 ≤ a.state+a.extent := by
  have := he.fits
  unfold cursor
  omega

theorem EpochBounds (a : Args) : current a < 2^64 ∧ prev a+1 < 2^64 := by
  unfold prev current
  have := a.slot.toNat_lt
  have := Nat.shiftRight_le a.slot.toNat (log2SlotsPerEpoch (shape a))
  omega

theorem previous {st : StateAt a} (h : st.slot = a.slot) :
    (getPreviousEpoch st).toNat = prev a := by
  unfold getPreviousEpoch
  rw [toNat_saturatingSub]
  unfold EthLib.Consensus.getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
  rw [h,UInt64.toNat_div]
  unfold prev current shape
  rw [Nat.shiftRight_eq_div_pow]
  have hz : (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat =
      2 ^ log2SlotsPerEpoch a.preset := by cases a.preset <;> rfl
  rw [hz];rfl

private theorem eligible (e : UInt64) (hp : e.toNat = prev a) (i : Nat) :
    isEligibleValidator e (item a i) = .ok (selected a i) := by
  have b := EpochBounds a
  have small : e.toNat+(1 : UInt64).toNat < 2^64 := by rw [hp];exact b.2
  have plus : (e+1).toNat = prev a+1 := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt small,hp];rfl
  have cmp : decide (e+1 < (item a i).withdrawableEpoch) =
      decide (prev a + 1 < withdraw a i) := by
    simp only [UInt64.lt_iff_toNat_lt,plus,withdraw];rfl
  have active : isActiveValidator (item a i) e =
      (decide (act a i ≤ prev a) && decide (prev a < leaveEpoch a i)) := by
    unfold act leaveEpoch isActiveValidator
    rw [← hp]
    simp [UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt]
  unfold isEligibleValidator selected slashed
  rw [active,addChecked,ite_eq_left small]
  split
  · simp [*,pure,Except.pure]
  · split
    · simp [*,liftAccessor,liftArith,Except.mapError,bind,Except.bind,pure,Except.pure]
    · simp [*,pure,Except.pure]

private def choose (e : UInt64) (p : Validator × Nat) : Except TransitionError (Option UInt64) := do
  if ← isEligibleValidator e p.1 then
    return some (← liftAccessor (liftArith (ofNatChecked p.2)))
  else return none

private theorem scan (he : Entry m a) (e : UInt64) (hp : e.toNat = prev a)
    (l : List Nat) (bound : ∀ k ∈ l, k < a.count) :
    ((l.map fun k => (item a k,k)).filterMapM (choose e)) =
      .ok ((l.filter (selected a)).map UInt64.ofNat) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := bound i (by simp)
    have h : i < 2^64 := Nat.lt_trans hi he.num
    have next := ih (fun k hk => bound k (List.mem_cons_of_mem _ hk))
    rw [List.map_cons,List.filterMapM_cons,next,List.filter_cons]
    have idx : ofNatChecked i = .ok (UInt64.ofNat i) := by
      unfold ofNatChecked EthLib.Base.Uint64.ofNat?
      rw [dite_eq_left h]
      change Except.ok (UInt64.ofNatLT i h) = (_ : Except EthLib.Base.ArithError UInt64)
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat_of_lt' h]
      rfl
    unfold choose
    simp only [eligible e hp,idx,bind,Except.bind,pure,Except.pure]
    cases selected a i <;> rfl

theorem agreement (he : Entry m a) (st : StateAt a) (h : st.slot = a.slot)
    (ha : st.validators.data = a.items) :
    getEligibleValidatorIndices st = .ok ((indices a a.count).map UInt64.ofNat) := by
  have zip : a.items.toList.zipIdx = (List.range a.count).map (fun i => (item a i,i)) := by
    apply List.ext_getElem
    · simp [Args.count]
    intro i hi hi'
    have hk : i < a.items.size := by simpa using hi
    simp [List.getElem_zipIdx,item,Array.getElem?_eq_getElem hk]
  unfold getEligibleValidatorIndices
  rw [ha,zip]
  exact scan he _ (previous h) _ (fun _ h => List.mem_range.mp h)

theorem usedBound (a : Args) (n : Nat) : used a n ≤ n := by
  simpa [used,indices] using List.length_filter_le (selected a) (List.range n)

theorem appendIndex (yes : selected a i = true) :
    indices a (i+1) = indices a i ++ [i] := by
  simp [indices,List.range_succ,yes]

theorem skipIndex (no : selected a i = false) :
    indices a (i+1) = indices a i := by
  simp [indices,List.range_succ,no]

theorem usedNext (yes : selected a i = true) : used a (i+1) = used a i + 1 := by
  simp [used,appendIndex yes]

theorem usedSame (no : selected a i = false) : used a (i+1) = used a i := by
  simp [used,skipIndex no]

theorem usedMono (a : Args) (hi : i ≤ j) : used a i ≤ used a j := by
  induction hi with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i k
    cases h : selected a k with
    | true => rw [usedNext h];omega
    | false => rw [usedSame h];omega

theorem writableCell (cap : need a ≤ a.room) (hi : i < a.count)
    (yes : selected a i = true) (hq : Within (cell a (used a i)) 8 q) : Writable a q := by
  have h := usedMono a hi
  rw [usedNext yes] at h
  refine ⟨cap,?_⟩
  unfold cell Within at *;omega

structure Scanned (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  values : Stored a (indices a n) f
  frame : ∀ q, ¬Within (a.out+24) (8*used a n) q → f q = m q

theorem start (m : Memory) (a : Args) : Scanned m a 0 m := by
  constructor
  · simp [Stored,indices]
  · exact fun _ _ => rfl

theorem Scanned.skip (h : Scanned m a i f) (no : selected a i = false) :
    Scanned m a (i+1) f := by
  constructor
  · rw [skipIndex no];exact h.values
  · rw [usedSame no];exact h.frame

private theorem keep (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega



theorem Scanned.push (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) (yes : selected a i = true)
    (wr : Write f (cell a (used a i)) i g) : Scanned m a (i+1) g := by
  have := he.bounds
  have := usedBound a i
  unfold need at cap
  constructor
  · rw [appendIndex yes]
    intro j hj
    by_cases hj' : j < (indices a i).length
    · rw [List.getElem_append_left hj']
      have lt : j < used a i := hj'
      have fit : Fits (cell a j) 8 := by unfold Fits cell;omega
      have apart : cell a j + 8 ≤ cell a (used a i) := by unfold cell;omega
      unfold HoldsU64
      rw [keep fit (.inl apart) wr.frame]
      exact h.values j hj'
    · have eq : j = (indices a i).length := by simp at hj;omega
      subst j
      rw [List.getElem_append_right (by omega)]
      simpa [used] using wr.holds
  · intro q hq
    rw [usedNext yes] at hq
    unfold Within at hq
    rw [wr.frame q (by unfold Within cell;omega),h.frame q (by unfold Within;omega)]

theorem Scanned.same (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i ≤ a.count) (hq : Within a.state a.extent q) : f q = m q := by
  have := he.apart
  have := usedBound a i
  unfold need at cap
  apply h.frame
  unfold Within Apart at *
  omega

theorem Scanned.read (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) (hx : x+8 ≤ 128) :
    u64At f (cursor a i+x) = u64At m (cursor a i+x) := by
  have := he.range hi
  have := he.bounds
  apply readCongr
  intro j hj
  apply h.same he cap (by omega)
  unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem Scanned.fields (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) :
    u64At f (cursor a i+104) = act a i ∧ u64At f (cursor a i+112) = leaveEpoch a i ∧
    u64At f (cursor a i+120) = withdraw a i ∧
    (u8At f (cursor a i+88) ≠ 0 ↔ slashed a i = true) := by
  have := he.range hi
  have := he.bounds
  have eq : f (addr (cursor a i+88)) = m (addr (cursor a i+88)) := by
    apply h.same he cap (by omega)
    unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  unfold act leaveEpoch withdraw slashed
  rw [← he.records i hi,h.read he cap hi (by decide : 104+8 ≤ 128),
    h.read he cap hi (by decide : 112+8 ≤ 128),h.read he cap hi (by decide : 120+8 ≤ 128)]
  simp only [IsActiveValidator.validatorAt,UInt64.toNat_ofNat_of_lt' (u64At_lt _ _),
    u8At,byteAt,eq,true_and]
  exact ⟨fun hn => decide_eq_true hn,of_decide_eq_true⟩

theorem Scanned.finish (h : Scanned m a a.count f) (he : Entry m a) (cap : need a ≤ a.room)
    (offset : Write f (a.out+8) 24 g) (count : Write g (a.out+16) (used a a.count) t) :
    Post m a 0 t := by
  have := he.bounds
  have := usedBound a a.count
  have room : 24+8*a.count ≤ a.room := cap
  constructor
  · left
    refine ⟨rfl,cap,?_,count.holds,?_,agreement he⟩
    · unfold HoldsU64
      rw [keep (by unfold Fits;omega) (.inl (by omega)) count.frame]
      exact offset.holds
    · intro j hj
      have lt : j < used a a.count := hj
      have fit : Fits (cell a j) 8 := by unfold Fits cell;omega
      unfold HoldsU64
      rw [keep fit (.inr (by unfold cell;omega)) count.frame,
        keep fit (.inr (by unfold cell;omega)) offset.frame]
      exact h.values j hj
  · intro q hq
    have out : ¬Within (a.out+8) (16+8*used a a.count) q := fun hw => hq ⟨cap,hw⟩
    unfold Within at out
    rw [count.frame q (by unfold Within;omega),offset.frame q (by unfold Within;omega),
      h.frame q (by unfold Within;omega)]

theorem short (m : Memory) (bad : a.room < need a) : Post m a 1 m :=
  ⟨.inr ⟨rfl,bad,rfl⟩,fun _ _ => rfl⟩

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) : f = m := by
  rcases h.1 with ⟨rfl,_⟩ | ⟨_,_,rfl⟩
  · contradiction
  · rfl

end Lantern.Reference.GetEligibleValidatorIndices
