import LanternReference.ProcessInactivityUpdates
import LanternProofs.GetEligibleValidatorIndices

namespace Lantern.Proofs.ProcessInactivityUpdates

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open EthLib.Consensus (Validator Config TransitionError AccessorError getCurrentEpoch getPreviousEpoch
  getUnslashedParticipatingIndices getActiveValidatorIndicesChecked getValidator hasFlag
  markIndices isActiveValidator liftArith liftAccessor getEligibleValidatorIndices
  getFinalityDelay isInInactivityLeak nextInactivityScore updateInactivityScore processInactivityUpdates)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {cfg : Config} {p n i j k : Nat}


theorem countLt (he : Entry m a) : a.validators < 2^64 := he.validators.num
theorem currentLt (a : Args) : current a < 2^64 := (GetEligibleValidatorIndices.EpochBounds (registry a)).1

theorem nowEq (hs : Matches a cfg s) : (getCurrentEpoch s).toNat = current a := by
  unfold getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
  rw [hs.slot,UInt64.toNat_div]
  change a.slot.toNat / (GetEligibleValidatorIndices.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat =
    a.slot.toNat >>> GetEligibleValidatorIndices.log2SlotsPerEpoch a.preset
  rw [Nat.shiftRight_eq_div_pow]
  cases a.preset <;> rfl

theorem previousEq (hs : Matches a cfg s) : (getPreviousEpoch s).toNat = previous a :=
  GetEligibleValidatorIndices.previous (a:=registry a) hs.slot

theorem eligibleEq (he : Entry m a) (hs : Matches a cfg s) (nz : current a ≠ 0) :
    getEligibleValidatorIndices s = .ok (((List.range a.validators).filter (eligible a)).map UInt64.ofNat) := by
  rw [GetEligibleValidatorIndices.agreement he.validators s hs.slot hs.items]
  have same : GetEligibleValidatorIndices.selected (registry a) = eligible a := by
    funext j
    change (decide (activation a j ≤ current a-1) && decide (current a-1 < exitAt a j) ||
       slashed a j && decide (current a-1+1 < withdraw a j)) = _
    simp only [eligible,active,show activation a j ≤ current a-1 ↔ activation a j < current a by omega,
      show current a-1 < exitAt a j ↔ current a ≤ exitAt a j by omega,
      show current a-1+1 = current a by omega]
  rw [GetEligibleValidatorIndices.indices,same]
  rfl

private theorem zipEq (hs : Matches a cfg s) :
    s.validators.data.toList.zipIdx = (List.range a.validators).map (fun i => (item (registry a) i,i)) := by
  rw [hs.items]
  apply List.ext_getElem
  · simp [Args.validators]
  intro j hj hj'
  have hk : j < a.items.size := by simpa using hj
  simp [List.getElem_zipIdx,item,registry,Array.getElem?_eq_getElem hk]

private def positions (a : Args) (e : UInt64) (xs : List Nat) :=
  (xs.map (fun i => (item (registry a) i,i))).filterMap fun (v,j) =>
    if isActiveValidator v e then some j else none

private theorem activeEq (hs : Matches a cfg s) (nz : current a ≠ 0) (xs : List Nat) :
    positions a (getPreviousEpoch s) xs = xs.filter (active a) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have same : isActiveValidator (item (registry a) j) (getPreviousEpoch s) = active a j := by
      simp only [isActiveValidator,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,previousEq hs]
      change (decide (activation a j ≤ current a-1) && decide (current a-1 < exitAt a j)) = _
      simp only [active,show activation a j ≤ current a-1 ↔ activation a j < current a by omega,
        show current a-1 < exitAt a j ↔ current a ≤ exitAt a j by omega]
    unfold positions at *
    simp only [List.map_cons,List.filterMap_cons,List.filter_cons,same,ih]
    cases active a j <;> rfl

private theorem convertIndices (xs : List Nat) (small : ∀ i ∈ xs, i < 2^64) :
    xs.mapM EthLib.Base.Uint64.ofNatChecked = .ok (xs.map UInt64.ofNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ih (fun i hi => small i (by simp [hi]))]
    have lt := small x (by simp)
    unfold EthLib.Base.Uint64.ofNatChecked EthLib.Base.Uint64.ofNat?
    rw [dite_eq_left lt]
    have cv : UInt64.ofNatLT x lt = UInt64.ofNat x := by
      rw [← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' lt]
      rfl
    rw [cv]
    rfl


private def readFlag (a : Args) (s : Pre a) (i : UInt64) : Except AccessorError (UInt64 × Bool) := do
  let some f := (s.previousEpochParticipation a.altair).data[i.toNat]? | throw (.indexOutOfRange i)
  return (i,hasFlag f 1 && !(← getValidator s i).slashed)

private def flag (a : Args) (i : Nat) := hasFlag (a.flags i) 1 && !slashed a i

private theorem checkIndex (he : Entry m a) (hs : Matches a cfg s) (hi : i < a.validators) :
    readFlag a s (UInt64.ofNat i) = .ok (UInt64.ofNat i,flag a i) := by
  have lt := Nat.lt_trans hi (countLt he)
  have vi : i < a.items.size := hi
  unfold readFlag getValidator
  rw [UInt64.toNat_ofNat_of_lt' lt,hs.flags i hi,hs.items,Array.getElem?_eq_getElem vi]
  simp [pure,bind,Except.bind,Except.pure,flag,slashed,GetEligibleValidatorIndices.slashed,
    item,registry,Array.getElem?_eq_getElem vi]

private theorem checkAll (he : Entry m a) (hs : Matches a cfg s) (xs : List Nat)
    (small : ∀ j ∈ xs, j < a.validators) :
    (xs.map UInt64.ofNat).mapM (readFlag a s) =
      .ok (xs.map fun j => (UInt64.ofNat j,flag a j)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,checkIndex he hs (small x (by simp)),
      ih (fun j hj => small j (by simp [hj]))]
    rfl

private theorem keepIndices (a : Args) (xs : List Nat) :
    ((((xs.filter (active a)).map fun i => (UInt64.ofNat i,flag a i)).filter (·.2)).map (·.1)) =
      (xs.filter (hit a)).map UInt64.ofNat := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h : hit a i = (active a i && flag a i) := rfl
    rw [List.filter_cons,List.filter_cons (p:=hit a),h]
    cases active a i <;> cases hf : flag a i <;> simp [hf,ih]

theorem hits (he : Entry m a) (hs : Matches a cfg s) (nz : current a ≠ 0) :
    getUnslashedParticipatingIndices s a.altair 1 (getPreviousEpoch s) =
      .ok (((List.range a.validators).filter (hit a)).map UInt64.ofNat) := by
  have ne : getPreviousEpoch s ≠ getCurrentEpoch s := by
    rw [Ne,← UInt64.toNat_inj,previousEq hs,nowEq hs,previous]
    omega
  let xs := (List.range a.validators).filter (active a)
  have small : ∀ j ∈ xs, j < a.validators := fun _ hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have eq : getActiveValidatorIndicesChecked s (getPreviousEpoch s) = .ok (xs.map UInt64.ofNat) := by
    unfold getActiveValidatorIndicesChecked
    rw [zipEq hs]
    change liftArith ((positions a (getPreviousEpoch s) (List.range a.validators)).mapM
          EthLib.Base.Uint64.ofNatChecked) = _
    rw [activeEq hs nz,convertIndices xs (fun j hj => Nat.lt_trans (small j hj) (countLt he))]
    rfl
  unfold getUnslashedParticipatingIndices
  dsimp only
  rw [ite_eq_left (Or.inl rfl),ite_eq_right ne,eq]
  change (do
    let read ← (xs.map UInt64.ofNat).mapM (readFlag a s)
    pure ((read.filter (·.2)).map (·.1)) : Except AccessorError (List UInt64)) = _
  rw [checkAll he hs xs small]
  exact congrArg Except.ok (keepIndices a (List.range a.validators))

end Lantern.Proofs.ProcessInactivityUpdates
