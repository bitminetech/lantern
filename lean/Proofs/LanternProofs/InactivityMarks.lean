import LanternProofs.InactivityHits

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


private theorem markAux (xs : List Nat) (small : ∀ x ∈ xs, x < 2^64)
    (b : Array Bool) (hi : i < b.size) :
    ((xs.map UInt64.ofNat).foldl (fun t j => t.setIfInBounds j.toNat true) b)[i]? =
      (if i ∈ xs then some true else b[i]?) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,UInt64.toNat_ofNat_of_lt' (small x (by simp)),
      ih (fun j hj => small j (by simp [hj])) _ (by simpa using hi),Array.getElem?_setIfInBounds]
    by_cases eq : x = i
    · subst x;simp [hi]
    · simp [eq,Ne.symm eq]

def marks (a : Args) : Array Bool :=
  markIndices a.validators (((List.range a.validators).filter (hit a)).map UInt64.ofNat)

theorem marked (he : Entry m a) (hi : i < a.validators) :
    (marks a).getD i false = hit a i := by
  have small : ∀ j ∈ (List.range a.validators).filter (hit a), j < 2^64 :=
    fun _ h => Nat.lt_trans (List.mem_range.mp (List.mem_filter.mp h).1) (countLt he)
  rw [Array.getD_eq_getD_getElem?,marks,markIndices,markAux _ small _ (by simpa using hi)]
  cases hh : hit a i <;> simp [List.mem_filter,hh,hi]

theorem leaking (hs : Matches a cfg s) (nz : current a ≠ 0) :
    isInInactivityLeak s =
      if a.finalized.toNat < current a then .ok (decide (a.finalized.toNat+5 < current a))
      else .error (.accessor (.arith (.underflow (getPreviousEpoch s) a.finalized))) := by
  have can : a.finalized ≤ getPreviousEpoch s ↔ a.finalized.toNat < current a := by
    rw [UInt64.le_iff_toNat_le,previousEq hs,previous];omega
  have threshold : (GetEligibleValidatorIndices.toEthLibPreset a.preset).MIN_EPOCHS_TO_INACTIVITY_PENALTY = 4 := by
    cases a.preset <;> rfl
  unfold isInInactivityLeak getFinalityDelay subChecked
  rw [hs.finalized]
  by_cases good : a.finalized ≤ getPreviousEpoch s
  · rw [ite_eq_left good,ite_eq_left (can.mp good)]
    change Except.ok (decide ((GetEligibleValidatorIndices.toEthLibPreset a.preset).MIN_EPOCHS_TO_INACTIVITY_PENALTY <
        getPreviousEpoch s - a.finalized)) = (_ : Except TransitionError Bool)
    rw [threshold]
    simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ good,previousEq hs,previous]
    simp only [show (4 : UInt64).toNat = 4 from rfl,show 4 < current a-1-a.finalized.toNat ↔ a.finalized.toNat+5 < current a by omega]
  · rw [ite_eq_right good,ite_eq_right (mt can.mpr good)]
    rfl

def adjusted (a : Args) (i : Nat) := UInt64.ofNat (updated a i)

theorem nextScore (hs : Matches a cfg s) (nz : current a ≠ 0) (yes : eligible a i = true) :
    let t := nextInactivityScore cfg (hit a i) (isInInactivityLeak s) (a.scores i)
    if bad a i then ∃ err, t = .error (.accessor (.arith err))
    else t = .ok (adjusted a i) := by
  have small := (a.scores i).toNat_lt
  let first : Except TransitionError UInt64 :=
    if hit a i then pure (EthLib.Base.Uint64.saturatingSub (a.scores i) 1)
    else liftAccessor (liftArith (addChecked (a.scores i) cfg.INACTIVITY_SCORE_BIAS))
  have firstEq : first =
      if scored a i < 2^64 then .ok (UInt64.ofNat (scored a i)) else .error (.accessor (.arith .overflow)) := by
    unfold first scored
    rw [hs.bias]
    split
    · rw [ite_eq_left (by omega : (a.scores i).toNat - 1 < 2^64)]
      apply congrArg Except.ok
      rw [← UInt64.toNat_inj,toNat_saturatingSub,UInt64.toNat_ofNat_of_lt' (by omega : (a.scores i).toNat - 1 < 2^64)]
      rfl
    · unfold addChecked
      split
      · rename_i lt
        change Except.ok (a.scores i + a.bias) = (_ : Except TransitionError UInt64)
        apply congrArg Except.ok
        rw [← UInt64.toNat_inj,UInt64.toNat_add,UInt64.toNat_ofNat_of_lt' lt,Nat.mod_eq_of_lt lt]
      · rfl
  have eq : nextInactivityScore cfg (hit a i) (isInInactivityLeak s) (a.scores i) =
      (do
        let x ← first
        return if ← isInInactivityLeak s then x else EthLib.Base.Uint64.saturatingSub x cfg.INACTIVITY_SCORE_RECOVERY_RATE) := by
    unfold nextInactivityScore first
    cases hit a i <;> rfl
  dsimp only
  rw [eq,leaking hs nz,firstEq]
  by_cases sm : scored a i < 2^64
  · rw [ite_eq_left sm]
    by_cases ok : a.finalized.toNat < current a
    · rw [ite_eq_left ok,ite_eq_right (by unfold bad;omega : ¬bad a i)]
      simp only [bind,Except.bind,pure,Except.pure,decide_eq_true_eq,hs.rate,adjusted,updated,
        nz,yes,Bool.true_eq_false,or_self,↓reduceIte,recovery]
      apply congrArg Except.ok
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat_of_lt' (by omega : scored a i - (if a.finalized.toNat < current a ∧ current a ≤ a.finalized.toNat + 5 then a.rate.toNat else 0) < 2^64)]
      split
      · rw [UInt64.toNat_ofNat_of_lt' sm,ite_eq_right (by omega)]
        omega
      · rw [toNat_saturatingSub,UInt64.toNat_ofNat_of_lt' sm,ite_eq_left (by omega)]
    · rw [ite_eq_right ok,ite_eq_left (show bad a i from ⟨yes,Or.inl (by omega)⟩)]
      exact ⟨_,rfl⟩
  · rw [ite_eq_right sm,ite_eq_left (show bad a i from ⟨yes,Or.inr (by omega)⟩)]
    exact ⟨_,rfl⟩

end Lantern.Proofs.ProcessInactivityUpdates
