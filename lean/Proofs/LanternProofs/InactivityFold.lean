import LanternProofs.InactivityMarks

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


structure Through (a : Args) (xs : Scores a) (i : Nat) : Prop where
  size : xs.data.size = a.validators
  values : ∀ j, j < a.validators →
    xs.data[j]? = some (if j < i then adjusted a j else a.scores j)

private def step (a : Args) (cfg : Config) (s : Pre a) :=
  updateInactivityScore (preset:=GetEligibleValidatorIndices.toEthLibPreset a.preset)
    (fork:=forkToEthLib a.fork) cfg (.ok (marks a)) (isInInactivityLeak s)

private theorem one (he : Entry m a) (hs : Matches a cfg s) (nz : current a ≠ 0)
    (hi : i < a.validators) (yes : eligible a i = true) {xs : Scores a} (h : Through a xs i) :
    let ans := step a cfg s xs (UInt64.ofNat i)
    if bad a i then ∃ err, ans = .error (.accessor (.arith err))
    else ∃ ys, ans = .ok ys ∧ Through a ys (i+1) := by
  have inside : i < xs.data.size := h.size ▸ hi
  have value : xs.data[i] = a.scores i := by
    have eq := h.values i hi
    simpa [Array.getElem?_eq_getElem inside] using eq
  have sc := nextScore hs nz yes
  dsimp only at sc ⊢
  simp only [step,updateInactivityScore,bind,Except.bind,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hi (countLt he)),
    dite_eq_left inside,marked he hi,value,pure,Except.pure]
  split at sc
  · rename_i badScore
    obtain ⟨err,e⟩ := sc
    rw [ite_eq_left badScore,e]
    exact ⟨_,rfl⟩
  · rename_i good
    rw [ite_eq_right good,sc]
    refine ⟨_,rfl,?_,?_⟩
    · simp [h.size]
    · intro j hj
      by_cases eq : i = j
      · subst j;simp [inside]
      · simp [eq,h.values j hj,show j < i+1 ↔ j < i by omega]

private theorem skipped {xs : Scores a} (h : Through a xs i) (no : eligible a i = false) :
    Through a xs (i+1) := by
  refine ⟨h.size,fun j hj => ?_⟩
  rw [h.values j hj]
  by_cases eq : i = j
  · subst j;simp [adjusted,updated,no]
  · simp [show j < i+1 ↔ j < i by omega]

private def rest (a : Args) (cfg : Config) (s : Pre a) (xs : Scores a) (i n : Nat) :=
  (((List.range' i n).filter (eligible a)).map UInt64.ofNat).foldlM (step a cfg s) xs

private inductive Complete (a : Args) : Except TransitionError (Scores a) → Prop
  | ok {ys : Scores a} (good : valid a a.validators) (finish : Through a ys a.validators) : Complete a (.ok ys)
  | failed {j : Nat} (err : EthLib.Base.ArithError) (prior : valid a j) (hi : j < a.validators) (badScore : bad a j) :
      Complete a (.error (.accessor (.arith err)))

private theorem fold (he : Entry m a) (hs : Matches a cfg s) (nz : current a ≠ 0)
    {xs : Scores a} (h : Through a xs i) (good : valid a i) (bound : i+n = a.validators) :
    Complete a (rest a cfg s xs i n) := by
  induction n generalizing i xs with
  | zero =>
    have e : i = a.validators := by omega
    subst i
    simpa [rest,pure,Except.pure] using (Complete.ok good h)
  | succ n ih =>
    have hi : i < a.validators := by omega
    have extend (ok : ¬bad a i) : valid a (i+1) := by
      intro j hj
      by_cases eq : i = j
      · subst j;exact ok
      exact good j (by omega)
    unfold rest
    rw [List.range'_succ,List.filter_cons]
    by_cases yes : eligible a i = true
    · rw [ite_eq_left yes,List.map_cons,List.foldlM_cons]
      have single := one he hs nz hi yes h
      dsimp only at single
      split at single
      · rename_i badScore
        obtain ⟨err,errEq⟩ := single
        rw [errEq]
        exact .failed err good hi badScore
      · rename_i ok
        obtain ⟨ys,hy,h'⟩ := single
        rw [hy]
        exact ih h' (extend ok) (by omega)
    · rw [ite_eq_right yes]
      exact ih (skipped h (Bool.eq_false_iff.mpr yes)) (extend (fun h => yes h.1)) (by omega)

private theorem start (hs : Matches a cfg s) : Through a (s.inactivityScores a.altair) 0 :=
  ⟨hs.size,fun j hj => by simpa using hs.scores j hj⟩

private theorem transition (he : Entry m a) (hs : Matches a cfg s) (nz : current a ≠ 0) :
    processInactivityUpdates cfg s a.altair =
      (do
        let scores ← rest a cfg s (s.inactivityScores a.altair) 0 a.validators
        return { s with inactivityScores := fun _ => scores }) := by
  have ne : getCurrentEpoch s ≠ EthLib.Consensus.GENESIS_EPOCH := by
    rw [Ne,← UInt64.toNat_inj,nowEq hs]
    exact nz
  have z : s.validators.data.size = a.validators := by rw [hs.items];rfl
  unfold processInactivityUpdates
  rw [ite_eq_right ne,eligibleEq he hs nz]
  dsimp only
  rw [show EthLib.Consensus.TIMELY_TARGET_FLAG_INDEX = 1 from rfl,hits he hs nz,z]
  unfold rest
  rw [← List.range_eq_range']
  rfl

private theorem finish (_hs : Matches a cfg s) {xs : Scores a} (h : Through a xs a.validators)
    (eq : processInactivityUpdates cfg s a.altair = .ok { s with inactivityScores := fun _ => xs })
    (stored : Stored a a.validators b) :
    ∃ ys : Scores a,
      processInactivityUpdates cfg s a.altair = .ok { s with inactivityScores := fun _ => ys } ∧
      ys.data.size = a.validators ∧ ∀ j, j < a.validators →
        ys.data[j]? = some (UInt64.ofNat (u64At b (dest a j))) := by
  refine ⟨xs,eq,h.size,fun j hj => ?_⟩
  rw [h.values j hj,(stored j hj).2,ite_eq_left hj,ite_eq_left hj]
  rfl

theorem success (he : Entry m a) (ok : current a = 0 ∨ valid a a.validators)
    (result : HoldsU64 b a.out 0) (stored : Stored a a.validators b) : Success a b := by
  refine ⟨result,stored,fun cfg s hs => ?_⟩
  by_cases zero : current a = 0
  · have hz : getCurrentEpoch s = EthLib.Consensus.GENESIS_EPOCH := by
      rw [← UInt64.toNat_inj,nowEq hs];exact zero
    have same : Through a (s.inactivityScores a.altair) a.validators :=
      ⟨hs.size,fun j hj => by simpa [hj,adjusted,updated,zero] using hs.scores j hj⟩
    refine finish hs same ?_ stored
    unfold processInactivityUpdates
    rw [ite_eq_left hz]
    rfl
  have h := fold he hs zero (start hs) (by intro j hj;omega) (Nat.zero_add _)
  have eq := transition he hs zero
  generalize rest a cfg s (s.inactivityScores a.altair) 0 a.validators = r at h eq
  cases h with
  | ok _ done => exact finish hs done eq stored
  | failed _ _ lt badScore => exact ((ok.resolve_left zero) _ lt badScore).elim

theorem rejected (he : Entry m a) (nz : current a ≠ 0) (lt : i < a.validators)
    (prior : valid a i) (err : bad a i)
    (result : HoldsU64 b a.out 4) (stored : Stored a i b) : Rejected a b := by
  refine ⟨result,⟨i,lt,prior,err,stored⟩,fun cfg s hs => ?_⟩
  have h := fold he hs nz (start hs) (by intro j hj;omega) (Nat.zero_add _)
  have eq := transition he hs nz
  generalize rest a cfg s (s.inactivityScores a.altair) 0 a.validators = r at h eq
  cases h with
  | ok good _ => exact (good _ lt err).elim
  | failed e _ _ _ => exact ⟨e,eq⟩

end Lantern.Proofs.ProcessInactivityUpdates
