import LanternProofs.InactivitySpan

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


open Lantern.Reference.ForkDataRoot (Wrote)

structure Progress (m : Memory) (a : Args) (b : Memory) (i : Nat) : Prop where
  stored : Stored a i b
  same : ∀ q, ¬Within (dest a 0) (8*i) q → b q = m q

theorem begin (he : Entry m a) : Progress m a m 0 :=
  ⟨fun j hj => by simp only [Nat.not_lt_zero,↓reduceIte];exact ⟨(a.scores j).toNat_lt,he.scores j hj⟩,
    fun _ _ => rfl⟩

theorem Progress.read (h : Progress m a b i) (le : i ≤ a.validators) (f : Input a p n) :
    readLE b p n = readLE m p n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte f.fit hl
  have := f.apart
  apply h.same
  unfold Within Apart at *
  omega

theorem Progress.score (h : Progress m a b i) (hi : i < a.validators) :
    u64At b (dest a i) = (a.scores i).toNat := by
  simpa using (h.stored i hi).2

theorem Progress.skip (h : Progress m a b i) (no : eligible a i = false) :
    Progress m a b (i+1) := by
  refine ⟨fun j hj => ?_,fun q hq => h.same q (by unfold Within at *;omega)⟩
  by_cases eq : i = j
  · subst j
    simpa [updated,no] using h.stored i hj
  · simp only [show j < i+1 ↔ j < i by omega]
    exact h.stored j hj

private theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega

theorem Progress.push (he : Entry m a) (h : Progress m a b i) (_hi : i < a.validators)
    (wr : Wrote b c (dest a i) 8 (updated a i)) : Progress m a c (i+1) := by
  refine ⟨fun j hj => ?_,fun q hq => (wr.frame q ?_).trans (h.same q ?_)⟩
  · by_cases eq : i = j
    · subst j
      rw [ite_eq_left (Nat.lt_succ_self _)]
      exact ⟨wr.value ▸ GetEligibleValidatorIndices.u64At_lt c _,wr.value⟩
    · have other := keep wr (destSpan he hj).fit (by unfold dest Apart;omega)
      simp only [show j < i+1 ↔ j < i by omega]
      exact ⟨(h.stored j hj).1,other.trans (h.stored j hj).2⟩
  · unfold Within dest at *;omega
  · unfold Within at *;omega

theorem Progress.finish (he : Entry m a) (h : Progress m a b i) (le : i ≤ a.validators)
    (wr : Wrote b c a.out 8 k) : HoldsU64 c a.out k ∧ Stored a i c ∧
    (∀ q, ¬ Writable a q → c q = m q) := by
  refine ⟨⟨wr.value ▸ GetEligibleValidatorIndices.u64At_lt c _,wr.value⟩,fun j hj => ?_,fun q hq => ?_⟩
  · have := he.stateOut
    have := he.fits
    have other := keep wr (destSpan he hj).fit (by unfold dest Apart at *;omega)
    exact ⟨(h.stored j hj).1,other.trans (h.stored j hj).2⟩
  · exact (wr.frame _ (fun hw => hq (.inl hw))).trans
      (h.same _ (fun hw => hq (.inr (by unfold Within at *;omega))))

theorem genesis (hz : current a = 0) (h : Stored a 0 b) : Stored a a.validators b := by
  intro j hj
  simpa [updated,hz,hj] using h j hj

theorem nextValid (prior : valid a i) (ok : ¬bad a i) : valid a (i+1) := by
  intro j hj
  by_cases eq : i = j
  · subst j;exact ok
  exact prior j (by omega)

end Lantern.Proofs.ProcessInactivityUpdates
