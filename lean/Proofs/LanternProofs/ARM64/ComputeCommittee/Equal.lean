import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Trace

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


theorem publicEvents {e₁ e₂ : Env} {m₁ m₂ : Reference.Memory}
    (entry₁ : Entry m₁ a) (entry₂ : Entry m₂ a)
    (adm₁ : admitted e₁ m₁ a) (adm₂ : admitted e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (inputs : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (walk₁ : Walk e₁ e₁.state f₁ evs₁) (walk₂ : Walk e₂ e₂.state f₂ evs₂) :
    evs₁ = evs₂ ∧ calls e₁ evs₁ = calls e₂ evs₂ := by


  obtain ⟨f,l,w,_,hist⟩ := execute entry₁ adm₁
  obtain ⟨f',l',w',_,hist'⟩ := execute entry₂ adm₂
  obtain ⟨_,eq₁⟩ := DWalk.unique walk₁ w
  obtain ⟨_,eq₂⟩ := DWalk.unique walk₂ w'

  rw [eq₁,eq₂]
  exact sameTrace entry₁ entry₂ adm₁ adm₂ pub (publicData entry₁ inputs) hist hist'
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ statePub inputs exec₁ exec₂
  obtain ⟨evs₁, walk₁, proj₁⟩ := exec₁
  obtain ⟨evs₂, walk₂, proj₂⟩ := exec₂
  obtain ⟨evsEq, callsEq⟩ := publicEvents ent₁ ent₂ adm₁ adm₂ statePub inputs walk₁ walk₂
  rcases statePub with ⟨base, text, _, bound, _, sp, _⟩
  have hstk (p : Reference.Address) : stack e₁ p = stack e₂ p := propext (by simp only [stack, sp, bound])
  have himg (p : Reference.Address) : image e₁ p = image e₂ p := propext (by simp only [image, Within, base, text])
  have sameData (b : Bool) : dataBytes e₁ b evs₁ = dataBytes e₂ b evs₂ := by
    rw [evsEq]; unfold dataBytes
    refine congrArg (fun predicate => List.filter predicate _) (funext fun p => ?_)
    have hs : stack e₁ p ↔ stack e₂ p := Iff.of_eq (hstk p)
    have hi : image e₁ p ↔ image e₂ p := Iff.of_eq (himg p)
    by_cases sk : stack e₁ p <;> by_cases im : image e₁ p
    · simp [sk, im, hs.mp sk, hi.mp im]
    · simp [sk, im, hs.mp sk, mt hi.mpr im]
    · simp [sk, im, mt hs.mpr sk, hi.mp im]
    · simp [sk, im, mt hs.mpr sk, mt hi.mpr im]
  rw [proj₁, proj₂]
  exact ⟨sameData false, sameData true, callsEq, rfl, congrArg List.length evsEq⟩


end Lantern.ARM64.ComputeCommittee
