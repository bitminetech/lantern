import LanternProofs.ARM64.ComputeDomain.Safety

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Walk e e.state f l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) ∧
      machine.returned e f := by
  obtain ⟨s,h⟩ := before ha
  obtain ⟨t,l,w,g,r⟩ := h.run he ha
  obtain ⟨f,u,ret,res,frame⟩ := completed he ha r
  have walk : Walk e e.state f (trace e a l) := by
    rw [trace,List.append_assoc]
    exact h.path (dwalk_shift_bind w u)
  refine ⟨f,_,walk,⟨res,fun q hq => Or.inl (access he ha h g true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,?_,
    traceStack ha h g.stack,?_,rfl⟩,ret⟩
  · intro q hq
    exact (show Readable a q ∨ Writable a q from access he ha h g false q hq).imp id Or.inl
  · intro c hc
    change c ∈ calls e (trace e a l) at hc
    rw [traceCalls ha] at hc
    exact List.mem_cons.mpr ((List.mem_cons.mp hc).imp id (g.calls c))
  · have bound : l.length ≤ ForkDataRoot.stepBound s.mem.read8 (fork a (dst e)) := g.steps
    apply Nat.le_trans (lengthBound e a l)
    exact Nat.add_le_add (Nat.le_refl 24) bound

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique w w'
  exact ⟨g,r⟩

theorem publicEvents {e₁ e₂ : Env} {m₁ m₂ : Reference.Memory}
    (entry₁ : Entry m₁ a) (entry₂ : Entry m₂ a)
    (adm₁ : admitted e₁ m₁ a) (adm₂ : admitted e₂ m₂ a) (pub : SamePublic e₁ e₂)
    {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (walk₁ : Walk e₁ e₁.state f₁ evs₁) (walk₂ : Walk e₂ e₂.state f₂ evs₂) :
    evs₁ = evs₂ ∧ calls e₁ evs₁ = calls e₂ evs₂ := by

  obtain ⟨s,h⟩ := before adm₁
  obtain ⟨s',h'⟩ := before adm₂
  obtain ⟨t,l,w,_,r⟩ := h.run entry₁ adm₁
  obtain ⟨t',l',w',_,r'⟩ := h'.run entry₂ adm₂
  obtain ⟨f,u,_⟩ := completed entry₁ adm₁ r
  obtain ⟨f',u',_⟩ := completed entry₂ adm₂ r'
  obtain ⟨_,eq₁⟩ := DWalk.unique walk₁ (h.path (dwalk_shift_bind w u))
  obtain ⟨_,eq₂⟩ := DWalk.unique walk₂ (h'.path (dwalk_shift_bind w' u'))
  have eq : dst e₁ = dst e₂ := by rw [dst,dst,low,low,pub.2.2.2.2.2.1]
  have ent := (h'.prepared adm₂).entry entry₂
  have ad := h'.admissible entry₂ adm₂
  rw [← eq] at ent ad
  obtain ⟨evs,cs⟩ := ForkDataRoot.publicEvents ((h.prepared adm₁).entry entry₁) ent
    (h.admissible entry₁ adm₁) ad (h.samePublic h' pub) w w'
  rw [eq₁,eq₂,← List.append_assoc,← List.append_assoc]
  change trace e₁ a l = trace e₂ a l' ∧ calls e₁ (trace e₁ a l) = calls e₂ (trace e₂ a l')
  constructor
  · simp only [trace,front,post,body,back,ev,startEvent,callEvent,endEvent,atPC,startPC,
      ForkDataRoot.startPC,slots,dst,low,pub.1,pub.2.2.2.2.2.1,evs]
  · rw [traceCalls adm₁,traceCalls adm₂]
    exact congrArg (List.cons _) (show calls e₁ l = calls e₂ l' from cs)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ statePub _ exec₁ exec₂
  obtain ⟨evs₁, walk₁, proj₁⟩ := exec₁
  obtain ⟨evs₂, walk₂, proj₂⟩ := exec₂
  obtain ⟨evsEq, callsEq⟩ := publicEvents ent₁ ent₂ adm₁ adm₂ statePub walk₁ walk₂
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

end Lantern.ARM64.ComputeDomain
