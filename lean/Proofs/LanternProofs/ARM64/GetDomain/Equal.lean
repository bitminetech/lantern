import LanternProofs.ARM64.GetDomain.Tail

namespace Lantern.ARM64.GetDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetDomain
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

open Lantern.ARM64.ForkDataRoot (platform field addImm byteIn)
open Lantern.Reference.ForkDataRoot (Wrote)

attribute [local irreducible] selected
abbrev Walk (e : Env) (f : State) (l : List Event) :=
  DWalk e.prog e.mkEvent 0 e.state f l

private theorem stackBound {e : Env} {t : State} (l : List Event)
    (h : Transfer e m a t) (bound : stackUse (sub e t) l ≤ 496) :
    stackUse e (front e a ++ l) ≤ 496 := by
  rw [stackFront]
  simpa only [stackUse,sub,h.sp] using bound

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Walk e f l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) ∧
      machine.returned e f := by
  obtain ⟨t,h⟩ := prepare he ha
  obtain ⟨f,l,w,g,⟨⟨pc,sp,saved,x18⟩,fp⟩⟩ := ComputeDomain.realize he.childEntry (h.admissible he ha)
  have ret : machine.returned e f :=
    ⟨⟨pc.trans (h.saved 30 (by decide) (by decide) (by decide)),sp.trans h.sp,
      fun k lo hi => (saved k lo hi).trans (h.saved k (by omega) (by omega) (by omega)),
      x18.trans (h.saved 18 (by decide) (by decide) (by decide))⟩,
      Eq.trans (show platform f = platform t from fp) h.fp⟩
  have path : Walk e f (front e a ++ l) := h.path w
  have bs := stackBound l h g.stack
  have silent : calls e (front e a) = [] := rfl
  have noWrites : dataBytes e true (front e a) = [] := rfl
  have rs := frontReads (e := e) he
  have len : (front e a).length = 10 := rfl
  generalize front e a = xs at path bs silent noWrites rs len
  refine ⟨f,xs ++ l,path,⟨fromChild g.result,?_,?_,?_,fun _ _ no => no.elim,
    fun _ => rfl,?_,bs,?_,rfl⟩,ret⟩
  · intro q hq
    change q ∈ dataBytes e true (xs ++ l) at hq
    rw [ForkDataRoot.bytesAppend,h.bytesEq true l,noWrites,
      List.nil_append] at hq
    exact g.writes q hq
  · intro q hq
    change q ∈ dataBytes e false (xs ++ l) at hq
    rw [ForkDataRoot.bytesAppend,h.bytesEq false l,List.mem_append] at hq
    rcases hq with pre | post
    · exact .inl (rs q pre)
    · exact (g.reads q post).imp he.readChild id
  · intro q nw ns sk
    exact g.unchanged q nw ns (mt (h.stackEq q).mp sk)
  · intro c hc
    change c ∈ calls e (xs ++ l) at hc
    have eq : calls e (xs ++ l) = calls e (xs) ++ calls e l := List.filterMap_append
    rw [eq,silent,List.nil_append] at hc
    exact List.mem_cons_of_mem _ (g.calls c hc)
  · change (xs ++ l).length ≤ 10 + ComputeDomain.stepBound m (child m a)
    rw [List.length_append,len]
    exact Nat.add_le_add (Nat.le_refl 10) g.steps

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
    (inputs : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (walk₁ : Walk e₁ f₁ evs₁) (walk₂ : Walk e₂ f₂ evs₂) :
    evs₁ = evs₂ ∧ calls e₁ evs₁ = calls e₂ evs₂ := by

  obtain ⟨t,h⟩ := prepare entry₁ adm₁
  obtain ⟨t',h'⟩ := prepare entry₂ adm₂
  have ad := h.admissible entry₁ adm₁
  have ad' := h'.admissible entry₂ adm₂
  obtain ⟨f,l,w,_,_⟩ := ComputeDomain.realize entry₁.childEntry ad
  obtain ⟨f',l',w',_,_⟩ := ComputeDomain.realize entry₂.childEntry ad'
  obtain ⟨_,eq₁⟩ := DWalk.unique walk₁ (h.path w)
  obtain ⟨_,eq₂⟩ := DWalk.unique walk₂ (h'.path w')
  have ent := entry₂.childEntry
  have eq := publicChild entry₁ inputs
  have sel : selected m₁ a = selected m₂ a := congrArg ComputeDomain.Args.version eq
  rw [← eq] at ent ad'
  obtain ⟨evs,cs⟩ := ComputeDomain.publicEvents entry₁.childEntry ent ad ad'
    (h.samePublic h' pub sel) w w'
  have obs : observe e₁ = observe e₂ := by
    funext x
    simp only [observe,atPC,startPC,pub.1,pub.2.2.2.2.2.1]
  rw [eq₁,eq₂]
  constructor
  · rw [obs,evs]
  · have silent (env : Env) (xs : List Event) : calls env (front env a ++ xs) = calls env xs := by
      have z : calls env (front env a) = [] := rfl
      have eq : calls env (front env a ++ xs) = calls env (front env a) ++ calls env xs := List.filterMap_append
      rw [eq,z,List.nil_append]
    rw [silent,silent]
    exact cs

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

end Lantern.ARM64.GetDomain
