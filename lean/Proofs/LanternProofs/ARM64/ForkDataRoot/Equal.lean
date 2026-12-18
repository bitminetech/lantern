import LanternProofs.ARM64.ForkDataRoot.Safety

namespace Lantern.ARM64.ForkDataRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

theorem good (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity) :
    ∃ f l, Walk e f l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) ∧
      machine.returned e f := by
  obtain ⟨t,h⟩ := prepare he ha space
  obtain ⟨f,l,w,g,ret⟩ := h.tail he ha space
  have hs := goodSafe e a
  have path : Walk e f ((fullTicks a).map (observe e) ++ l) := h.path w
  generalize (fullTicks a).map (observe e) = front at hs path
  refine ⟨f,front ++ l,path,⟨tailResult space h.payload g.result,?_,?_,?_,fun _ _ no => no.elim,
    fun _ => rfl,?_,?_,?_,rfl⟩,ret⟩
  · intro q hq
    change q ∈ dataBytes e true (front++l) at hq
    rw [bytesAppend,h.bytesEq true l,List.mem_append] at hq
    rcases hq with pre | post
    · exact Or.inl (hs.access he true q pre space)
    · exact Or.inl (tailWrite (b := t.mem.read8) space q ((g.writes q post).resolve_right id))
  · intro q hq
    change q ∈ dataBytes e false (front++l) at hq
    rw [bytesAppend,h.bytesEq false l,List.mem_append] at hq
    rcases hq with pre | post
    · exact Or.inl (hs.access he false q pre)
    · rcases g.reads q post with hr | hw | no
      · exact Or.inl (tailRead (b := t.mem.read8) space q hr)
      · exact Or.inr (Or.inl (tailWrite (b := t.mem.read8) space q hw))
      · exact no.elim
  · intro q nw _ ns
    have nr := g.unchanged q (fun w => nw (tailWrite (b := t.mem.read8) space q w))
      (fun no => no.elim) (mt (h.stackEq q).mp ns)
    refine nr.trans (h.payload.outside _ (fun hw => nw ?_))
    exact Mutable.wr (a := a) (p := a.work+32) (n := 72) (by unfold Mutable;omega) space q hw
  · intro c hc
    change c ∈ calls e (front++l) at hc
    have silent : calls e front = [] := hs.silent
    have eq : calls e (front++l) = calls e front ++ calls e l := List.filterMap_append
    rw [eq,silent,List.nil_append] at hc
    exact List.mem_cons_of_mem _ (g.calls c hc)
  · change stackUse e (front++l) ≤ 432
    rw [hs.stackUse]
    have bound : stackUse (tailEnv e t) l ≤ 432 := g.stack
    simpa only [stackUse,tailEnv,h.sp] using bound
  · change (front++l).length ≤ 24 + Lantern.ARM64.lantern_sr_hash.stepBound m (pair a)
    rw [List.length_append]
    exact Nat.add_le_add (show front.length ≤ 24 from Nat.le_trans hs.steps (by decide)) g.steps

theorem short (he : Entry m a) (ha : admitted e m a) (no : ¬required ≤ a.capacity) :
    ∃ f l, Walk e f l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) ∧
      machine.returned e f := by
  obtain ⟨f,w,status,mem,ret⟩ := shortRun he ha no
  have hs := shortSafe e a
  let front := (shortTicks a).map (observe e)
  refine ⟨f,front,w,⟨?_,?_,fun q hq => Or.inl (hs.access he false q hq),
    fun p _ _ _ => congrFun mem p, fun _ _ h => h.elim,fun _ => rfl,?_,?_,?_,rfl⟩,ret⟩
  · change result m a (get f 0).toNat f.mem.read8
    rw [result,ite_eq_right no,status]
    exact ⟨rfl,mem⟩
  · intro q hq
    have none : dataBytes e true front = [] := rfl
    exact (List.not_mem_nil (none ▸ (show q ∈ dataBytes e true front from hq))).elim
  · intro c hc
    exact (List.not_mem_nil (hs.silent ▸ (show c ∈ calls e front from hc))).elim
  · change stackUse e front ≤ 432
    have hz := hs.stackUse []
    rw [List.append_nil] at hz
    rw [hz]
    exact Nat.zero_le _
  · exact Nat.le_trans hs.steps (Nat.le_trans (by decide : 5 ≤ 24) (Nat.le_add_right 24 _))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,g,r⟩ := (Classical.byCases (good he ha) (short he ha))
  refine ⟨⟨f,_,l,w,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique w w'
  exact ⟨g,r⟩

theorem publicEvents {e₁ e₂ : Env} {m₁ m₂ : Reference.Memory}
    (entry₁ : Entry m₁ a) (entry₂ : Entry m₂ a)
    (adm₁ : admitted e₁ m₁ a) (adm₂ : admitted e₂ m₂ a) (pub : SamePublic e₁ e₂)
    {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (walk₁ : Walk e₁ f₁ evs₁) (walk₂ : Walk e₂ f₂ evs₂) :
    evs₁ = evs₂ ∧ calls e₁ evs₁ = calls e₂ evs₂ := by
  have eq : observe e₁ = observe e₂ := by
    funext x
    simp only [observe,atPC,startPC,pub.1,pub.2.2.2.2.2.1]
  by_cases space : required ≤ a.capacity
  · obtain ⟨t,h⟩ := prepare entry₁ adm₁ space
    obtain ⟨t',h'⟩ := prepare entry₂ adm₂ space
    obtain ⟨f,l,w,_⟩ := h.tail entry₁ adm₁ space
    obtain ⟨f',l',w',_⟩ := h'.tail entry₂ adm₂ space
    obtain ⟨_,eq₁⟩ := DWalk.unique walk₁ (h.path w)
    obtain ⟨_,eq₂⟩ := DWalk.unique walk₂ (h'.path w')
    obtain ⟨ev,call⟩ := Lantern.Proofs.ARM64.lantern_sha256_at.publicEvents (tailEnv e₁ t) (tailEnv e₂ t')
      t.mem.read8 t'.mem.read8 (pair a) (tailEntry entry₁ space h.payload).1 (tailEntry entry₂ space h'.payload).1
      (h.admissible entry₁ adm₁ space).2 (h'.admissible entry₂ adm₂ space).2 (h.samePublic h' pub) w w'
    rw [eq₁,eq₂]
    refine ⟨by rw [eq,ev],?_⟩
    have add (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y := List.filterMap_append
    rw [add,add,(goodSafe e₁ a).silent,(goodSafe e₂ a).silent]
    exact congrArg (fun cs => [] ++ cs) call
  · obtain ⟨f,w,_⟩ := shortRun entry₁ adm₁ space
    obtain ⟨f',w',_⟩ := shortRun entry₂ adm₂ space
    obtain ⟨_,eq₁⟩ := DWalk.unique walk₁ w
    obtain ⟨_,eq₂⟩ := DWalk.unique walk₂ w'
    rw [eq₁,eq₂]
    exact ⟨by rw [eq],(shortSafe e₁ a).silent.trans (shortSafe e₂ a).silent.symm⟩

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

end Lantern.ARM64.ForkDataRoot
