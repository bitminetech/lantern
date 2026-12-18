import LanternProofs.ARM64.ShuffledPermutation.Same

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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


variable {v : Seed} {x : Nat} {l : List Event}


theorem bodySilent (e : Env) (a : Args) (n : Nat) : calls e (bodyLog e a n) = [] := by
  have silent : calls e (identityLog e a n) = [] := flatSilent _ _ (fun _ => rfl) _
  rw [bodyLog,callsApp,callsApp,silent];rfl

theorem sameTrace {e' : Env} {m' : Reference.Memory} {l' : List Event}
    (he : Entry m a) (he' : Entry m' a) (ha : admitted e m a) (ha' : admitted e' m' a)
    (pub : SamePublic e e') (cnt : u64At m a.count = n) (cnt' : u64At m' a.count = n)
    (h : trace e a n v l) (h' : trace e' a n v l') :
    l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.1
  have lim : limitLog e a = limitLog e' a := by
    simp only [limitLog,initial,front,startEvent,ev,slots,atPC,startPC,lo,pub.1,pub.2.2.2.2.2.1]
  have work : workLog e a = workLog e' a := by
    simp only [workLog,lim,ev,atPC,startPC,pub.1,lo]
  have cap : capacityLog e a = capacityLog e' a := by
    simp only [capacityLog,work,ev,atPC,startPC,pub.1,lo]
  have heads : headLog e a = headLog e' a := by
    simp only [headLog,metadata,cap,ev,atPC,startPC,pub.1,lo]
  have fin (z) : closing z e = closing z e' := by
    simp only [closing,recover,back,lastEvent,slots,ev,atPC,startPC,lo,pub.1,pub.2.2.2.2.2.1]
  unfold trace at h h'
  by_cases small : n ≤ 2^40
  case neg =>
    rw [ite_eq_right small] at h h'
    rw [h,h'];exact ⟨by rw [lim,fin],rfl⟩
  rw [ite_eq_left small] at h h'
  by_cases ws : 8+32*buckets n ≤ a.workBytes
  case neg =>
    rw [ite_eq_right ws] at h h'
    rw [h,h'];exact ⟨by rw [work,fin],rfl⟩
  rw [ite_eq_left ws] at h h'
  by_cases os : 24+8*n ≤ a.outBytes
  case neg =>
    rw [ite_eq_right os] at h h'
    rw [h,h'];exact ⟨by rw [cap,fin],rfl⟩
  rw [ite_eq_left os] at h h'
  by_cases zero : n = 0
  · rw [ite_eq_left zero] at h h'
    rw [h,h'];exact ⟨by rw [heads,fin],rfl⟩
  rw [ite_eq_right zero] at h h'
  obtain ⟨xs,hist,rfl⟩ := h
  obtain ⟨ys,hist',rfl⟩ := h'
  obtain ⟨eq,cs⟩ := History.same ha ha' pub ⟨he,cnt,small,ws,os⟩ ⟨he',cnt',small,ws,os⟩ hist hist'
  have ini : initEvents e a = initEvents e' a := by
    funext j;simp only [initEvents,ev,atPC,startPC,pub.1,lo]
  constructor
  · simp only [bodyLog,identityLog,ini,heads,seedCopy,seedEvents,ending,fin,slots,ev,atPC,startPC,pub.1,lo,eq]
  · simp only [callsApp,bodySilent,cs];rfl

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
  have same {b n : Nat} (work : Apart a.work a.workBytes b n) (out : Apart a.out a.outBytes b n)
      (rd : ∀ q, Within b n q → Readable a q) (q) (h : Within b n q) : m₁ q = m₂ q := by
    apply inputs q (rd q h)
    change ¬((Within a.work a.workBytes q ∧ _) ∨ (Within a.out a.outBytes q ∧ _))
    unfold Within Apart at *
    omega
  have cnt := wordEq entry₁.countFit (same entry₁.workCount entry₁.outCount (fun _ h => .inl h))
  have seed : seedAt m₁ a.seed = seedAt m₂ a.seed := by
    apply rootExt
    intro k hk
    exact congrArg UInt8.ofBitVec (same entry₁.workSeed entry₁.outSeed (fun _ h => .inr (.inl h)) _ (inside entry₁.seedFit hk))
  rw [cnt,seed] at hist
  rw [eq₁,eq₂]
  exact sameTrace entry₁ entry₂ adm₁ adm₂ pub cnt rfl hist hist'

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

end Lantern.ARM64.ShuffledPermutation
