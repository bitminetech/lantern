import LanternProofs.ARM64.MerkleRoot.Local

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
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
  obtain ⟨s,h,start⟩ := before he ha
  obtain ⟨f,l,w,history,ret,z,out,frame⟩ := runLoop he ha h
  have safe := (prefixSafe he ha).join (history.safe he ha)
  have total : (prefixEvents e a ++ l).length ≤ 8800 + 8600*a.count := by
    rw [List.length_append,show (prefixEvents e a).length = 17 by rfl]
    have := history.length
    omega
  have res : result m a (get f 0).toNat f.mem.read8 := by
    refine ⟨?_,?_⟩
    · rw [z];rfl
    · rw [calculate_eq he]
      rw [Args.z,Nat.sub_self,Nat.add_zero] at out
      exact congrArg Except.ok out.symm
  have walk : Walk e e.state f (prefixEvents e a ++ l) := start w
  refine ⟨f,_,walk,?_,ret⟩
  generalize prefixEvents e a ++ l = xs at safe total ⊢
  refine ⟨res,fun q hq => Or.inl (safe.access true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,safe.names,
    stackUse_le_of_all e _ 688 safe.low,total,rfl⟩
  intro q hq
  exact (show Readable a q ∨ Writable a q from safe.access false q hq).imp id Or.inl

theorem passCalls (ha : admitted e m a) (p idx n cur : Nat) (l : List Event) :
    calls e (passEvents e a p idx n cur l) = "lantern_sr_hash" :: calls e l := by
  have c : calls e (choose e n idx) = [] := by unfold choose;split_ifs <;> rfl
  rw [passEvents,prepareEvents,callsApp,callsApp,c,callsApp,
    show calls e (copies e (lptr n idx cur p) (rptr a (low e+224) n idx cur p)) = [] by rfl,
    show calls e (setupEvents e) = [e.calleeName e.base] by rfl,ha.1.call]
  rfl

theorem History.same {e' : Env} {m' : Reference.Memory} {idx cur : Nat} {l l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : SamePublic e e')
    (h : History e a p idx n cur l) (h' : History e' a p idx n cur l') :
    l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 256) pub.2.2.2.2.2.1
  induction h generalizing l' with
  | stop x y hash =>
    cases h' with
    | stop _ _ hash' =>
      obtain ⟨eq,cs⟩ := HashRun.same ha ha' hash hash' pub
      constructor
      · simp only [passEvents,prepareEvents,choose,copies,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
          List.flatMap_cons,List.flatMap_nil,copyEvents,buf,setupEvents,callEvent,postEvents,outEvents,
          recover,back,endEvent,slots,ev,atPC,startPC,lo,pub.1,pub.2.2.2.2.2.1,eq]
      · rw [callsApp,callsApp,passCalls ha,passCalls ha',cs];rfl
  | @more s t log p idx n cur tail loc branch hash rest ih =>
    cases h' with
    | @more s' t' log' _ _ _ _ tail' _ _ hash' rest' =>
      rw [← lo] at rest'
      obtain ⟨events,names⟩ := ih rest'
      obtain ⟨eq,cs⟩ := HashRun.same ha ha' hash hash' pub
      constructor
      · simp only [passEvents,prepareEvents,choose,copies,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
          List.flatMap_cons,List.flatMap_nil,copyEvents,buf,setupEvents,callEvent,advanceEvents,ev,
          atPC,startPC,lo,pub.1,events,eq]
      · rw [callsApp,callsApp,callsApp,callsApp,passCalls ha,passCalls ha',names,cs];rfl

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

  obtain ⟨s,h,start⟩ := before entry₁ adm₁
  obtain ⟨s',h',start'⟩ := before entry₂ adm₂
  obtain ⟨f,l,w,hist,_⟩ := runLoop entry₁ adm₁ h
  obtain ⟨f',l',w',hist',_⟩ := runLoop entry₂ adm₂ h'
  obtain ⟨_,eq₁⟩ := DWalk.unique walk₁ (start w)
  obtain ⟨_,eq₂⟩ := DWalk.unique walk₂ (start' w')
  obtain ⟨evs,cs⟩ := hist.same adm₁ adm₂ pub hist'
  rw [eq₁,eq₂]
  constructor
  · have frontEq : prefixEvents e₁ a = prefixEvents e₂ a := by
      have lo : low e₁ = low e₂ := congrArg (fun x : BitVec 64 => x.toNat - 256) pub.2.2.2.2.2.1
      unfold prefixEvents front startEvent ev slots atPC startPC
      rw [lo,pub.1,pub.2.2.2.2.2.1]
    exact congrArg₂ (fun x y : List Event => x ++ y) frontEq evs
  · rw [callsApp,callsApp,cs]
    rfl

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

end Lantern.ARM64.MerkleRoot
