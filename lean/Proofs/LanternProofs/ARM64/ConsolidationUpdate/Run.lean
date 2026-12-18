import LanternProofs.ARM64.ConsolidationUpdate.Output

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


variable {l : Site} {tr : List Event}

set_option linter.constructorNameAsVariable false in
structure Done (e : Env) (m : Reference.Memory) (a : Args) (s f : State) (tr : List Event) : Prop where
  walk : Walk e s f tr
  ret : Returned e f
  frame : Frame e a m f.mem.read8
  result : result .consolidation m a (get f 0).toNat f.mem.read8

theorem Done.prepend {xs ys : List Event} {f : State} (w : Segment e s t xs)
    (d : Done e m a t f ys) : Done e m a s f (xs ++ ys) :=
  ⟨w d.walk,d.ret,d.frame,d.result⟩

def returnLog (e : Env) := [ev e 46] ++ back e
def updateLog (e : Env) (m : Reference.Memory) (a : Args) :=
  queueLog e a ++ calcLog e (x m a) ++
    (match (x m a).evaluate with | .error _ => badLog e a | .ok _ => okLog e a)
def tailLog (e : Env) (m : Reference.Memory) (a : Args) :=
  gateLog e m a ++ if code m a = Status.BUFFER_TOO_SMALL then back e else
    (if code m a = Status.OK then updateLog e m a else badLog e a) ++ returnLog e

set_option linter.constructorNameAsVariable false in
theorem doneOk (ha : admitted e m a) (h : Exit e m a s)
    (res : result .consolidation m a Status.OK s.mem.read8) :
    ∃ f, Done e m a s f (returnLog e) := by
  obtain ⟨t,ht,wt,t0,_,mt⟩ := register ha h.ready (by decide) (op:=movZ 0 0) rfl rfl rfl
    0 (by decide) _ (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.ready.sp,rfl,rfl⟩)
  obtain ⟨f,wf,ret,mf,f0⟩ := finish ha ht (mt.symm ▸ h.saved)
  refine ⟨f,wt wf,ret,?_,?_⟩
  · rw [mf,mt];exact h.frame
  · rw [f0,t0,mf,mt];exact res

theorem update (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (ok : code m a = Status.OK) (h : Base e m a s 12) (sv : Saved e s.mem.read8)
    (val : HoldsU64 s.mem.read8 (tmp e) (x m a).rate) :
    ∃ t, Exit e m a t ∧ Segment e s t (updateLog e m a) ∧ result .consolidation m a Status.OK t.mem.read8 := by
  obtain ⟨u,hu,wu,u6,u7,u3⟩ := loadQueue ha he h sv val
  obtain ⟨v,wv,hv⟩ := compute ha hu (bounded he (isOk.mp ok).2) u6 u7 u3
  unfold Computed at hv
  unfold updateLog
  cases eq : (x m a).evaluate with
  | error err =>
    rw [eq] at hv
    obtain ⟨t,ht,wt,r⟩ := failWrite ha he hl hv
    exact ⟨t,ht,(wu.join wv).join wt,errorResult he ok eq r⟩
  | ok pair =>
    rcases pair with ⟨ep,left⟩
    rw [eq] at hv
    obtain ⟨t,ht,wt,r⟩ := written ha he hv.1 hv.2.2.1 hv.2.1 hv.2.2.2.2 hv.2.2.2.1
    exact ⟨t,ht,(wu.join wv).join wt,successResult he ok eq r⟩

set_option linter.constructorNameAsVariable false in
theorem afterCall (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Resume e m a s) : ∃ f, Done e m a s f (tailLog e m a) := by
  obtain ⟨u,wu,hu⟩ := gate ha h
  unfold Gate at hu
  unfold tailLog
  by_cases small : code m a = Status.BUFFER_TOO_SMALL
  · rw [ite_eq_left small] at hu ⊢
    obtain ⟨f,wf,ret,mf,f0⟩ := finish ha hu.1 hu.2.1
    refine ⟨f,wu wf,ret,?_,?_⟩
    · rw [mf];exact fun q _ hs => hu.2.2.1 q hs
    · rw [mf,f0,hu.2.2.2]
      exact shortResult .consolidation small (fun q hq => hu.2.2.1 q (hl.separate q hq))
  rw [ite_eq_right small] at hu ⊢
  by_cases ok : code m a = Status.OK
  · rw [ite_eq_left ok] at hu ⊢
    obtain ⟨t,ht,wt,res⟩ := update ha he hl ok hu.1 hu.2.1 hu.2.2
    obtain ⟨f,d⟩ := doneOk ha ht res
    exact ⟨f,Done.prepend wu (Done.prepend wt d)⟩
  · rw [ite_eq_right ok] at hu ⊢
    obtain ⟨t,ht,wt,r⟩ := failWrite ha he hl hu
    obtain ⟨f,d⟩ := doneOk ha ht (invalidResult .consolidation small ok r)
    exact ⟨f,Done.prepend wu (Done.prepend wt d)⟩

def trace (e : Env) (m : Reference.Memory) (a : Args) (tr : List Event) :=
  (before e a ++ tr) ++ tailLog e m a

theorem run (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l) :
    ∃ s t tr f, Call e m a s ∧ Ran e a l s t tr ∧ Done e m a e.state f (trace e m a tr) := by
  obtain ⟨s,h⟩ := invoke ha
  obtain ⟨t,tr,w⟩ := runLimit ha he hl h
  obtain ⟨f,d⟩ := afterCall ha he hl (resume ha he hl h w)
  exact ⟨s,t,tr,f,h,w,Done.prepend (splice ha h w) d⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
