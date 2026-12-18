import LanternProofs.ARM64.ChurnUpdate.Layer

namespace Lantern.Proofs.ARM64.ChurnUpdate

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


variable {l : Site}

def childPC (e : Env) (a : Args) (l : Site) (s : State) :=
  let b := childArgs a (tmp e)
  if later a then Lantern.Proofs.ARM64.BalanceChurn.control (sub e a l s) .exit s.mem.read8 b l.toSite
  else Lantern.Proofs.ARM64.ActivationChurn.control (sub e a l s) .balance s.mem.read8 b l

def childReads (e : Env) (a : Args) (s : State) :=
  let b := childArgs a (tmp e)
  if later a then Lantern.Proofs.ARM64.BalanceChurn.accesses e .exit s.mem.read8 b
  else Lantern.Proofs.ARM64.ActivationChurn.accesses e .balance s.mem.read8 b

def childCalls (a : Args) :=
  if later a then (Lantern.Reference.BalanceChurn.spec .exit).callees else (Lantern.Reference.ActivationChurn.spec .balance).callees

set_option linter.constructorNameAsVariable false in
structure Ran (e : Env) (a : Args) (l : Site) (s t : State) (tr : List Event) : Prop where
  walk : DWalk (sub e a l s).prog mkEvent 0 s t tr
  ret : Returned (sub e a l s) t
  unchanged : ∀ p, ¬Within (tmp e) 8 p → ¬stack (sub e a l s) p → t.mem.read8 p = s.mem.read8 p
  perm : ∀ p, t.mem.perm p = s.mem.perm p
  lazy : ∀ p, s.mem.isLazyFree p = false → t.mem.isLazyFree p = false
  res : if later a then Lantern.Reference.BalanceChurn.result .exit s.mem.read8 (childArgs a (tmp e)) (get t 0).toNat t.mem.read8
    else Lantern.Reference.ActivationChurn.result .balance s.mem.read8 (childArgs a (tmp e)) (get t 0).toNat t.mem.read8
  stack : stackUse (sub e a l s) tr ≤ depth a
  steps : tr.length ≤ Lantern.Proofs.ARM64.ActivationChurn.stepBound s.mem.read8 (childArgs a (tmp e))
  reads : dataBytes e false tr = childReads e a s
  writes : dataBytes e true tr = []
  calls : Contract.calls e tr = childCalls a
  control : tr.map Event.pc = childPC e a l s

theorem hideTmp (ha : admitted e m a) :
    Lantern.Proofs.ARM64.ActivationChurn.span8 e (addr (tmp e)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  simp only [List.mem_map,List.mem_range] at hq
  obtain ⟨j,hj,rfl⟩ := hq
  have ft : Fits (tmp e) 8 := localFit ha (i:=48) (by decide)
  have hs := tmpIn ha (Lantern.Proofs.ARM64.BalanceChurn.within_of_add ft hj)
  simp [Lantern.Proofs.ARM64.ActivationChurn.visible,hs]

set_option linter.constructorNameAsVariable false in
theorem runLimit (ha : admitted e m a) (he : Entry .exit m a) (hl : Layout e a l)
    (h : Call e m a s) : ∃ t tr, Ran e a l s t tr := by
  have ent := (h.inputs ha he).enter he (tmpSlot ha he hl.separate)
  have layout := migrateLayer ha hl h
  have v := valid ha he hl h
  have inc (p : Reference.Address) (hp : stack (sub e a l s) p) := (stackSub ha h hp).1
  unfold layer at layout
  unfold ValidChild reads at v
  unfold limitKind at ent
  by_cases late : later a = true
  · have g := of_decide_eq_true late
    rw [ite_eq_left g] at ent
    rw [ite_eq_left late] at layout
    have val : Lantern.Proofs.ARM64.BalanceChurn.Valid .exit (sub e a l s) s.mem.read8 (childArgs a (tmp e)) := by
      simp only [depth,reads,late,ite_true] at v
      exact v
    obtain ⟨t,tr,walk,ret,obs,u,pe,la,res⟩ := Lantern.Proofs.ARM64.BalanceChurn.evalIn layout val ent e inc
    refine ⟨t,tr,walk,ret,u,pe,la,by rw [ite_eq_left late];exact res,by rw [depth,ite_eq_left late];exact obs.stack,
      Nat.le_trans obs.steps (Nat.le_add_left _ _),?_,?_,?_,?_⟩
    · simp only [childReads,late,ite_true];exact obs.reads
    · rw [obs.writes,Lantern.Proofs.ARM64.BalanceChurn.stores]
      split
      · exact hideTmp ha
      · rfl
    · rw [childCalls,ite_eq_left late];exact obs.calls
    · simp only [childPC,late,ite_true];exact obs.control
  · have g : a.fork ≠ .gloas := fun eq => late (decide_eq_true eq)
    rw [ite_eq_right g] at ent
    rw [ite_eq_right late] at layout
    have val : Lantern.Proofs.ARM64.ActivationChurn.Valid .balance (sub e a l s) s.mem.read8 (childArgs a (tmp e)) := by
      simp only [depth,reads,ite_eq_right late] at v
      exact v
    obtain ⟨u,pre⟩ := Lantern.Proofs.ARM64.ActivationChurn.beginCall layout val
    obtain ⟨v',xs,inv⟩ := Lantern.Proofs.ARM64.ActivationChurn.invoke layout val ent pre
    obtain ⟨t,done'⟩ := Lantern.Proofs.ARM64.ActivationChurn.complete layout val ent inv.post
    have obs := Lantern.Proofs.ARM64.ActivationChurn.observed layout val inv
    have ⟨rd,wr⟩ := Lantern.Proofs.ARM64.ActivationChurn.visibleTraceIn inc val inv
    refine ⟨t,Lantern.Proofs.ARM64.ActivationChurn.trace (sub e a l s) .balance s.mem.read8 (childArgs a (tmp e)) l xs,inv.lift _ _ done'.walk,done'.ret,done'.unchanged,done'.perm,done'.lazy,
      by rw [ite_eq_right late];exact done'.result,by rw [depth,ite_eq_right late];exact obs.stack,obs.steps,?_,?_,?_,?_⟩
    · simp only [childReads,ite_eq_right late];exact rd
    · rw [wr,Lantern.Proofs.ARM64.ActivationChurn.stores]
      split
      · exact hideTmp ha
      · rfl
    · rw [childCalls,ite_eq_right late];exact obs.calls
    · simp only [childPC,ite_eq_right late];exact obs.control

end Lantern.Proofs.ARM64.ChurnUpdate
