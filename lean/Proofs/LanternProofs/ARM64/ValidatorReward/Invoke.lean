import LanternProofs.ARM64.ValidatorReward.Observation

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

set_option linter.constructorNameAsVariable false

theorem invokeBalanceIn (h : Layout e a l) (v : Admit e m a) (ent : Entry m a)
    (pre : Pre e m a l s) (old : early a = true)
    (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) :
    ∃ t tr, InvocationIn e viewer m a l t tr := by
  obtain ⟨ce,ca,lk⟩ := enterBalance h v ent pre old
  let c := child e l s
  let b := args e a
  have inp := inputEq v ent pre
  obtain ⟨t,tr,walk,pc,rd,wr,cls,_,ok,ret,pe,la⟩ :=
    lantern_get_total_active_balance.evalIn c s.mem.read8 b ce ca l.epoch l.slot lk viewer
      (fun p hp => incl p (stackSub (c:=c) v pre (childBound a) p hp))
  have post : Resume e m a t := by
    refine resumed v (c:=c) pre (childBound a) walk.alive ret
      (fun p hp hs => ok.unchanged p hp (fun hz => hz) hs) pe la ?_
    rw [response,ite_eq_left old]
    have res := Spec.Guarantees.result ok
    simp only [GetTotalActiveBalance.spec] at res
    exact BalanceCall.Inputs.returned (f := (project c t tr).after)
      (code := (project c t tr).status) (tmp := tmp e a) inp res
  refine ⟨t,tr,post,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold BaseReward.readTrace
    rw [BaseReward.readEq (c := b) inp rfl rfl rfl]
    exact rd
  · rw [wr];split
    · rfl
    · apply List.filter_eq_nil_iff.mpr
      intro p hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      have hs := incl _ (tmpIn v _ (BaseReward.within_of_add (slotFits v (k:=40) (by decide)) (List.mem_range.mp hj)))
      simp [BaseReward.visible]
      exact fun bad => (bad hs).elim
  · rw [helperCalls,ite_eq_left old];exact cls
  · exact stackLift v pre (childBound a)
      (BaseReward.mem_stackUse_le_of_foldl (e:=c) (evs:=tr) (bound:=64) ok.stack)
  · have le : tr.length ≤ lantern_get_total_active_balance.stepBound s.mem.read8 (args e a) := ok.steps
    rw [stepEq e inp] at le
    unfold BaseReward.stepBound
    omega
  · rw [helperPC,ite_eq_left old,← samePC e l inp];exact pc
  · intro f ev cont
    apply pre.lift
    rw [h.code,v.matching.mkEvent]
    exact BaseReward.dwalk_compose_call (Nat.le_refl 1) (w1 := lantern_get_total_active_balance.linkedWords l.preset l.callee l.epoch)
      (base1 := l.callee) walk (by rw [← h.code,← v.matching.mkEvent]; exact cont)

theorem invokeInc (h : Layout e a l) (v : Admit e m a) (ent : Entry m a)
    (pre : Pre e m a l s) (late : early a = false) :
    ∃ t tr, Invocation e m a l t tr := by
  obtain ⟨ce,ca,lk⟩ := enterInc h v ent pre late
  let c := incEnv e l s
  let b := args e a
  have inp := inputEq v ent pre
  obtain ⟨t,tr,walk,ret,obs,unch,pe,la,res⟩ := BaseReward.evalIn lk ca ce e
    (stackSub (c:=c) v pre (incBound a late))
  have post : Resume e m a t := by
    refine resumed v (c:=c) pre (incBound a late) walk.alive ret unch pe la ?_
    simp only [response,late,Bool.false_eq_true,ite_false]
    exact incrementResult (a:=a) (pos:=tmp e a) inp res
  refine ⟨t,tr,post,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold BaseReward.readTrace
    rw [BaseReward.readEq (c:=b) inp rfl rfl rfl]
    exact obs.reads
  · rw [obs.writes,BaseReward.stores]
    split
    · exact invisible v
    · rfl
  · simp only [helperCalls,late,Bool.false_eq_true,ite_false]
    change Contract.calls c tr = _
    rw [obs.calls]
    simp only [BaseReward.names,sameStatus e inp,code]
  · exact stackLift v pre (incBound a late) (BaseReward.mem_stackUse_le_of_foldl obs.stack)
  · have le := obs.steps
    unfold BaseReward.stepBound at le ⊢
    rw [stepEq e inp] at le
    exact le
  · simp only [helperPC,late,Bool.false_eq_true,ite_false]
    rw [obs.control]
    refine sameControl (c:=c) (d:=canonical e a l) (m:=s.mem.read8) (n:=m) (b:=args e a) (u:=a.toArgs) rfl pre.sp l.toSite (sameStatus e inp) (samePC e l inp) ?_
    unfold BaseReward.total GetTotalActiveBalance.expectedTotalActiveBalance args
    rw [BalanceCall.redirected_sum,inp.total]
  · intro f ev cont
    apply pre.lift
    rw [h.code,v.matching.mkEvent]
    exact BaseReward.dwalk_compose_call (Nat.le_refl 1) (w1 := BaseReward.linkedWords l.inc l.callee l.root)
      (base1 := l.inc) walk (by rw [← h.code,← v.matching.mkEvent]; exact cont)

theorem invoke (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    ∃ t tr, Invocation e m a l t tr := by
  obtain ⟨s,p⟩ := beginCall h v
  cases k : early a with
  | false => exact invokeInc h v ent p k
  | true => exact invokeBalanceIn h v ent p k e (fun _ st => st)

end Lantern.Proofs.ARM64.ValidatorReward
