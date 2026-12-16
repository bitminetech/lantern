import LanternProofs.X86_64.ValidatorReward.Feed

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


set_option linter.constructorNameAsVariable false
theorem invokeBalance (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (pre : Pre e viewer a l s) (old : l.k = true) : ∃ t tr, Invocation e viewer m a l s t tr := by
  have inp := inputEq v ent pre
  have en := inp.enter ent.balance (tmpSlot h v ent)
  have same : Lantern.Reference.BalanceCall.Inputs m s.mem.read (args e l a) :=
    shifted h v ent (fun p hp =>
      ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm)
  have link : lantern_get_total_active_balance.LinkedAt (child e l s) (args e l a).preset l.epoch l.slot := by
    change lantern_get_total_active_balance.LinkedAt _ a.preset _ _
    rw [← h.preset]
    exact h.link
  have cp : lantern_get_total_active_balance.HasCalleePreset (child e l s) (args e l a).preset :=
    ⟨rfl,rfl,rfl,l.epoch,l.slot,link⟩
  have lim : own l + (child e l s).bound = low l := by unfold low own;rw [old];rfl
  have sub : ∀ p, stack (child e l s) p → stack e p := fun p hp => (subStack (c:=child e l s) h v pre lim p hp).1
  obtain ⟨t,tr,run,closed,pcs,live,len,res,unch,ret,rd,wr,callsEq,bound,_⟩ :=
    lantern_get_total_active_balance.evalIn (child e l s) viewer (fun p st => incl p (sub p st)) s.mem.read (args e l a) (enterBalance h v ent pre old) rfl cp en l.epoch l.slot link

  have write : dataBytes viewer true (obs s tr) = [] := by
    refine wr.trans ?_
    split
    · rfl
    · exact noVisible h v incl
  have pcEq := lantern_get_total_active_balance.pcs_congr same l.callee l.epoch l.slot
  have step : tr.length ≤ lantern_get_total_active_balance.stepBound m a.toArgs := by
    unfold lantern_get_total_active_balance.stepBound
    rw [inp.count]
    change tr.length ≤ 44 + 10 * Lantern.Reference.GetTotalActiveBalance.validatorsCount s.mem.read (args e l a) at len
    exact len
  with_reducible
    simp only [Lantern.Reference.GetTotalActiveBalance.spec,args] at res unch

  have post : Resume e m a l t := by
    refine resume (c:=child e l s) h v pre lim live ret unch ?_
    rw [response,← h.fork,ite_eq_left old]
    unfold GetBaseReward.code total
    with_reducible exact inp.returned (f:=t.mem.read) (tmp:=tmp e l) (code:=(t.regs.get .rax).toNat) res
  refine ⟨t,tr,⟨run_mono (subFetch h old s) run,?_,write,?_,liftBalance h pre old bound⟩,closed,?_,?_,post⟩
  · rw [feed,ite_eq_left old]
    exact rd.trans (BaseReward.readsEq (e:=viewer) same).symm
  · rw [helperCalls,ite_eq_left old];exact callsEq
  · rw [helperPC,ite_eq_left old];exact pcs.trans pcEq.symm
  · unfold BaseReward.stepBound;omega

theorem invokeInc (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (pre : Pre e viewer a l s) (late : l.k = false) : ∃ t tr, Invocation e viewer m a l s t tr := by
  obtain ⟨ce,ca,lk⟩ := enterInc h v ent pre late
  let c := incEnv e l s
  have lim : own l + c.bound = low l := by unfold own low;rw [late];rfl
  have sub := subStack (c:=c) h v pre lim
  obtain ⟨t,tr,o,ret,live,unch,res⟩ := BaseReward.evalIn lk ca ce viewer (fun p hp => incl p (sub _ hp).1)
  have inp := inputEq v ent pre
  have post : Resume e m a l t := by
    refine resume (c:=c) h v pre lim live ret unch ?_
    simp only [response,← h.fork,late,Bool.false_eq_true,ite_false]
    have out := incrementResult (f:=t.mem.read) (st:=(t.regs.get .rax).toNat) (a:=a) (pos:=tmp e l) inp res
    exact out
  have eq (p) (hp : GetTotalActiveBalance.readable m a.toArgs p) : m p = s.mem.read p :=
    ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm
  have same := shifted h v ent eq
  have alt := feedInputs h v ent eq
  simp only [feed,late,Bool.false_eq_true,ite_false] at alt
  refine ⟨t,tr,⟨run_mono (incFetch h late s) o.part.run,?_,?_,?_,?_⟩,o.closed,?_,?_,post⟩
  · simp only [feed,late,Bool.false_eq_true,ite_false]
    refine o.part.readsEq.trans ?_
    rw [matchInc pre,BaseReward.readsEq alt]
  · refine o.part.writesEq.trans ?_
    rw [BaseReward.stores];split
    · exact noVisible h v incl
    · rfl
  · change calls c (obs s tr) = _
    refine o.part.callsEq.trans ?_
    have good : BaseReward.good s.mem.read (args e l a) = BaseReward.good m a.toArgs := by
      rw [← redirectedGood e l m a];unfold BaseReward.good;rw [same.status_eq]
    simp only [helperCalls,late,Bool.false_eq_true,ite_false,BaseReward.rootCalls,good]
  · exact lift (c:=c) h pre lim o.part.bound
  · simp only [helperPC,late,Bool.false_eq_true,ite_false]
    rw [o.pcs]
    exact (incControl (c:=canonicalInc e l) (d:=c) rfl (matchInc pre).symm same
      (by rw [matchInc pre];exact alt) l.toSite).symm
  · have le := o.len
    unfold BaseReward.stepBound lantern_get_total_active_balance.stepBound at le ⊢
    rw [inp.count]
    exact le

theorem invoke (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (pre : Pre e viewer a l s) : ∃ t tr, Invocation e viewer m a l s t tr := by
  cases k : l.k
  · exact invokeInc h v incl ent pre k
  · exact invokeBalance h v incl ent pre k

end Lantern.Proofs.X86_64.ValidatorReward
