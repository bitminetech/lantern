import LanternProofs.ARM64.ProposerReward.Return

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

open ValidatorReward (ldrSpEvent mkEvent_str_off)

theorem childControl {e d : Env} {m n : Lantern.Reference.Memory} {a : Args} (l : ValidatorReward.Site)
    (base : e.base = d.base) (sp : e.state.sp = d.state.sp) (he : GetBaseReward.Entry m a)
    (agree : ∀ p, readable m a p → m p = n p) :
    ValidatorReward.control e m a l = ValidatorReward.control d n a l := by
  have inp := BalanceCall.inputs (m₂:=n) he.balance (fun p hp => agree p (.inl hp))
  have status := inp.status_eq
  have st : GetBaseReward.code m a = GetBaseReward.code n a := status
  have loc := GetBaseReward.locationEq he agree
  have fb : ValidatorReward.frameBase e a = ValidatorReward.frameBase d a := by rw [ValidatorReward.frameBase,ValidatorReward.frameBase,sp]
  have value : GetBaseReward.total m a = GetBaseReward.total n a := by
    simp only [GetBaseReward.total,GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]
  have root : ValidatorReward.rootBody e a l (GetBaseReward.total m a) = ValidatorReward.rootBody d a l (GetBaseReward.total n a) := by
    unfold ValidatorReward.rootBody
    have args : ValidatorReward.rootArgs e a = ValidatorReward.rootArgs d a := by simp only [ValidatorReward.rootArgs,ValidatorReward.tmp,fb]
    rw [value,args]
    exact BaseReward.sameEvents _ _ rfl (congrArg addr fb)
  have pcs : BaseReward.pcTrace l.toSite m a.toArgs = BaseReward.pcTrace l.toSite n a.toArgs :=
    lantern_get_total_active_balance.pcs_congr inp _ _ _
  have helper : ValidatorReward.helperPC e m a l = ValidatorReward.helperPC d n a l := by
    unfold ValidatorReward.helperPC
    split
    · exact pcs
    · exact ValidatorReward.sameControl (c:=ValidatorReward.canonical e a l) (d:=ValidatorReward.canonical d a l) rfl (congrArg addr fb)
        l.toSite status pcs value
  simp only [ValidatorReward.control,helper,ValidatorReward.suffixTrace,ValidatorReward.preTrace,ValidatorReward.saveTrace,ValidatorReward.reserveEvent,ValidatorReward.savedArgs,ValidatorReward.middle,ValidatorReward.extra,ValidatorReward.rootTrace,ValidatorReward.readTrace,ValidatorReward.argTrace,ValidatorReward.headerTrace,ValidatorReward.calcTrace,ValidatorReward.writeTrace,ValidatorReward.epilogue,ValidatorReward.atStep,ValidatorReward.row,root,st,ValidatorReward.wrapperPC,base,sp,fb,loc,ValidatorReward.opPos,ValidatorReward.tmp]

def model (e : Env) (a : Args) (l : Site) := child e l { e.state with sp := addr (frameBase e a) }
def inner (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  ValidatorReward.control (model e a l) m (args e a) l.base

structure Invoked (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (t : State) (tr : List Event) : Prop where
  post : Resume e m a t
  reads : dataBytes e false tr = ValidatorReward.accesses e m a
  writes : dataBytes e true tr = []
  calls : Contract.calls e tr = BaseReward.names m a.toArgs
  stack : stackUse e tr ≤ bound a
  steps : tr.length ≤ ValidatorReward.stepBound m a
  pc : tr.map Event.pc = inner e m a l
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ (tr ++ ev))

theorem redirected (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    GetBaseReward.Entry m (args e a) :=
  (same (n:=m) ent (fun _ _ => rfl)).enter ent (tmpSlot h v ent)

theorem invoke (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    ∃ t tr, Invoked e m a l t tr := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨ce,ca,lk⟩ := enter h v ent pre
  let c := child e l s
  have early : GetBaseReward.early (args e a) = true := decide_eq_true ent.fork
  have limit : own a + c.stackBytes ≤ bound a := Nat.le_refl _
  obtain ⟨p,sub⟩ := ValidatorReward.beginCall lk ca
  obtain ⟨b,xs,inv⟩ := ValidatorReward.invokeBalanceIn lk ca ce sub early e (stackSub (c:=c) v pre limit)
  obtain ⟨t,done'⟩ := ValidatorReward.complete lk ca ce inv.post
  have walk := inv.lift _ _ done'.walk
  have inp := inputEq v ent pre
  have post := resumed (t:=t) (c:=c) v pre limit walk.alive done'.ret done'.unchanged done'.perm done'.lazy
    (returned ent inp (tmpSlot h v ent) done'.result)
  have ⟨rd,wr⟩ := ValidatorReward.visibleTraceIn (stackSub (c:=c) v pre limit) ca inv
  have st : GetBaseReward.code s.mem.read8 (args e a) = GetBaseReward.code m a := (inp.statusEq _).symm
  have ack : ∀ q, readable m a q → m q = s.mem.read8 q := fun q hq =>
    (pre.frame.preserved q (fun u => (v.entry.stackApart q u).2.1 hq)).symm
  have loc : GetBaseReward.location s.mem.read8 (args e a) = GetBaseReward.location m a :=
    (GetBaseReward.locationEq ent.base ack).symm
  let tr := ValidatorReward.trace c s.mem.read8 (args e a) l.base xs
  refine ⟨t,tr,post,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show dataBytes e false tr = _ from rd]
    simp only [ValidatorReward.accesses,st,loc]
    unfold BaseReward.readTrace
    rw [BaseReward.readEq (c:=(args e a).toArgs) inp.active rfl rfl rfl]
    rfl
  · rw [show dataBytes e true tr = _ from wr,ValidatorReward.stores]
    split
    · exact invisible v
    · rfl
  · have cls : calls c tr = _ := ValidatorReward.callTrace lk inv
    change calls c tr = _
    rw [cls,ValidatorReward.names,ite_eq_left early,List.nil_append]
    change BalanceCall.status s.mem.read8 (args e a).toArgs = BalanceCall.status m a.toArgs at st
    simp only [BaseReward.names,st]
  · have bd := ValidatorReward.stackTrace ca inv
    rw [ValidatorReward.bound,ite_eq_left early] at bd
    exact stackLift v pre (n:=128) limit (BaseReward.mem_stackUse_le_of_foldl bd)
  · have len := ValidatorReward.boundTrace inv done'.size
    unfold ValidatorReward.stepBound BaseReward.stepBound lantern_get_total_active_balance.stepBound at len ⊢
    rw [inp.active.count]
    exact len
  · apply Eq.trans _ (childControl (e:=model e a l) (d:=c) l.base rfl pre.sp.symm (redirected h v ent)
      (n:=s.mem.read8) ack).symm
    unfold tr ValidatorReward.trace ValidatorReward.control
    rw [List.map_append,List.map_append,inv.pc]
  · intro f ev cont
    apply pre.lift
    rw [h.code,v.matching.mkEvent]
    exact BaseReward.dwalk_compose_call (Nat.le_refl 1)
      (w1 := ValidatorReward.linkedWords true l.preset l.target l.callee l.root)
      (base1 := l.target) walk (by rw [← h.code,← v.matching.mkEvent]; exact cont)

end Lantern.Proofs.ARM64.ProposerReward
