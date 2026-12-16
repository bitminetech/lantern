import LanternProofs.ARM64.ValidatorReward.Resume

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

def canonical (e : Env) (a : Args) (l : Site) :=
  incEnv e l { e.state with sp := addr (frameBase e a) }

def helperPC (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  if early a then BaseReward.pcTrace l.toSite m a.toArgs
  else BaseReward.control (canonical e a l) m a.toArgs l.toSite

def helperCalls (m : Lantern.Reference.Memory) (a : Args) :=
  if early a then ["lantern_get_current_epoch","lantern_compute_epoch_at_slot"]
  else BaseReward.names m a.toArgs

structure InvocationIn (e viewer : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (t : State) (tr : List Event) : Prop where
  post : Resume e m a t
  reads : dataBytes viewer false tr = BaseReward.readTrace viewer m a.toArgs
  writes : dataBytes viewer true tr = []
  calls : Contract.calls e tr = helperCalls m a
  stack : stackUse e tr ≤ bound a
  steps : tr.length ≤ BaseReward.stepBound m a.toArgs
  pc : tr.map Event.pc = helperPC e m a l
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ (tr ++ ev))

abbrev Invocation (e : Env) := InvocationIn e e

variable {n : Lantern.Reference.Memory}

theorem sameStatus (e : Env) (inp : BalanceCall.Inputs m n a.toArgs) :
    BalanceCall.status n (args e a) = code m a := by
  rw [code,inp.status_eq]
  unfold BalanceCall.status args
  rw [BalanceCall.redirected_sum]
  rfl

theorem samePC (e : Env) (l : Site) (inp : BalanceCall.Inputs m n a.toArgs) :
    BaseReward.pcTrace l.toSite n (args e a) = BaseReward.pcTrace l.toSite m a.toArgs := by
  have eq : BaseReward.pcTrace l.toSite m a.toArgs = BaseReward.pcTrace l.toSite n a.toArgs :=
    lantern_get_total_active_balance.pcs_congr inp _ _ _
  rw [eq]
  unfold BaseReward.pcTrace
  dsimp only
  have ov : decide (lantern_get_total_active_balance.overflows n (args e a)) =
      decide (lantern_get_total_active_balance.overflows n a.toArgs) := by
    rw [decide_eq_decide]
    unfold lantern_get_total_active_balance.overflows args
    rw [BalanceCall.redirected_sum]
  rw [ov,← BaseReward.visitsEq (c:=args e a) inp rfl rfl,inp.visits]
  rfl

theorem sameControl {c d : Env} (hb : c.base = d.base) (hs : c.state.sp = d.state.sp)
    {b u : GetTotalActiveBalance.Args} (site : BaseReward.Site)
    (status : BalanceCall.status m b = BalanceCall.status n u)
    (pcs : BaseReward.pcTrace site m b = BaseReward.pcTrace site n u)
    (val : BaseReward.total m b = BaseReward.total n u) :
    BaseReward.control c m b site = BaseReward.control d n u site := by
  have root : BaseReward.rootBody c site (BaseReward.total m b) =
      BaseReward.rootBody d site (BaseReward.total n u) := by
    unfold BaseReward.rootBody
    have ar : BaseReward.rootArgs c = BaseReward.rootArgs d := by
      simp only [BaseReward.rootArgs,BaseReward.tmp,hs]
    rw [val,ar]
    exact BaseReward.sameEvents _ _ rfl (congrArg (· - 48#64) hs)
  simp only [BaseReward.control,pcs,BaseReward.suffixTrace,hb,hs,status,root]
  have math : (BaseReward.mathTrace b d.base d.state.sp).map Event.pc =
      (BaseReward.mathTrace u d.base d.state.sp).map Event.pc := by
    simp only [BaseReward.mathTrace,List.map_cons,List.map_nil]
  split <;> simp only [List.map_append,List.map_cons,math]

theorem stepEq (e : Env) (inp : BalanceCall.Inputs m n a.toArgs) :
    lantern_get_total_active_balance.stepBound n (args e a) =
    lantern_get_total_active_balance.stepBound m a.toArgs := by
  unfold lantern_get_total_active_balance.stepBound
  rw [inp.count];rfl

end Lantern.Proofs.ARM64.ValidatorReward
