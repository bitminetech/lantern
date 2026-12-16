import LanternProofs.ARM64.ValidatorReward.Trace

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

variable {tr : List Event}
open BaseReward (span8 visible dataAppend)

theorem callTrace (h : Layout e a l) {viewer : Env} (inv : InvocationIn e viewer m a l t tr) :
    calls e (trace e m a l tr) = names m a := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  have r := (rootFacts e a l (total m a)).2.1
  cases hk : early a
  · have name := h.incName hk
    by_cases hp : a.preset = .mainnet <;> by_cases ok : code m a = Status.OK <;>
      simp [names,helperCalls,target,suffixTrace,preTrace,saveTrace,reserveEvent,savedArgs,middle,extra,rootTrace,readTrace,argTrace,headerTrace,calcTrace,writeTrace,epilogue,atStep,row,name,hk,hp,ok,r]
  · by_cases hp : a.preset = .mainnet <;> by_cases ok : BalanceCall.status m a.toArgs = Status.OK <;>
      simp [names,helperCalls,target,suffixTrace,preTrace,saveTrace,reserveEvent,savedArgs,middle,extra,rootTrace,readTrace,argTrace,headerTrace,calcTrace,writeTrace,epilogue,atStep,row,BaseReward.names,code,h.name,h.rootName,hk,hp,ok,r]

theorem stackTrace (v : Admit e m a) {viewer : Env} (inv : InvocationIn e viewer m a l t tr) :
    stackUse e (trace e m a l tr) ≤ bound a := by
  have rm := room v
  have diff : (e.state.sp - addr (frameBase e a)).toNat ≤ bound a := by
    have eq : e.state.sp = addr (frameBase e a) + addr (own a) := by
      rw [frameAddress,rm.1];simp [addr]
    rw [eq,show ∀ x y : BitVec 64, x+y-x = y from by intros;bv_omega,BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le ..) rm.2.2
  have root : ∀ x ∈ rootBody e a l (total m a), (e.state.sp - x.low).toNat ≤ bound a :=
    fun x hx => by rw [(rootFacts e a l (total m a)).2.2 _ hx];exact diff
  have parts (xs ys : List Event) :
      (∀ x ∈ xs ++ ys, (e.state.sp - x.low).toNat ≤ bound a) ↔
      (∀ x ∈ xs, (e.state.sp - x.low).toNat ≤ bound a) ∧
      (∀ x ∈ ys, (e.state.sp - x.low).toNat ≤ bound a) := by
    simp only [List.mem_append,or_imp,forall_and]
  have same : (e.state.sp - e.state.sp).toNat ≤ bound a := by simp
  apply stackUse_le_of_all
  rw [trace,parts,parts]
  refine ⟨?_,BaseReward.mem_stackUse_le_of_foldl inv.stack,?_⟩
  · simp only [preTrace,saveTrace,savedArgs,reserveEvent,row,parts,List.forall_mem_cons,
      List.not_mem_nil,false_implies,true_and,and_true,implies_true,diff,same,and_self]
  · by_cases hp : a.preset = .mainnet <;> by_cases ok : code m a = Status.OK <;>
      by_cases k : early a = true <;>
      simp only [suffixTrace,preTrace,saveTrace,reserveEvent,savedArgs,middle,extra,rootTrace,readTrace,argTrace,headerTrace,calcTrace,writeTrace,epilogue,atStep,row,parts,List.forall_mem_cons,List.not_mem_nil,false_implies,true_and,and_true,
        implies_true,diff,same,and_self,k,hp,ok,Bool.false_eq_true,ite_true,ite_false,root] <;> first | exact root | skip

theorem boundTrace {viewer : Env} (inv : InvocationIn e viewer m a l t tr)
    (limit : code m a = Status.OK → (extra e m a l).length ≤ 462) :
    (trace e m a l tr).length ≤ stepBound m a := by
  have le := inv.steps
  unfold trace suffixTrace stepBound
  by_cases hp : a.preset = .mainnet <;> split <;>
    simp only [preTrace,saveTrace,reserveEvent,savedArgs,middle,rootTrace,readTrace,argTrace,headerTrace,calcTrace,writeTrace,epilogue,atStep,row,hp,ite_true,ite_false,List.length_append,List.length_cons,List.length_nil] <;>
    first | omega | (rename_i ok;have := limit ok;omega)

end Lantern.Proofs.ARM64.ValidatorReward
