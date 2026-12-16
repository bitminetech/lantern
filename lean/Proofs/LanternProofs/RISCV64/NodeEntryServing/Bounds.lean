import LanternProofs.RISCV64.NodeEntryServing.Body

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


open Lantern.Reference (Memory)

def stepBound (m : Lantern.Reference.Memory) (a : Args) := 21 + NodeServing.stepBound m (query a 72) +
  NodeServing.stepBound m (query a 216)

theorem stepsTrace (e : Env) (l : Site) (ent : Entry m a) :
    (trace e m a l).length ≤ stepBound m a := by
  have len72 : (body e l m a 72).length ≤ NodeServing.stepBound m (query a 72) := (NodeServing.safety (model e a l) m (query a 72) (ent.callee (.inl rfl))).steps
  have len216 : (body e l m a 216).length ≤ NodeServing.stepBound m (query a 216) := (NodeServing.safety (model e a l) m (query a 216) (ent.callee (.inr rfl))).steps
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [trace,stepBound,firstTrace,epiEv,retryTrace,testTrace,List.length_append,List.length_cons,List.length_nil,
      ok,ite_true,ite_false] <;> omega

theorem callTrace (h : Layout e a l) (ent : Entry m a) :
    calls e (trace e m a l) = ["lantern_node_serving"] ++
      (if NodeServing.ref m (query a 72) = 0 then ["lantern_node_serving"] else []) := by
  have cl72 : calls e (body e l m a 72) = [] := (NodeServing.safety (model e a l) m (query a 72) (ent.callee (.inl rfl))).silent
  have cl216 : calls e (body e l m a 216) = [] := (NodeServing.safety (model e a l) m (query a 216) (ent.callee (.inr rfl))).silent
  unfold calls at cl72 cl216
  unfold trace calls
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [ok,ite_true,ite_false,List.filterMap_append,cl72,cl216] <;>
    simp [firstTrace,epiEv,retryTrace,testTrace,h.name]

theorem stackTrace (l : Site) (_v : Valid e m a) (ent : Entry m a) :
    stackUse e (trace e m a l) ≤ depth a := by
  apply stackUse_le_of_all
  intro ev hev
  have dim := dims a
  have h0 : (sp e - sp e).toNat ≤ depth a := by simp
  have hf : (sp e - frame e a).toNat ≤ depth a := by
    rw [show sp e - frame e a = addr (own a) by unfold frame;bv_omega,
      addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : own a < 2^64)]
    omega
  change (sp e - ev.sp).toNat ≤ depth a
  have at72 (h : ev ∈ body e l m a 72) : ev.sp = frame e a :=
    ((NodeServing.safety (model e a l) m (query a 72) (ent.callee (.inl rfl))).sp ev h).trans (modelSP e a l)
  have at216 (h : ev ∈ body e l m a 216) : ev.sp = frame e a :=
    ((NodeServing.safety (model e a l) m (query a 216) (ent.callee (.inr rfl))).sp ev h).trans (modelSP e a l)
  revert hev
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [trace,firstTrace,epiEv,retryTrace,testTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      ok,ite_true,ite_false,false_or,or_imp] <;>
    repeat' first | apply And.intro | (rintro rfl; first | exact h0 | exact hf) |
      (intro ht; (first | rw [at72 ht] | rw [at216 ht]); exact hf)

end Lantern.Proofs.RISCV64.NodeEntryServing
