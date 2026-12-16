import LanternProofs.RISCV64.DbFindRoot.Body

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open Lantern.Reference (Memory)

def stepBound (m : Lantern.Reference.Memory) (a : Args) := 19 + DbFind.stepBound m a

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  firstTrace e a l ++ body e l m a ++ restEv e m a l

theorem callTrace (h : Layout e a l) (ent : Entry m a) :
    calls e (trace e m a l) = ["lantern_db_find"] := by
  have cl : calls e (body e l m a) = [] := (DbFind.safety (model e a l) m a ent.toEntry).silent
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  by_cases ok : found m a = missing <;> simp [firstTrace,restEv,testTrace,calcTrace,reload,storeEv,epiEv,h.name,ok]

theorem stepsTrace (e : Env) (l : Site) (ent : Entry m a) :
    (trace e m a l).length ≤ stepBound m a := by
  have len : (body e l m a).length ≤ DbFind.stepBound m a :=
    (DbFind.safety (model e a l) m a ent.toEntry).steps
  by_cases ok : found m a = missing <;>
    simp only [trace,stepBound,firstTrace,restEv,testTrace,calcTrace,reload,storeEv,epiEv,List.length_append,List.length_cons,List.length_nil,
      ok,ite_true,ite_false] <;> omega

theorem stackTrace (l : Site) (_v : Valid e m a) (ent : Entry m a) :
    stackUse e (trace e m a l) ≤ depth a := by
  have safe := DbFind.safety (model e a l) m a ent.toEntry
  apply stackUse_le_of_all
  intro ev hev
  have dim := dims a
  have h0 : (sp e - sp e).toNat ≤ depth a := by simp
  have hf : (sp e - frame e a).toNat ≤ depth a := by
    rw [show sp e - frame e a = addr (own a) by unfold frame;bv_omega,
      addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : own a < 2^64)]
    omega
  change (sp e - ev.sp).toNat ≤ depth a
  simp only [trace,List.mem_append] at hev
  rcases hev with (before|inside)|after
  · simp only [firstTrace,restEv,testTrace,calcTrace,reload,storeEv,epiEv,List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at before
    rcases before with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact h0 | exact hf
  · have he : ev.sp = frame e a := (safe.sp ev inside).trans (modelSP e a l)
    rw [he];exact hf
  · revert after
    by_cases ok : found m a = missing <;>
      simp only [firstTrace,restEv,testTrace,calcTrace,reload,storeEv,epiEv,List.mem_cons,List.not_mem_nil,or_false,List.mem_append,
        ok,ite_true,ite_false,false_or,or_imp] <;>
      repeat' first | apply And.intro | (rintro rfl; first | exact h0 | exact hf)

end Lantern.Proofs.RISCV64.DbFindRoot
