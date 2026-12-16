import LanternProofs.RISCV64.SeenAddBlock.Body

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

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



set_option maxHeartbeats 3200000

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 73 + (22*a.count+7)

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  firstTrace e a l ++ body e a l u s ++ tailTrace e m a

theorem callTrace (h : Layout e a l) (ent : Entry m a) (p : Ready e m a l u s) :
    calls e (trace e m a l u s) = ["lantern_seen_find_block"] := by
  have cl : calls e (body e a l u s) = [] := (RootLookup.safety (child e l u s) s.mem (callee e a) (p.data.entry ent)).silent
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
    simp [firstTrace,tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,missTrace,hitTrace,epiEv,h.name,miss,ok]

theorem stepsTrace (ent : Entry m a) (p : Ready e m a l u s) :
    (trace e m a l u s).length ≤ stepBound m a := by
  have len : (body e a l u s).length ≤ 22*a.count + 7 := (RootLookup.safety (child e l u s) s.mem (callee e a) (p.data.entry ent)).steps
  by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
    simp only [trace,stepBound,firstTrace,tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,missTrace,hitTrace,epiEv,
      List.length_append,List.length_cons,List.length_nil,miss,ok,ite_true,ite_false] <;> omega

theorem stackTrace (_v : Valid e m a) (ent : Entry m a) (p : Ready e m a l u s) :
    stackUse e (trace e m a l u s) ≤ depth a := by
  have safe := RootLookup.safety (child e l u s) s.mem (callee e a) (p.data.entry ent)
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
  · revert before
    simp only [firstTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or,or_imp]
    repeat' first | apply And.intro | (rintro rfl; first | exact h0 | exact hf)
  · have he : ev.sp = frame e a := (safe.sp ev inside).trans p.stack
    rw [he];exact hf
  · revert after
    by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
      simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,missTrace,hitTrace,epiEv,List.mem_cons,List.not_mem_nil,or_false,List.mem_append,
        miss,ok,ite_true,ite_false,false_or,or_imp] <;>
      repeat' first | apply And.intro | (rintro rfl; first | exact h0 | exact hf)

end Lantern.Proofs.RISCV64.SeenAddBlock
