import LanternProofs.RISCV64.ValidatorReward.Trace

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)
variable {xs ys : List Event}


theorem stackTrace (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    stackUse e (trace e m a l xs ys) ≤ depth a := by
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
  rcases hev with before|inside|after
  · simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact h0 | exact hf
  · exact inv.depth _ inside
  · simp only [restEv,List.mem_append] at after
    rcases after with (head|body)|last
    · obtain rfl := List.mem_singleton.mp head;exact hf
    · split at body
      · simp only [List.mem_append] at body
        rcases body with root|look|math|store
        · unfold rootPart at root
          split at root
          · rcases List.mem_append.mp root with pre|inner
            · simp only [rootTrace,List.mem_cons,List.not_mem_nil,or_false] at pre
              rcases pre with rfl|rfl|rfl|rfl <;> exact hf
            · rw [(path.flat _ inner).1];exact hf
          · cases root
        · simp only [lookupTrace,List.mem_cons,List.not_mem_nil,or_false] at look
          rcases look with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hf
        · unfold mathTrace at math
          split at math <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at math <;>
            rcases math with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hf
        · simp only [storeEv,List.mem_cons,List.not_mem_nil,or_false] at store
          rcases store with rfl|rfl <;> exact hf
      · cases body
    · simp only [epiEv,List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl|rfl|rfl <;> first | exact h0 | exact hf

theorem stepsTrace (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    (trace e m a l xs ys).length ≤ stepBound m a := by
  have len := inv.len
  have bound := path.steps
  unfold trace restEv stepBound
  cases hk : l.k <;> split <;>
    simp only [firstTrace,epiEv,rootPart,hk,Bool.false_eq_true,↓reduceIte,rootTrace,lookupTrace,
      mathTrace,storeEv,List.length_append,List.length_cons,List.length_nil] <;> omega

end Lantern.Proofs.RISCV64.ValidatorReward
