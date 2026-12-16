import LanternProofs.RISCV64.ProposerReward.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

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


theorem retire_1101 (h : Active e l u s) :
    Retires e 2 op1101 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 4064#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op1101 _ 2#5 _ rfl hr

theorem retire_6105 (h : Active e l u s) :
    Retires e 2 op6105 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 32#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op6105 _ 2#5 _ rfl hr

theorem retire_0034 (h : Active e l u s) :
    Retires e 2 op0034 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 8#12 2#5 13#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op0034 _ 13#5 _ rfl hr

theorem retire_4321 (h : Active e l u s) :
    Retires e 2 op4321 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 8#12 0#5 6#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op4321 _ 6#5 _ rfl hr

theorem retire_4501 (h : Active e l u s) :
    Retires e 2 op4501 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op4501 _ 10#5 _ rfl hr

theorem retire_e806 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    Retires e 2 ope806 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 ope806 1#5 2#5 16#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_e036 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 0#64) 8) (al : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    Retires e 2 ope036 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 ope036 13#5 2#5 0#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

end Lantern.Proofs.RISCV64.ProposerReward
