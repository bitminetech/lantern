import LanternProofs.RISCV64.ValidatorReward.Frame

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
variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem retire_7139 (h : Active e l u s) :
    Retires e 2 op7139 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 4032#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op7139 _ 2#5 _ rfl hr

theorem retire_7179 (h : Active e l u s) :
    Retires e 2 op7179 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 4048#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op7179 _ 2#5 _ rfl hr

theorem retire_6121 (h : Active e l u s) :
    Retires e 2 op6121 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 64#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op6121 _ 2#5 _ rfl hr

theorem retire_6145 (h : Active e l u s) :
    Retires e 2 op6145 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 48#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op6145 _ 2#5 _ rfl hr

theorem retire_0830 (h : Active e l u s) :
    Retires e 2 op0830 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 24#12 2#5 12#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op0830 _ 12#5 _ rfl hr

theorem retire_0828 (h : Active e l u s) :
    Retires e 2 op0828 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 24#12 2#5 10#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op0828 _ 10#5 _ rfl hr

theorem retire_100c (h : Active e l u s) :
    Retires e 2 op100c u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 32#12 2#5 11#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op100c _ 11#5 _ rfl hr

theorem retire_4501 (h : Active e l u s) :
    Retires e 2 op4501 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op4501 _ 10#5 _ rfl hr

theorem retire_85b2 (h : Active e l u s) :
    Retires e 2 op85b2 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 12#5 0#5 11#5 .ADD
  dsimp only at hr
  rw [show s.reg 0#5 = 0#64 from rfl,BitVec.zero_add] at hr
  exact retire_gpr_expanded u s h.view h.board 2 op85b2 _ 11#5 _ rfl hr

theorem retire_98aa (h : Active e l u s) :
    Retires e 2 op98aa u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 10#5 17#5 17#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op98aa _ 17#5 _ rfl hr

theorem retire_92aa (h : Active e l u s) :
    Retires e 2 op92aa u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 10#5 5#5 5#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op92aa _ 5#5 _ rfl hr

theorem retire_92ae (h : Active e l u s) :
    Retires e 2 op92ae u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 11#5 5#5 5#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op92ae _ 5#5 _ rfl hr

theorem retire_f806 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 48#64) 8) (al : (s.reg 2#5 + 48#64).toNat % 8 = 0) :
    Retires e 2 opf806 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opf806 1#5 2#5 48#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_f006 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 32#64) 8) (al : (s.reg 2#5 + 32#64).toNat % 8 = 0) :
    Retires e 2 opf006 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opf006 1#5 2#5 32#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_e02a (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 0#64) 8) (al : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    Retires e 2 ope02a u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 ope02a 10#5 2#5 0#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_e42e (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 8#64) 8) (al : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    Retires e 2 ope42e u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 ope42e 11#5 2#5 8#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_e836 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    Retires e 2 ope836 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 ope836 13#5 2#5 16#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

end Lantern.Proofs.RISCV64.ValidatorReward
