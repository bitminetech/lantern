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


theorem retire_6502 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 0#64) 8) (al : (s.reg 2#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 0#64) 8 = true) :
    Retires e 2 op6502 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 10#5 0#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6502 _ 10#5 _ rfl he

theorem retire_65a2 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 8#64) 8) (al : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 8#64) 8 = true) :
    Retires e 2 op65a2 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 11#5 8#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op65a2 _ 11#5 _ rfl he

theorem retire_618c (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 0#64) 8) (al : (s.reg 11#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 0#64) 8 = true) :
    Retires e 2 op618c u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 11#5 11#5 0#12 bn (h.view.regs.next _) rn win al rd
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero] at he
  exact retire_gpr_expanded u s h.view h.board 2 op618c _ 11#5 _ rfl he

theorem retire_7302 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 32#64) 8) (al : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 32#64) 8 = true) :
    Retires e 2 op7302 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 6#5 32#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op7302 _ 6#5 _ rfl he

theorem retire_6e42 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 16#64) 8 = true) :
    Retires e 2 op6e42 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 28#5 16#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6e42 _ 28#5 _ rfl he

theorem retire_70c2 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 48#64) 8) (al : (s.reg 2#5 + 48#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 48#64) 8 = true) :
    Retires e 2 op70c2 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 1#5 48#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op70c2 _ 1#5 _ rfl he

theorem retire_63e2 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 24#64) 8) (al : (s.reg 2#5 + 24#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 24#64) 8 = true) :
    Retires e 2 op63e2 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 7#5 24#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op63e2 _ 7#5 _ rfl he

theorem retire_7082 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 32#64) 8) (al : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 32#64) 8 = true) :
    Retires e 2 op7082 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 1#5 32#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op7082 _ 1#5 _ rfl he

theorem retire_0008b303 (h : Active e l u s)
    (win : RAMWindow (s.reg 17#5 + 0#64) 8) (al : (s.reg 17#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 17#5 + 0#64) 8 = true) :
    Retires e 4 op0008b303 u s := by
  let next := setNextPC u (cpuAdvance s 4).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 4).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 17#5 6#5 0#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr u s h.view h.board 4 op0008b303 6#5 _ he

theorem retire_0008b283 (h : Active e l u s)
    (win : RAMWindow (s.reg 17#5 + 0#64) 8) (al : (s.reg 17#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 17#5 + 0#64) 8 = true) :
    Retires e 4 op0008b283 u s := by
  let next := setNextPC u (cpuAdvance s 4).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 4).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 17#5 5#5 0#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr u s h.view h.board 4 op0008b283 5#5 _ he

theorem retire_0502b283 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 80#64) 8) (al : (s.reg 5#5 + 80#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 5#5 + 80#64) 8 = true) :
    Retires e 4 op0502b283 u s := by
  let next := setNextPC u (cpuAdvance s 4).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 4).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 5#5 5#5 80#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr u s h.view h.board 4 op0502b283 5#5 _ he

theorem retire_005e3023 (h : Active e l u s)
    (win : RAMWindow (s.reg 28#5) 8) (al : (s.reg 28#5).toNat % 8 = 0) :
    Retires e 4 op005e3023 u s := by
  have ha0 : s.reg 28#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 28#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 u s h.view h.board 5#5 28#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hagree'' : StateAgrees e.canRead m' (cpuStep s op005e3023) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rw [ha0]; rfl
  exact ⟨m',hret,hboard',hagree''⟩

end Lantern.Proofs.RISCV64.ValidatorReward
