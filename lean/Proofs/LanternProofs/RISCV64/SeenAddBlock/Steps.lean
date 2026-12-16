import LanternProofs.RISCV64.SeenAddBlock.Invoke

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


theorem retire_7159 (h : Active e l u s) :
    Retires e 2 op7159 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 3984#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op7159 _ 2#5 _ rfl hr

theorem retire_f086 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 96#64) 8) (al : (s.reg 2#5 + 96#64).toNat % 8 = 0) :
    Retires e 2 opf086 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opf086 1#5 2#5 96#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_6210 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 0#64) 8) (al : (s.reg 12#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 12#5 + 0#64) 8 = true) :
    Retires e 2 op6210 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 12#5 12#5 0#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6210 _ 12#5 _ rfl he

theorem retire_6294 (h : Active e l u s)
    (win : RAMWindow (s.reg 13#5 + 0#64) 8) (al : (s.reg 13#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 13#5 + 0#64) 8 = true) :
    Retires e 2 op6294 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 13#5 13#5 0#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6294 _ 13#5 _ rfl he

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

theorem retire_e832 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    Retires e 2 ope832 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 ope832 12#5 2#5 16#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_ec36 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 24#64) 8) (al : (s.reg 2#5 + 24#64).toNat % 8 = 0) :
    Retires e 2 opec36 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opec36 13#5 2#5 24#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_02853283 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 40#64) 8) (al : (s.reg 10#5 + 40#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 10#5 + 40#64) 8 = true) :
    Retires e 4 op02853283 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 10#5 5#5 40#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_03053303 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 48#64) 8) (al : (s.reg 10#5 + 48#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 10#5 + 48#64) 8 = true) :
    Retires e 4 op03053303 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 10#5 6#5 48#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_9516 (h : Active e l u s) :
    Retires e 2 op9516 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 5#5 10#5 10#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op9516 _ 10#5 _ rfl hr

theorem retire_03000393 (h : Active e l u s) :
    Retires e 4 op03000393 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 48#12 0#5 7#5 .ADDI
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op03000393 7#5 _ hr

theorem retire_1010 (h : Active e l u s) :
    Retires e 2 op1010 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 32#12 2#5 12#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op1010 _ 12#5 _ rfl hr

theorem retire_02663023 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 32#64) 8) (al : (s.reg 12#5 + 32#64).toNat % 8 = 0) :
    Retires e 4 op02663023 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 6#5 12#5 32#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_02763423 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 40#64) 8) (al : (s.reg 12#5 + 40#64).toNat % 8 = 0) :
    Retires e 4 op02763423 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 7#5 12#5 40#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_fe08 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 56#64) 8) (al : (s.reg 12#5 + 56#64).toNat % 8 = 0) :
    Retires e 2 opfe08 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opfe08 10#5 12#5 56#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_0005b283 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 0#64) 8) (al : (s.reg 11#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 0#64) 8 = true) :
    Retires e 4 op0005b283 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 5#5 0#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0085b303 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 8#64) 8) (al : (s.reg 11#5 + 8#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 8#64) 8 = true) :
    Retires e 4 op0085b303 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 6#5 8#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_00563023 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 0#64) 8) (al : (s.reg 12#5 + 0#64).toNat % 8 = 0) :
    Retires e 4 op00563023 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 5#5 12#5 0#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_00663423 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 8#64) 8) (al : (s.reg 12#5 + 8#64).toNat % 8 = 0) :
    Retires e 4 op00663423 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 6#5 12#5 8#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_0105b283 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 16#64) 8) (al : (s.reg 11#5 + 16#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 16#64) 8 = true) :
    Retires e 4 op0105b283 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 5#5 16#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0185b303 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 24#64) 8) (al : (s.reg 11#5 + 24#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 24#64) 8 = true) :
    Retires e 4 op0185b303 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 6#5 24#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_00563823 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 16#64) 8) (al : (s.reg 12#5 + 16#64).toNat % 8 = 0) :
    Retires e 4 op00563823 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 5#5 12#5 16#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_00663c23 (h : Active e l u s)
    (win : RAMWindow (s.reg 12#5 + 24#64) 8) (al : (s.reg 12#5 + 24#64).toNat % 8 = 0) :
    Retires e 4 op00663c23 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 6#5 12#5 24#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_85b2 (h : Active e l u s) :
    Retires e 2 op85b2 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 12#5 0#5 11#5 .ADD
  dsimp only at hr
  rw [show s.reg 0#5 = 0#64 by simp [CPU.reg],BitVec.zero_add] at hr
  exact retire_gpr_expanded u s h.view h.board 2 op85b2 _ 11#5 _ rfl hr

theorem retire_03060613 (h : Active e l u s) :
    Retires e 4 op03060613 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 48#12 12#5 12#5 .ADDI
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op03060613 12#5 _ hr

theorem retire_62c6 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 80#64) 8) (al : (s.reg 2#5 + 80#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 80#64) 8 = true) :
    Retires e 2 op62c6 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 5#5 80#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op62c6 _ 5#5 _ rfl he

theorem retire_6366 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 88#64) 8) (al : (s.reg 2#5 + 88#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 88#64) 8 = true) :
    Retires e 2 op6366 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 6#5 88#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6366 _ 6#5 _ rfl he

theorem retire_53fd (h : Active e l u s) :
    Retires e 2 op53fd u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 4095#12 0#5 7#5 .ADDI
  dsimp only at hr
  obtain ⟨v,rt,b,ag⟩ := retire_gpr_expanded u s h.view h.board 2 op53fd _ 7#5 _ rfl hr
  refine ⟨v,rt,b,?_⟩
  change StateAgrees e.canRead v (cpuPut (cpuAdvance s 2) 7#5 ((63#6 : BitVec 6).signExtend 64))
  rw [show (63#6 : BitVec 6).signExtend 64 = (4095#12 : BitVec 12).signExtend 64 by decide]
  rw [show s.reg 0#5 = 0#64 by rfl,BitVec.zero_add] at ag
  exact ag

theorem retire_4501 (h : Active e l u s) :
    Retires e 2 op4501 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op4501 _ 10#5 _ rfl hr

theorem retire_00530533 (h : Active e l u s) :
    Retires e 4 op00530533 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 5#5 6#5 10#5 .ADD
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op00530533 10#5 _ hr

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

theorem retire_92aa (h : Active e l u s) :
    Retires e 2 op92aa u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 10#5 5#5 5#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op92aa _ 5#5 _ rfl hr

theorem retire_06053383 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 96#64) 8) (al : (s.reg 10#5 + 96#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 10#5 + 96#64) 8 = true) :
    Retires e 4 op06053383 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 10#5 7#5 96#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_02853e03 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 40#64) 8) (al : (s.reg 10#5 + 40#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 10#5 + 40#64) 8 = true) :
    Retires e 4 op02853e03 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 10#5 28#5 40#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_41c383b3 (h : Active e l u s) :
    Retires e 4 op41c383b3 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 28#5 7#5 7#5 .SUB
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op41c383b3 7#5 _ hr

theorem retire_03000e13 (h : Active e l u s) :
    Retires e 4 op03000e13 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 48#12 0#5 28#5 .ADDI
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op03000e13 28#5 _ hr

theorem retire_929e (h : Active e l u s) :
    Retires e 2 op929e u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 7#5 5#5 5#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op929e _ 5#5 _ rfl hr

theorem retire_0305 (h : Active e l u s) :
    Retires e 2 op0305 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 1#12 6#5 6#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op0305 _ 6#5 _ rfl hr

theorem retire_02653823 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 48#64) 8) (al : (s.reg 10#5 + 48#64).toNat % 8 = 0) :
    Retires e 4 op02653823 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 6#5 10#5 48#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_0005b803 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 0#64) 8) (al : (s.reg 11#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 0#64) 8 = true) :
    Retires e 4 op0005b803 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 16#5 0#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0085b883 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 8#64) 8) (al : (s.reg 11#5 + 8#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 8#64) 8 = true) :
    Retires e 4 op0085b883 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 17#5 8#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0102b023 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 0#64) 8) (al : (s.reg 5#5 + 0#64).toNat % 8 = 0) :
    Retires e 4 op0102b023 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 16#5 5#5 0#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_0112b423 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 8#64) 8) (al : (s.reg 5#5 + 8#64).toNat % 8 = 0) :
    Retires e 4 op0112b423 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 17#5 5#5 8#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_0105b803 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 16#64) 8) (al : (s.reg 11#5 + 16#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 16#64) 8 = true) :
    Retires e 4 op0105b803 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 16#5 16#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0185b883 (h : Active e l u s)
    (win : RAMWindow (s.reg 11#5 + 24#64) 8) (al : (s.reg 11#5 + 24#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 11#5 + 24#64) 8 = true) :
    Retires e 4 op0185b883 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 11#5 17#5 24#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0102b823 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 16#64) 8) (al : (s.reg 5#5 + 16#64).toNat % 8 = 0) :
    Retires e 4 op0102b823 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 16#5 5#5 16#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_0112bc23 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 24#64) 8) (al : (s.reg 5#5 + 24#64).toNat % 8 = 0) :
    Retires e 4 op0112bc23 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8 u s h.view h.board 17#5 5#5 24#12 win al
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_8516 (h : Active e l u s) :
    Retires e 2 op8516 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 5#5 0#5 10#5 .ADD
  dsimp only at hr
  rw [show s.reg 0#5 = 0#64 by simp [CPU.reg],BitVec.zero_add] at hr
  exact retire_gpr_expanded u s h.view h.board 2 op8516 _ 10#5 _ rfl hr

theorem retire_6642 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 16#64) 8 = true) :
    Retires e 2 op6642 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 12#5 16#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6642 _ 12#5 _ rfl he

theorem retire_f110 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 32#64) 8) (al : (s.reg 10#5 + 32#64).toNat % 8 = 0) :
    Retires e 2 opf110 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opf110 12#5 10#5 32#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_6662 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 24#64) 8) (al : (s.reg 2#5 + 24#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 24#64) 8 = true) :
    Retires e 2 op6662 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 12#5 24#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6662 _ 12#5 _ rfl he

theorem retire_f510 (h : Active e l u s)
    (win : RAMWindow (s.reg 10#5 + 40#64) 8) (al : (s.reg 10#5 + 40#64).toNat % 8 = 0) :
    Retires e 2 opf510 u s := by
  obtain ⟨v,rt,b,ag⟩ := retire_store_8_expanded u s h.view h.board 2 opf510 12#5 10#5 40#12 win al rfl
  refine ⟨v,rt,b,⟨⟨ag.regs.pc,ag.regs.gprs⟩,?_⟩⟩
  intro p hp;rw [ag.ram p hp];rfl

theorem retire_7086 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 96#64) 8) (al : (s.reg 2#5 + 96#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 96#64) 8 = true) :
    Retires e 2 op7086 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 1#5 96#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op7086 _ 1#5 _ rfl he

theorem retire_6165 (h : Active e l u s) :
    Retires e 2 op6165 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 112#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op6165 _ 2#5 _ rfl hr

theorem retire_4505 (h : Active e l u s) :
    Retires e 2 op4505 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 1#12 0#5 10#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op4505 _ 10#5 _ rfl hr

end Lantern.Proofs.RISCV64.SeenAddBlock
