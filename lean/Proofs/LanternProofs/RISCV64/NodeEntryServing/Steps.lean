import LanternProofs.RISCV64.NodeEntryServing.Invoke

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


theorem retire_7179 (h : Active e l u s) :
    Retires e 2 op7179 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 4048#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op7179 _ 2#5 _ rfl hr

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

theorem retire_04860613 (h : Active e l u s) :
    Retires e 4 op04860613 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 72#12 12#5 12#5 .ADDI
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op04860613 12#5 _ hr

theorem retire_66e2 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 24#64) 8) (al : (s.reg 2#5 + 24#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 24#64) 8 = true) :
    Retires e 2 op66e2 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 13#5 24#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op66e2 _ 13#5 _ rfl he

theorem retire_0006b283 (h : Active e l u s)
    (win : RAMWindow (s.reg 13#5 + 0#64) 8) (al : (s.reg 13#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 13#5 + 0#64) 8 = true) :
    Retires e 4 op0006b283 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 13#5 5#5 0#12 win al rd
  exact ⟨v,rt,b,ag⟩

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

theorem retire_6642 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 16#64) 8 = true) :
    Retires e 2 op6642 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 12#5 16#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6642 _ 12#5 _ rfl he

theorem retire_0d860613 (h : Active e l u s) :
    Retires e 4 op0d860613 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 216#12 12#5 12#5 .ADDI
  dsimp only at hr
  exact retire_gpr u s h.view h.board 4 op0d860613 12#5 _ hr

theorem retire_7082 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 32#64) 8) (al : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 32#64) 8 = true) :
    Retires e 2 op7082 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 1#5 32#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op7082 _ 1#5 _ rfl he

theorem retire_6145 (h : Active e l u s) :
    Retires e 2 op6145 u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 48#12 2#5 2#5 .ADDI
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op6145 _ 2#5 _ rfl hr

theorem retire_8082 (h : Active e l u s) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    Retires e 2 op8082 u s := by
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported op8082).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (h.view.regs.next pc')
    (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 1#5 0#5 pc' (lookup_setNextPC u pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded u s h.view h.board 2 op8082 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s op8082 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩


theorem retire_00029b63 (h : Active e l u s) (hp : s.pc.toNat % 2 = 0) :
    Retires e 4 op00029b63 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := lantern_store_size.retireBne u s h.view h.board 5#5 0#5 22#13 (by decide) hp
  refine ⟨v,rt,b,?_⟩
  simpa [lantern_store_size.cpuStep,cpuStep,op00029b63] using ag

end Lantern.Proofs.RISCV64.NodeEntryServing
