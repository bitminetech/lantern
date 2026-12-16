import LanternProofs.RISCV64.DbFindRoot.Resume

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


theorem retire_62a2 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 8#64) 8) (al : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 8#64) 8 = true) :
    Retires e 2 op62a2 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 5#5 8#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op62a2 _ 5#5 _ rfl he

theorem retire_6282 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 0#64) 8) (al : (s.reg 2#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 0#64) 8 = true) :
    Retires e 2 op6282 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 5#5 0#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op6282 _ 5#5 _ rfl he

theorem retire_60c2 (h : Active e l u s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (al : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 2#5 + 16#64) 8 = true) :
    Retires e 2 op60c2 u s := by
  let next := setNextPC u (cpuAdvance s 2).pc
  have bn := h.board.of_system (SystemRegistersAgree.setNextPC u (cpuAdvance s 2).pc)
  have rn := h.view.ram.of_mem_eq (after := next) rfl
  have he := execute_LOAD8_RAM (canRead := e.canRead) next s 2#5 1#5 16#12 bn (h.view.regs.next _) rn win al rd
  exact retire_gpr_expanded u s h.view h.board 2 op60c2 _ 1#5 _ rfl he
theorem retire_0002b503 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 0#64) 8) (al : (s.reg 5#5 + 0#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 5#5 + 0#64) 8 = true) :
    Retires e 4 op0002b503 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 5#5 10#5 0#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_0082b283 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5 + 8#64) 8) (al : (s.reg 5#5 + 8#64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 5#5 + 8#64) 8 = true) :
    Retires e 4 op0082b283 u s := by
  obtain ⟨v,rt,b,ag,_⟩ := NodeForkLimit.retire_load_8 u s h.view h.board 4 5#5 5#5 8#12 win al rd
  exact ⟨v,rt,b,ag⟩

theorem retire_00a2b023 (h : Active e l u s)
    (win : RAMWindow (s.reg 5#5) 8) (al : (s.reg 5#5).toNat % 8 = 0) :
    Retires e 4 op00a2b023 u s := by
  have ha0 : s.reg 5#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 5#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 u s h.view h.board 10#5 5#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hagree'' : StateAgrees e.canRead m' (cpuStep s op00a2b023) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m',hret,hboard',hagree''⟩

theorem retire_52fd (h : Active e l u s) :
    Retires e 2 op52fd u s := by
  have hr := exec_ITYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 4095#12 0#5 5#5 .ADDI
  dsimp only at hr
  have hv := retire_gpr_expanded u s h.view h.board 2 op52fd _ 5#5 _ rfl hr
  obtain ⟨v,rt,b,ag⟩ := hv
  refine ⟨v,rt,b,?_⟩
  change StateAgrees e.canRead v (cpuPut (cpuAdvance s 2) 5#5 ((63#6 : BitVec 6).signExtend 64))
  rw [show (63#6 : BitVec 6).signExtend 64 = (4095#12 : BitVec 12).signExtend 64 by decide]
  rw [show s.reg 0#5 = 0#64 by rfl,BitVec.zero_add] at ag
  exact ag


theorem retire_9516 (h : Active e l u s) :
    Retires e 2 op9516 u s := by
  have hr := exec_RTYPE (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 5#5 10#5 10#5 .ADD
  dsimp only at hr
  exact retire_gpr_expanded u s h.view h.board 2 op9516 _ 10#5 _ rfl hr

theorem retire_00550663 (h : Active e l u s) (hp : s.pc.toNat % 2 = 0) :
    Retires e 4 op00550663 u s := by
  obtain ⟨v,rt,b,ag⟩ := DbFind.retireBeq u s h.view h.board 10#5 5#5 12#13 (by decide) hp
  refine ⟨v,rt,b,?_⟩
  simpa [DbFind.cpuStep,lantern_store_size.cpuStep,cpuStep,op00550663] using ag.1

end Lantern.Proofs.RISCV64.DbFindRoot
