import LanternProofs.RISCV64.lantern_finalized_slot.Fetch
import LanternProofs.RISCV64.lantern_db_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_finalized_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

abbrev Agrees := StateAgrees

variable {canRead : Addr → Nat → Bool}

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

private theorem retire_load_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    let i := instruction.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧
      SystemRegistersAgree m m' := by
  intro i a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [i, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let i := instruction.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } ∧ SystemRegistersAgree m m' := by
  intro i a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [i, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem retireLoad (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10) 8) (hal : (s.reg 10).toNat % 8 = 0)
    (hr : canReadSpan canRead (s.reg 10) 8 = true) : Retired canRead m s 4 load := by
  have hp : s.reg 10 + (0#12).signExtend 64 = s.reg 10 := by change s.reg 10 + 0#64 = _; simp
  exact retire_load_8 m s h b 4 10 12 0 (hp.symm ▸ win) (hp.symm ▸ hal) (hp.symm ▸ hr)

theorem retireStore (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (hal : (s.reg 11).toNat % 8 = 0) :
    Retired canRead m s 4 store := by
  have hp : s.reg 11 + (0#12).signExtend 64 = s.reg 11 := by change s.reg 11 + 0#64 = _; simp
  exact retire_store_8 m s h b 4 13 11 0 (hp.symm ▸ win) (hp.symm ▸ hal)

theorem retireReturn (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s 4 retInst := by
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  let target := s.reg 1#5
  let after := setNextPC next target
  have hnext := SystemRegistersAgree.setNextPC m fall
  have bd := b.of_system hnext
  have hexec := run_JALR_zero next s (h.regs.next _) bd 1#5 0#5 fall (lookup_setNextPC m _) hal
  have hexec' : (executeSupported retInst).run next = .ok (.Retire_Success ()) after := by
    simpa [after, writeGpr] using hexec
  have hsys := (hnext.trans (SystemRegistersAgree.setNextPC next target)).trans
    (SystemRegistersAgree.setPC after target)
  refine ⟨setPC after target, ?_, b.of_system hsys, ?_, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, fall] at hexec'
    simp only [hexec', run_bind, run_pure]
    rw [run_tick_pc after target (lookup_setNextPC next target)]
  · rw [show cpuStep s retInst = { s with pc := target } by
        have haddr : (s.reg 1#5 + (0#12).signExtend 64) &&& ~~~(1#64) = target := by
          change (s.reg 1#5 + 0#64) &&& ~~~(1#64) = s.reg 1#5
          rw [BitVec.add_zero]
          exact lantern_db_size.evenMask _ hal
        simp only [cpuStep, retInst, haddr]
        rfl]
    exact ⟨((h.regs.next fall).next target).setPC target, h.ram.of_mem_eq rfl⟩

end Lantern.Proofs.RISCV64.lantern_finalized_slot
