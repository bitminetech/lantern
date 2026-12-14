import LanternProofs.RISCV64.lantern_api_builder_status.Execution

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireGpr {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

theorem retireLoad {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    ∃ m', (retireScalar 4 (load dst base imm)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (load dst base imm)) ∧
      SystemRegistersAgree m m' := by
  let a := s.reg base + imm.signExtend 64
  let v := read64Mem s.mem a
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s 4) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · change RegistersAgree _ (cpuPut (cpuAdvance s 4) dst v)
    rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · change RAMAgrees canRead (cpuPut (cpuAdvance s 4) dst v).mem _
    rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retirePublish {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (win : RAMWindow (s.reg 12) 8) (aligned : (s.reg 12).toNat % 8 = 0) :
    ∃ m', (retireScalar 4 publish).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s publish) ∧
      SystemRegistersAgree m m' := by
  have hw : RAMWindow (s.reg 12 + (0#12).signExtend 64) 8 := by simpa using win
  have hal : (s.reg 12 + (0#12).signExtend 64).toNat % 8 = 0 := by simpa using aligned
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 6 12 0 boardNext regsNext ramNext hw hal
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem evenMask (x : Addr) (hal : x.toNat % 2 = 0) : x &&& ~~~(1#64) = x := by
  have hz : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hal]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hi0 : i = 0
  · subst i; simp [hz]
  · have he : (18446744073709551614#64)[i] = true := by revert hi hi0; revert i; decide
    simp [he]


def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (i : instruction) : Prop :=
  ∃ m', (retireScalar 4 i).run m = .ok true m' ∧
    ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireALU (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (i : Nat) (low : 3 ≤ i) (high : i ≤ 8 ∨ i = 10) :
    Retired canRead m s instrs[i]! := by
  have step : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 10 := by omega
  rcases step with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact retireGpr h b 4 markExited 5 _ (exec_ITYPE _ s (h.regs.next _) 0xfff 5 5 .SLTIU)
  · exact retireGpr h b 4 markEarlier 6 _ (exec_RTYPE _ s (h.regs.next _) 7 6 6 .SLTU)
  · exact retireGpr h b 4 activeMask 7 _ (exec_ITYPE _ s (h.regs.next _) 0xfff 5 7 .ADDI)
  · exact retireGpr h b 4 keepActive 6 _ (exec_RTYPE _ s (h.regs.next _) 7 6 6 .AND)
  · exact retireGpr h b 4 shiftExited 5 _ (exec_SHIFTIOP _ s (h.regs.next _) 1 5 5 .SLLI)
  · exact retireGpr h b 4 classify 6 _ (exec_RTYPE _ s (h.regs.next _) 5 6 6 .OR)
  · exact retireGpr h b 4 success 10 _ (exec_ITYPE _ s (h.regs.next _) 0 0 10 .ADDI)

theorem retireReturn (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s returnInst := by
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  let after := setNextPC next (s.reg 1)
  have he : (executeSupported returnInst).run next = .ok (.Retire_Success ()) after := by
    simpa [writeGpr, returnInst, after] using run_JALR_zero next s (h.regs.next fall)
      (b.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hal
  obtain ⟨afterMachine, hret, hboard, agrees⟩ :=
    retire_branch m s h b 4 returnInst true (s.reg 1) (by simpa only [ite_true] using he)
  have nonGpr := (SystemRegistersAgree.setNextPC m fall).trans
    (SystemRegistersAgree.setNextPC next (s.reg 1))
  have hsys := retire_system (target := s.reg 1) h he (lookup_setNextPC next _) hret nonGpr
  refine ⟨afterMachine, hret, hboard, ?_, hsys⟩
  change StateAgrees canRead afterMachine {s with pc := s.reg 1 &&& ~~~(1#64)}
  rw [evenMask _ hal]
  exact agrees

end Lantern.Proofs.RISCV64.lantern_api_builder_status
