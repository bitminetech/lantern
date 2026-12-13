import LanternProofs.RISCV64.lantern_all_zero.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_all_zero

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

abbrev Agrees := StateAgrees

variable {canRead : Addr → Nat → Bool}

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

private theorem retireGpr {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧ Agrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireAddi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 12) : Retired canRead m s 4 (addi rd rs imm) := by
  exact retireGpr h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) imm rs rd .ADDI)


private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BEQ))) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, cpuAdvance, cond, hc]

theorem evenMask (x : Addr) (hal : x.toNat % 2 = 0) : x &&& ~~~(1#64) = x := by
  have hz : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hal]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hi0 : i = 0
  · subst i; simp [hz]
  · have he : (18446744073709551614#64)[i] = true := by revert hi hi0; revert i; decide
    simp [he]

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

theorem retireLength (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (align : (s.reg 11).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg 11) 8 = true) :
    Retired canRead m s 4 iLength := by
  have haddr : s.reg 11 + (0#12).signExtend 64 = s.reg 11 := by simp
  exact retire_load_8 m s h b 4 11 11 0 (haddr.symm ▸ win) (haddr.symm ▸ align)
    (haddr.symm ▸ allowed)

theorem retireByte (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10) 1) (allowed : canReadSpan canRead (s.reg 10) 1 = true) :
    Retired canRead m s 4 iByte := by
  let p := (cpuAdvance s 4).pc
  let next := setNextPC m p
  have haddr : s.reg 10 + (0#12).signExtend 64 = s.reg 10 := by simp
  have he := execute_LOAD1_RAM next s 10 5 0 true
    (b.of_system (SystemRegistersAgree.setNextPC m p)) (h.regs.next p)
    (h.ram.of_mem_eq (after := next) rfl) (haddr.symm ▸ win) (haddr.symm ▸ allowed)
  exact retireGpr h b 4 iByte 5 _ he

theorem retireOr (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 iOr :=
  retireGpr h b 4 iOr 6 _ (exec_RTYPE _ _ (h.regs.next _) 5 6 6 .OR)

theorem retireFlag (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 iFlag :=
  retireGpr h b 4 iFlag 6 _ (exec_ITYPE _ _ (h.regs.next _) 1 6 6 .SLTIU)

theorem retireStore (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12) 8) (align : (s.reg 12).toNat % 8 = 0) :
    Retired canRead m s 4 iStore := by
  have haddr : s.reg 12 + (0#12).signExtend 64 = s.reg 12 := by simp
  exact retire_store_8 m s h b 4 6 12 0 (haddr.symm ▸ win) (haddr.symm ▸ align)

theorem retireBack (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (even : s.pc.toNat % 2 = 0) : Retired canRead m s 4 iBack := by
  let p := (cpuAdvance s 4).pc
  have he := run_JAL (setNextPC m p) s (h.regs.next p)
    (b.of_system (SystemRegistersAgree.setNextPC m p)) 0#5 2097132#21 p (lookup_setNextPC _ _)
    (by decide) even
  apply retireBranchAux h b iBack true (s.pc + (2097132#21).signExtend 64)
  · simpa only [writeGpr, p, show (0#5 : Reg) = 0 from rfl, ite_true, iBack, iRet] using he
  · rfl

theorem retireReturn (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (even : (s.reg 1#5).toNat % 2 = 0) : Retired canRead m s 4 iRet := by
  let p := (cpuAdvance s 4).pc
  have he := run_JALR_zero (setNextPC m p) s (h.regs.next p)
    (b.of_system (SystemRegistersAgree.setNextPC m p)) 1#5 0#5 p (lookup_setNextPC _ _) even
  apply retireBranchAux h b iRet true (s.reg 1#5)
  · simpa only [writeGpr, p, show (0#5 : Reg) = 0 from rfl, ite_true, iBack, iRet] using he
  · change { s with pc := (s.reg 1#5 + 0#64) &&& ~~~1#64 } = { s with pc := s.reg 1#5 }
    rw [BitVec.add_zero, evenMask _ even]

end Lantern.Proofs.RISCV64.lantern_all_zero
