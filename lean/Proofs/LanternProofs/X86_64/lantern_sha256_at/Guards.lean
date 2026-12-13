import LanternProofs.X86_64.lantern_sha256_at.Linked
import LanternProofs.X86_64.Helpers

namespace Lantern.Proofs.X86_64.lantern_sha256_at.Guards

open X86
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.lantern_sha256_at.Linked

abbrev shiftLength : Instr := ⟨.shift .shr .q (.reg .r8 false) (.imm8 61#8), 4⟩
abbrev jumpLength : Instr := ⟨.jcc .ne 35#64, 2⟩
abbrev addSize : Instr := ⟨.bin .add .q (.reg .r8 false) (.reg .rdx false), 3⟩
abbrev jumpSize : Instr := ⟨.jcc .b 21#64, 2⟩

theorem lengthInstructions (d : Val) :
    instrAt d 19 = some shiftLength ∧ instrAt d 23 = some jumpLength := ⟨rfl, rfl⟩

theorem sizeInstructions (d : Val) :
    instrAt d 34 = some addSize ∧ instrAt d 37 = some jumpSize := ⟨rfl, rfl⟩

private theorem logicalShiftCount (value : Val) :
    (value >>> 61 = 0) ↔ value.toNat < 2 ^ 61 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (by decide)

theorem shiftLength_exec (s : Cpu) (live : s.ms = none) :
    let x := X86.step shiftLength s
    x.rip = s.rip + 4#64 ∧ x.ms = none ∧ x.mem = s.mem ∧
    x.flags.zf = decide ((s.regs.get .r8).toNat < 2 ^ 61) ∧
    x.flags.df = s.flags.df ∧
    (∀ g, g ≠ .r8 → x.regs.get g = s.regs.get g) ∧
    x.xmm = s.xmm ∧ x.mxcsr = s.mxcsr ∧ x.mmx = s.mmx := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have hlock : (Op.shift .shr .q (.reg .r8 false) (.imm8 61#8)).lockIllegal = false :=
    by decide
  have hcount : Flags.shiftCount .q 61#8 = 61 := rfl
  have hnz : ¬(61 : Nat) = 0 := by decide
  simp only [X86.step, hstop, hlock, hcount, hnz, Bool.false_eq_true, ↓reduceIte,
    Cpu.readOperand, Cpu.writeOperand, getReg_q, trunc_q]
  simp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, live, true_and, and_true]
  refine ⟨?_, rfl, ?_⟩
  · delta Flags.shiftFlags Flags.fromResult Value.isZero
    change (Value.trunc .q (s.regs.get .r8 >>> (61 : Nat)) == 0) = _
    rw [trunc_q]
    by_cases h : (s.regs.get .r8).toNat < 2 ^ 61
    · have hshift := (logicalShiftCount _).2 h
      rw [hshift, beq_self_eq_true]
      exact (decide_eq_true h).symm
    · have hshift := fun hz => h ((logicalShiftCount _).1 hz)
      rw [beq_eq_false_iff_ne.mpr hshift]
      exact (decide_eq_false h).symm
  · intro g hg
    simp [Regs.get_set_ne _ _ _ _ hg.symm]

theorem addSize_exec (s : Cpu) (live : s.ms = none) :
    let x := X86.step addSize s
    x.rip = s.rip + 3#64 ∧ x.ms = none ∧ x.mem = s.mem ∧
    x.regs.get .r8 = s.regs.get .r8 + s.regs.get .rdx ∧
    x.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .r8).toNat + (s.regs.get .rdx).toNat) ∧
    x.flags.df = s.flags.df ∧
    (∀ g, g ≠ .r8 → x.regs.get g = s.regs.get g) ∧
    x.xmm = s.xmm ∧ x.mxcsr = s.mxcsr ∧ x.mmx = s.mmx := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have hstep : X86.step addSize s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdx) s.flags)).setReg .q .r8
        (s.regs.get .r8 + s.regs.get .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, getReg_q]
  rw [hstep]
  refine ⟨rfl, live, rfl, ?_, ?_, rfl, ?_, rfl, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · simp [Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.add, Flags.addCF, uval_q, Size.bits]
  · intro g hg
    rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]
    rfl

theorem jump_exec (s : Cpu) (cc : Cc) (n : Nat) (relative : Val)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 n + relative) = true) :
    X86.step ⟨.jcc cc relative, n⟩ s =
      s.setRip (if cc.eval s.flags then s.rip + BitVec.ofNat 64 n + relative
        else s.rip + BitVec.ofNat 64 n) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  by_cases h : cc.eval s.flags <;>
    simp [X86.step, hstop, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, target, h]

end Lantern.Proofs.X86_64.lantern_sha256_at.Guards
