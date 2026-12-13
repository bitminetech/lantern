import LanternProofs.ARM64.lantern_sha256_at.Linked

/-! Arithmetic and control transitions for both checked SHA-at guards. -/
namespace Lantern.Proofs.ARM64.lantern_sha256_at.Guards

open Arm64
open Lantern.Models.ARM64.lantern_sha256_at

abbrev shiftLength : Instr := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 2#5) 61 63
abbrev jumpLength : Instr := .cbz .W64 true (.gpr 4#5) 36#64
abbrev addSize : Instr := .addSubShift .W64 .ADDS (.gpr 5#5) (.gpr 4#5) (.gpr 2#5) .LSL 0
abbrev jumpSize : Instr := .bCond .CS 24#64

theorem guardInstructions :
    decode words0[6]! = some shiftLength ∧ decode words0[7]! = some jumpLength ∧
    decode words0[9]! = some addSize ∧ decode words0[10]! = some jumpSize := by decide

theorem shiftLength_exec (s : State) :
    execInstWithSvc noSyscalls shiftLength s =
      (s.writeReg64 (.gpr 4#5) (s.readReg64 (.gpr 2#5) >>> (61 : Nat))).advancePC := rfl

theorem lengthGuard (length : BitVec 64) :
    (length >>> (61 : Nat) ≠ 0) ↔ 2 ^ 61 ≤ length.toNat := by
  have h : (length >>> (61 : Nat) = 0) ↔ length.toNat < 2 ^ 61 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_zero_iff_lt (by decide)
  rw [ne_eq, h, Nat.not_lt]

theorem jumpLength_exec (s : State) :
    execInstWithSvc noSyscalls jumpLength s =
      if s.readReg64 (.gpr 4#5) ≠ 0 then s.setPC (s.pc + 36#64) else s.advancePC := by
  by_cases h : s.readReg64 (.gpr 4#5) = 0 <;> simp [execInstWithSvc, h, State.readReg]

theorem addSize_exec (s : State) :
    execInstWithSvc noSyscalls addSize s =
      let (size, ps) := AddWithCarry64 (s.readReg64 (.gpr 4#5)) (s.readReg64 (.gpr 2#5)) false
      ((s.writeReg64 (.gpr 5#5) size).setPState ps).advancePC := by
  simp [execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg]

theorem sumCarry (offset count : BitVec 64) :
    (AddWithCarry64 offset count false).2.c = decide (2 ^ 64 ≤ offset.toNat + count.toNat) := by
  unfold AddWithCarry64
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
  rw [BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), Nat.mod_eq_of_lt (by have := offset.isLt; have := count.isLt; omega)]
  rw [Nat.add_comm]

theorem jumpSize_exec (s : State) :
    execInstWithSvc noSyscalls jumpSize s =
      if s.pstate.c then s.setPC (s.pc + 24#64) else s.advancePC := rfl

end Lantern.Proofs.ARM64.lantern_sha256_at.Guards
