import LanternProofs.ARM64.lantern_sha256_at.Guards
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_sha256_at.Prepare

open Arm64
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.lantern_sha256_at.Guards
open Lantern.Models.ARM64.lantern_sha256_at

abbrev move (dst src : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0

abbrev loadLength : Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
abbrev subtractOffset : Instr := .addSubShift .W64 .SUB (.gpr 4#5) (.gpr 1#5) (.gpr 0#5) .LSL 0
abbrev step := execInstWithSvc noSyscalls

theorem inputInstructions :
    decode words0[2]! = some (move 4#5 0#5) ∧ decode words0[3]! = some (move 0#5 2#5) ∧
    decode words0[4]! = some loadLength ∧ decode words0[5]! = some (move 1#5 4#5) ∧
    decode words0[8]! = some subtractOffset := by decide

theorem move_exec (rd rm : BitVec 5) (s : State) :
    execInstWithSvc noSyscalls (move rd rm) s = (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rm))).advancePC := by
  simp [execInstWithSvc, execLogicalShift, shiftVal, shift64, evalLogical, State.writeReg, State.readReg, State.readReg64]

theorem load_exec (s : State) (read : s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true) :
    execInstWithSvc noSyscalls loadLength s =
      (s.writeReg64 (.gpr 2#5) (s.mem.read64 (s.readReg64 (.gpr 1#5)))).advancePC := by
  simp [execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, read, State.writeReg]

theorem subtract_exec (s : State) :
    execInstWithSvc noSyscalls subtractOffset s =
      (s.writeReg64 (.gpr 4#5) (s.readReg64 (.gpr 1#5) - s.readReg64 (.gpr 0#5))).advancePC := by
  simp [execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
    State.writeReg, State.readReg]
  congr 2
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := (s.readReg64 (.gpr 1#5)).isLt
  have hy := (s.readReg64 (.gpr 0#5)).isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_setWidth]
  omega

/-- Execute the six instructions before and including the high length guard. -/
def checkLength (s : State) : State :=
  step jumpLength (step shiftLength (step (move 1#5 4#5)
    (step loadLength (step (move 0#5 2#5) (step (move 4#5 0#5) s)))))

/-- Execute the offset subtraction and the addition and carry check. -/
def checkExtent (s : State) : State :=
  step jumpSize (step addSize (step subtractOffset s))

abbrev rx (s : State) (r : BitVec 5) : BitVec 64 := s.readReg64 (.gpr r)

theorem checkLength_state (s : State) (read : s.mem.canRead (rx s 1#5) 8 = true) :
    let length := s.mem.read64 (rx s 1#5)
    let out := checkLength s
    out.pc = (if 2 ^ 61 ≤ length.toNat then s.pc + 56#64 else s.pc + 24#64) ∧
    rx out 0#5 = rx s 2#5 ∧ rx out 1#5 = rx s 0#5 ∧ rx out 2#5 = length ∧
    rx out 3#5 = rx s 3#5 ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.vregs = s.vregs ∧ out.fpsr = s.fpsr := by
  dsimp only [checkLength, step]
  rw [jumpLength_exec, shiftLength_exec, move_exec, move_exec, move_exec]
  have hr : ((s.writeReg64 (.gpr 4#5) (rx s 0#5)).advancePC.writeReg64
      (.gpr 0#5) (rx s 2#5)).advancePC.mem.canRead (rx s 1#5) 8 = true := read
  rw [load_exec _ (by
    simpa [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC] using hr)]
  simp (config := {decide := true}) only [rx, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, State.advancePC, State.setPC, ite_false, ite_true]
  have high := lengthGuard (s.mem.read64 (s.regs.regs 1#5))
  by_cases h : 2 ^ 61 ≤ (s.mem.read64 (s.regs.regs 1#5)).toNat
  · have nz := high.mpr h
    rw [ite_eq_left nz, ite_eq_left h]
    simp [BitVec.add_assoc]
  · have nz : ¬((s.mem.read64 (s.regs.regs 1#5)) >>> (61 : Nat) ≠ 0) := mt high.mp h
    rw [ite_eq_right nz, ite_eq_right h]
    simp [BitVec.add_assoc]

theorem checkExtent_state (s : State) :
    let count := rx s 2#5
    let offset := rx s 1#5 - rx s 0#5
    let out := checkExtent s
    out.pc = (if 2 ^ 64 ≤ offset.toNat + count.toNat then s.pc + 32#64 else s.pc + 12#64) ∧
    rx out 0#5 = rx s 0#5 ∧ rx out 1#5 = rx s 1#5 ∧ rx out 2#5 = count ∧
    rx out 3#5 = rx s 3#5 ∧ rx out 4#5 = offset ∧ rx out 5#5 = offset + count ∧
    out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.vregs = s.vregs ∧ out.fpsr = s.fpsr := by
  dsimp only [checkExtent, step]
  rw [jumpSize_exec, addSize_exec, subtract_exec]
  simp (config := {decide := true}) [State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, State.setPState, State.advancePC, State.setPC,
    sumCarry, addWithCarry64_false_res]
  split <;> simp [*] <;> bv_omega

end Lantern.Proofs.ARM64.lantern_sha256_at.Prepare
