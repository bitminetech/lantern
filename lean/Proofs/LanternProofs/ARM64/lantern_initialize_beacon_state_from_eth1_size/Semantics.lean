import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Execution

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option linter.unusedSimpArgs false

abbrev g (i : BitVec 5) : Reg := .gpr i
abbrev value (s : State) (i : BitVec 5) : BitVec 64 := s.readReg64 (g i)

theorem evalMove (p : Program) (s : State) (d a : BitVec 5) :
    p.evalInst (.logicalShift .W64 .ORR (g d) .xzr (g a) .LSL 0) s =
      (s.writeReg64 (g d) (value s a)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg]

theorem evalMovZ (p : Program) (s : State) (d : BitVec 5) (imm : BitVec 16) :
    p.evalInst (.moveWide .W64 .MOVZ (g d) imm 0) s =
      (s.writeReg64 (g d) (imm.setWidth 64)).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg, BitVec.shiftLeft_zero]

theorem evalMovK (p : Program) (s : State) (d : BitVec 5) (imm : BitVec 16) :
    p.evalInst (.moveWide .W64 .MOVK (g d) imm 16) s =
      (s.writeReg64 (g d)
        ((value s d &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg, State.readReg]

theorem evalLoad (p : Program) (s : State) (rt rn : BitVec 5) (off : BitVec 64)
    (hcan : s.mem.canRead (value s rn + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (g rt) (.Offset (g rn) off)) s =
      (s.writeReg64 (g rt) (s.mem.read64 (value s rn + off))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, evalAddrMode,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, hcan,
    Bool.not_true, Bool.false_eq_true, ite_false, State.writeReg]

theorem evalStore (p : Program) (s : State) (rt rn : BitVec 5) (off : BitVec 64)
    (hcan : s.mem.canWrite (value s rn + off) 8 = true) :
    p.evalInst (.str .X64 (g rt) (.Offset (g rn) off)) s =
      (s.setMem (s.mem.write64 (value s rn + off) (value s rt))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, evalAddrMode,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, hcan,
    Bool.not_true, Bool.false_eq_true, ite_false]

theorem evalAdds (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADDS (g d) (g a) (g b) .LSL 0) s =
      ((s.writeReg64 (g d) (value s a + value s b)).setPState
        (AddWithCarry64 (value s a) (value s b) false).2).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
    ite_true, addWithCarry64_false_res, State.readReg, State.writeReg]

theorem evalJump (p : Program) (s : State) (off : BitVec 64) :
    p.evalInst (.b off) s = s.setPC (s.pc + off) := rfl

theorem evalCarry (p : Program) (s : State) (off : BitVec 64) :
    p.evalInst (.bCond .CS off) s =
      if s.pstate.c then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds]
  rfl

theorem evalNonzero (p : Program) (s : State) (t : BitVec 5) (off : BitVec 64) :
    p.evalInst (.cbz .W64 true (g t) off) s =
      if value s t != 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg]

abbrev unsignedHigh (n m : BitVec 64) : BitVec 64 :=
  (((n.zeroExtend 128) * (m.zeroExtend 128)) >>> 64).truncate 64

theorem evalMulHigh (p : Program) (s : State) (d n m : BitVec 5) :
    p.evalInst (.dataProc3 .W64 .UMULH (g d) (g n) (g m) .xzr) s =
      (s.writeReg64 (g d) (unsignedHigh (value s n) (value s m))).advancePC := rfl

theorem evalMulLow (p : Program) (s : State) (d n m : BitVec 5) :
    p.evalInst (.dataProc3 .W64 .MADD (g d) (g n) (g m) .xzr) s =
      (s.writeReg64 (g d) (value s n * value s m)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execDataProc3, State.writeReg, State.readReg64]

theorem evalReturn (p : Program) (s : State) :
    p.evalInst (.ret (g 30)) s = s.setPC (value s 30) := rfl

theorem evalFramePointer (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .ADD (g 29) .sp 0 false) s =
      (s.writeReg64 (g 29) s.sp).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, addWithCarry64_false_res]

theorem evalSavePair (p : Program) (s : State) (rt rn : BitVec 5) (off : BitVec 64)
    (hal : checkAddrSPAligned s (.Offset .sp off) = true)
    (h1 : s.mem.canWrite (s.sp + off) 8 = true)
    (h2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    p.evalInst (.stp .W64 (g rt) (g rn) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (value s rt)).write64
        (s.sp + off + 8#64) (value s rn))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execStp, hal, evalAddrMode, State.readReg64,
    Bool.not_true, Bool.false_eq_true, ite_false, MemWidth.bytes, h1, h2, Memory.writeSized]
  rfl

theorem evalEnter (p : Program) (s : State)
    (hal : checkAddrSPAligned s (.PreIndex .sp (-112)) = true)
    (h1 : s.mem.canWrite (s.sp - 112) 8 = true)
    (h2 : s.mem.canWrite (s.sp - 104) 8 = true) :
    p.evalInst (.stp .W64 (g 29) (g 30) (.PreIndex .sp (-112))) s =
      ((s.setMem ((s.mem.write64 (s.sp - 112) (value s 29)).write64
        (s.sp - 104) (value s 30))).writeReg64 .sp (s.sp - 112)).advancePC := by
  have hea : evalAddrMode s (.PreIndex .sp (-112)) = (s.sp - 112, some (.sp, s.sp - 112)) := by
    simp only [evalAddrMode, State.readReg64]
    rw [show s.sp + -112 = s.sp - 112 from by bv_omega]
  have h8 : s.sp - 112 + 8#64 = s.sp - 104 := by bv_omega
  simp only [Program.evalInst, execInstWithSvc, execStp, hal, hea,
    Bool.not_true, Bool.false_eq_true, ite_false, MemWidth.bytes, h8, h1, h2, Memory.writeSized]
  rfl

theorem evalRestorePair (p : Program) (s : State) (rt rn : BitVec 5) (off : BitVec 64)
    (hal : checkAddrSPAligned s (.Offset .sp off) = true)
    (h1 : s.mem.canRead (s.sp + off) 8 = true)
    (h2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (g rt) (g rn) (.Offset .sp off)) s =
      ((s.writeReg64 (g rt) (s.mem.read64 (s.sp + off))).writeReg64 (g rn)
        (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdp, hal, evalAddrMode, State.readReg64,
    Bool.not_true, Bool.false_eq_true, ite_false, MemWidth.bytes, h1, h2, Memory.readSized, State.writeReg]
  rfl

theorem evalLeave (p : Program) (s : State)
    (hal : checkAddrSPAligned s (.PostIndex .sp 112) = true)
    (h1 : s.mem.canRead s.sp 8 = true)
    (h2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (g 29) (g 30) (.PostIndex .sp 112)) s =
      (((s.writeReg64 .sp (s.sp + 112)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64
        (g 30) (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp only [Program.evalInst, execInstWithSvc, execLdp, hal, evalAddrMode, State.readReg64,
    Bool.not_true, Bool.false_eq_true, ite_false, MemWidth.bytes, h1, h2, Memory.readSized, State.writeReg]
  rfl

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
