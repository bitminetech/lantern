import LanternProofs.ARM64.lantern_node_size.Execution

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_node_size
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev put (s : State) (x : Nat) (v : BitVec 64) : State := s.writeReg64 (r x) v
abbrev value (s : State) (x : Nat) : BitVec 64 := s.readReg64 (r x)

theorem moveStep (p : Program) (s : State) (x : Nat) (v : BitVec 16) :
    p.evalInst (movZ x v) s = (put s x (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem lsrStep (p : Program) (s : State) (x y : Nat) (n : Nat) (hn : n < 64) :
    p.evalInst (lsr x y n) s = (put s x (value s y >>> n)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    Nat.mod_eq_of_lt hn, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]

theorem lslStep (p : Program) (s : State) (x y n : Nat) (hn : 0 < n) (hm : n < 64) :
    p.evalInst (lsl x y n) s = (put s x (value s y <<< n)).advancePC := by
  have ha : 64 - n < 64 := by omega
  have hb : 63 - n < 64 := by omega
  have hc : 63 - n + 1 = 64 - n := by omega
  have hd : ¬64 - n = 64 := by omega
  have he : 63 - n < 64 - n := by omega
  have hf : 64 - (64 - n) = n := by omega
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hc, hd, he, hf,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]

abbrev add (x y z n : Nat) : Instr := .addSubShift .W64 .ADD (r x) (r y) (r z) .LSL n
abbrev adds (x y z n : Nat) : Instr := .addSubShift .W64 .ADDS (r x) (r y) (r z) .LSL n

theorem addStep (p : Program) (s : State) (x y z n : Nat) (hn : n < 64) :
    p.evalInst (add x y z n) s = (put s x (value s y + (value s z <<< n))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    evalAddSub, Nat.mod_eq_of_lt hn, addWithCarry64_false_res]

theorem addsStep (p : Program) (s : State) (x y z n : Nat) (hn : n < 64) :
    p.evalInst (adds x y z n) s =
      ((put s x (value s y + (value s z <<< n))).setPState
        (AddWithCarry64 (value s y) (value s z <<< n) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    evalAddSub, Nat.mod_eq_of_lt hn, addWithCarry64_false_res]

theorem highStep (p : Program) (s : State) (dest x y : Nat) :
    p.evalInst (multiplyHigh dest x y) s = (put s dest
      ((((value s x).zeroExtend 128 * (value s y).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem lowStep (p : Program) (s : State) (dest x y : Nat) :
    p.evalInst (multiply dest x y) s = (put s dest (value s x * value s y)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64, State.writeReg, value]

theorem storeStep (p : Program) (s : State) (hc : s.mem.canWrite (value s 1) 8 = true) :
    p.evalInst storeSize s = (s.setMem (s.mem.write64 (value s 1) (value s 12))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, put, value, hc]

theorem retStep (p : Program) (s : State) :
    p.evalInst retInst s = s.setPC (value s 30) := rfl

theorem loadStep (p : Program) (s : State) (dest : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (value s 0 + off) 8 = true) :
    p.evalInst (load dest off) s = (put s dest (s.mem.read64 (value s 0 + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, argReg, put, value, hc]

theorem zeroStep (p : Program) (s : State) (x : Nat) (disp : BitVec 64)
    (test take : Bool) (hc : ((value s x == 0#64) != test) = take) :
    p.evalInst (zeroBranch test x disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases test <;> cases take <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem carryStep (p : Program) (s : State) (disp : BitVec 64)
    (take : Bool) (hc : s.pstate.c = take) :
    p.evalInst (.bCond .CS disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    ConditionHolds, hc]

theorem notEqualStep (p : Program) (s : State) (disp : BitVec 64)
    (take : Bool) (hc : (!s.pstate.z) = take) :
    p.evalInst (.bCond .NE disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    ConditionHolds, hc]

theorem addImmStep (p : Program) (s : State) (dest src : Nat) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r dest) (r src) imm false) s =
      (put s dest (value s src + imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_false_res]

theorem addsImmStep (p : Program) (s : State) (dest src : Nat) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADDS (r dest) (r src) imm false) s =
      ((put s dest (value s src + imm.zeroExtend 64)).setPState
        (AddWithCarry64 (value s src) (imm.zeroExtend 64) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_false_res]

theorem maskStep (p : Program) (s : State) (dest src : Nat) :
    p.evalInst (mask dest src) s = (put s dest (value s src &&& -8#64)).advancePC := rfl

end Lantern.Proofs.ARM64.lantern_node_size
