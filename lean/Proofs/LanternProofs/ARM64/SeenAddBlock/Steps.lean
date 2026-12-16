import LanternProofs.ARM64.SeenAddBlock.Invoke

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

theorem ldrQ (prog : Program) (s : State) (dst base : BitVec 5) (off : BitVec 64)
    (hc : s.mem.canRead (s.readReg64 (.gpr base) + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr base) off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr base) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, hc, State.writeReg]

theorem strQ (prog : Program) (s : State) (src base : BitVec 5) (off : BitVec 64)
    (hc : s.mem.canWrite (s.readReg64 (.gpr base) + off) 8 = true) :
    prog.evalInst (.str .X64 (.gpr src) (.Offset (.gpr base) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr base)+off) (s.readReg64 (.gpr src)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,hc]

theorem ldpQ (prog : Program) (s : State) (x y : BitVec 5) (base : Reg) (off b : BitVec 64)
    (hal : checkAddrSPAligned s (.Offset base off) = true)
    (eq : s.readReg64 base + off = b)
    (lo : s.mem.canRead b 8 = true) (hi : s.mem.canRead (b+8#64) 8 = true) :
    prog.evalInst (.ldp .W64 false (.gpr x) (.gpr y) (.Offset base off)) s =
      ((s.writeReg64 (.gpr x) (s.mem.read64 b)).writeReg64 (.gpr y) (s.mem.read64 (b+8#64))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execLdp,hal,evalAddrMode,MemWidth.bytes,eq,lo,hi,Memory.readSized,State.writeReg]

theorem stpQ (prog : Program) (s : State) (x y : BitVec 5) (base : Reg) (off b : BitVec 64)
    (hal : checkAddrSPAligned s (.Offset base off) = true)
    (eq : s.readReg64 base + off = b)
    (lo : s.mem.canWrite b 8 = true) (hi : s.mem.canWrite (b+8#64) 8 = true) :
    prog.evalInst (.stp .W64 (.gpr x) (.gpr y) (.Offset base off)) s =
      (s.setMem ((s.mem.write64 b (s.readReg64 (.gpr x))).write64 (b+8#64) (s.readReg64 (.gpr y)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execStp,hal,evalAddrMode,MemWidth.bytes,eq,lo,hi,Memory.writeSized]

end Lantern.Proofs.ARM64.SeenAddBlock
