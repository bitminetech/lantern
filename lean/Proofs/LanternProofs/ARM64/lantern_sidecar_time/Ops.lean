import LanternProofs.ARM64.lantern_sidecar_time.Program
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.ARM64.lantern_sidecar_time

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Lantern.Proofs.SidecarTime
open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subZ subC)

theorem maxStep (p : Program) (s : State) :
    p.evalInst (.moveWide .W64 .MOVN (r 8) 0 0) s = (put s 8 (addr top)).advancePC := rfl

theorem compareZero (p : Program) (s : State) (a : Nat) :
    p.evalInst (regOp .SUBS .xzr (r a) .xzr) s =
      (s.setPState (AddWithCarry64 (get s a) (~~~(0 : BitVec 64)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, show s.readReg64 .xzr = 0#64 by rfl]

theorem addsStep (p : Program) (s : State) (a b : Nat) :
    p.evalInst (regOp .ADDS (r a) (r a) (r b)) s =
      ((put s a (get s a + get s b)).setPState
        (AddWithCarry64 (get s a) (get s b) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addWithCarry64_false_res]

theorem selectStep (p : Program) (s : State) (d a b : Nat) (c : CondCode) :
    p.evalInst (isel d a b c) s =
      (put s d (if ConditionHolds c s.pstate then get s a else get s b)).advancePC := by
  cases h : ConditionHolds c s.pstate <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, h, State.writeReg, State.readReg] <;> rfl

theorem csetStep (p : Program) (s : State) (d : Nat) (c : CondCode) :
    p.evalInst (.condSelect .W64 .CSINC (r d) .xzr .xzr c) s =
      (put s d (if ConditionHolds c s.pstate then 0 else 1)).advancePC := by
  cases h : ConditionHolds c s.pstate <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, h, State.writeReg, State.readReg] <;> rfl

theorem highStep (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .UMULH (r d) (r x) (r y) .xzr) s = (put s d
      ((((get s x).zeroExtend 128 * (get s y).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]
  rfl

theorem lowStep (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r x) (r y) .xzr) s = (put s d (get s x * get s y)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, show s.readReg64 .xzr = 0#64 by rfl, State.writeReg] <;>
  rfl

theorem combineStep (p : Program) (s : State) :
    p.evalInst (.logicalShift .W64 .ORR (r 13) (r 13) (r 10) .LSL 0) s = (put s 13 (get s 13 ||| get s 10)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 1) 8 = true) :
    p.evalInst (.str .X64 (r 13) (.Offset (r 1) 0)) s = (s.setMem (s.mem.write64 (get s 1) (get s 13))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

end Lantern.ARM64.lantern_sidecar_time
