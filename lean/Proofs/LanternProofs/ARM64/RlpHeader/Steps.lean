import LanternProofs.RlpHeaderStores
import LanternProofs.ARM64.RlpHeader.Loop

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


theorem plusStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .ADD (r d) (r a) (r b)) s =
      (put s d (get s a + get s b)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,addWithCarry64_false_res]

theorem checkStep (p : Program) (s : State) :
    p.evalInst checkLen s =
      (s.setPState (AddWithCarry64 (get s 9) (~~~(56)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

theorem addImmStep (p : Program) (s : State) (dest src : Nat) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r dest) (r src) imm false) s =
      (put s dest (get s src + imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_false_res]

theorem minusOne (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUB d d 1) s = (put s d (get s d - 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,subResult]
  rw [show 18446744073709551614#64 = ~~~(1#64) from rfl,subResult]

theorem shiftStep (p : Program) (s : State) :
    p.evalInst shrink s = (put s 9 (get s 9 >>> (8:Nat))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  <;> rfl

theorem repeatStep (p : Program) (s : State) :
    p.evalInst (.cbz .W64 true (r 9) (-20)) s =
      (if get s 9 = 0 then s.advancePC else s.setPC (s.pc + (-20))) := by
  by_cases h : get s 9 = 0 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,h,show s.readReg64 (r 9) = get s 9 from rfl]

theorem longStep (p : Program) (s : State) :
    p.evalInst (.bCond .CS 12) s =
      (if s.pstate.c then s.setPC (s.pc + 12) else s.advancePC) := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds]
  <;> rfl

theorem adjustStep (p : Program) (s : State) (f : Bool) :
    p.evalInst (immOp (if f then .ADD else .SUB) 11 11 1) s =
      (put s 11 (if f then get s 11+1 else get s 11-1)).advancePC := by
  cases f
  · exact minusOne ..
  · exact addImmStep p s 11 11 1


end Lantern.Proofs.ARM64.RlpHeader
