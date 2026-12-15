import LanternProofs.E1HexStores
import LanternProofs.ARM64.lantern_e1_hex.Loop

namespace Lantern.Proofs.ARM64.lantern_e1_hex

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


theorem plusStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .ADD (r d) (r a) (r b)) s =
      (put s d (get s a + get s b)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,addWithCarry64_false_res]

theorem checkStep (p : Program) (s : State) :
    p.evalInst checkDigit s =
      (s.setPState (AddWithCarry64 (get s 10) (~~~(10)) true).2).advancePC := by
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
    p.evalInst shrink s = (put s 10 (get s 9 >>> (4:Nat))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  <;> rfl


end Lantern.Proofs.ARM64.lantern_e1_hex
