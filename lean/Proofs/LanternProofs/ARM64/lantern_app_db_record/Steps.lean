import LanternProofs.AppDbRecordStores
import LanternProofs.ARM64.lantern_app_db_record.Loop

namespace Lantern.Proofs.ARM64.lantern_app_db_record

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


theorem addImmStep (p : Program) (s : State) (dest src : Nat) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r dest) (r src) imm false) s =
      (put s dest (get s src + imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_false_res]

theorem subImmStep (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUB d d 24) s = (put s d (get s d - 24)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,subResult]
  exact congrArg (fun x => (put s d x).advancePC) (subResult (get s d) 24)

theorem subRegStep (p : Program) (s : State) (src : Nat) :
    p.evalInst (regOp .SUB (r 10) (r 10) (r src)) s = (put s 10 (get s 10 - get s src)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,subResult]

theorem baseStep (p : Program) (s : State) :
    p.evalInst (regOp .ADD (r 0) (r 1) (r 9)) s = (put s 0 (get s 1 + get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,addWithCarry64_false_res]

theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 10 (get s 10 ||| get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

theorem branchStep (p : Program) (s : State) :
    p.evalInst (.cbz .W64 true (r 10) 8) s =
      (if get s 10 = 0 then s.advancePC else s.setPC (s.pc + 8)) := by
  by_cases h : get s 10 = 0 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,h,show s.readReg64 (r 10) = get s 10 from rfl]

end Lantern.Proofs.ARM64.lantern_app_db_record
