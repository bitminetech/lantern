import LanternProofs.ARM64.CheckpointBlock.Steps


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}

open ComputeStartSlotAtEpoch (shiftLimit log2SlotsPerEpoch)
abbrev upper (p : Preset) : Instr := .bitfield .W64 .UBFM (argReg 4) (argReg 2) (shiftLimit p) 63
abbrev lower (p : Preset) : Instr := .bitfield .W64 .UBFM (argReg 2) (argReg 2) (shiftLimit p) (shiftLimit p - 1)
theorem stepUpper (p : Preset) (prog : Program) (s : State) :
    prog.evalInst (upper p) s = (put s 4 (get s 2 >>> shiftLimit p)).advancePC := by
  cases p <;> rfl

theorem stepLower (p : Preset) (prog : Program) (s : State) :
    prog.evalInst (lower p) s = (put s 2 (get s 2 <<< log2SlotsPerEpoch p)).advancePC := by
  cases p <;> rfl

theorem branchOver (prog : Program) (s : State) (h : get s 4 ≠ 0) :
    prog.evalInst branch s = s.setPC (s.pc+28) := by
  have eq : ((s.readReg64 (.gpr 4#5) == 0#64) != true) = true := by
    change s.readReg64 (.gpr 4#5) ≠ 0#64 at h; simp [h]
  simp only [Program.evalInst,branch,execInstWithSvc,State.readReg,eq,↓reduceIte]

theorem branchOK (prog : Program) (s : State) (h : get s 4 = 0) :
    prog.evalInst branch s = s.advancePC := by
  change s.readReg64 (.gpr 4#5) = 0 at h
  simp [Program.evalInst,branch,execInstWithSvc,State.readReg,h]

theorem stepFail (prog : Program) (s : State) :
    prog.evalInst failCode s = (put s 0 4).advancePC := by rfl

end Lantern.Proofs.ARM64.CheckpointBlock
