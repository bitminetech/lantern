import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Fallback

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

attribute [local irreducible] baseOffset

open Lantern.Proofs.ARM64.lantern_app_store_slot (subC addRegStep movZStep)
open Lantern.ARM64



attribute [local irreducible] selected stride Lantern.Reference.GetCommitteeCountPerSlot.row

abbrev pickPC (e : Setup) (k : Nat) := (if e.pr = .mainnet then 69 else 67) + k
abbrev addStack (d : Nat) (n : BitVec 12) : Instr := .addSubImm .W64 .ADD (r d) .sp n false
abbrev computeRow : Instr := .dataProc3 .W64 .MADD (r 0) (r 11) (r 10) (r 12)
abbrev checkIndex : Instr := .addSubImm .W64 .ADDS .xzr (r 11) 1 false
abbrev pickRow : Instr := .condSelect .W64 .CSEL (r 0) .xzr (r 0) .EQ

theorem addStackStep (pg : Program) (s : State) (d : Nat) (n : BitVec 12) :
    pg.evalInst (addStack d n) s = (put s d (s.sp + n.setWidth 64)).advancePC := by
  simp [addStack,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res]

theorem computeStep (pg : Program) (s : State) :
    pg.evalInst computeRow s = (put s 0 (get s 11 * get s 10 + get s 12)).advancePC := by
  simp [computeRow,BitVec.add_comm,Program.evalInst,execInstWithSvc,State.writeReg,State.readReg]

theorem checkStep (pg : Program) (s : State) :
    pg.evalInst checkIndex s =
      (s.setPState (AddWithCarry64 (get s 11) 1 false).2).advancePC := by
  simp [checkIndex,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg]

theorem pickStep (pg : Program) (s : State) :
    pg.evalInst pickRow s = (put s 0 (if s.pstate.z then 0 else get s 0)).advancePC := by
  simp [pickRow,Program.evalInst,execInstWithSvc,ConditionHolds,State.writeReg,State.readReg]

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
