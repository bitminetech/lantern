import LanternProofs.ARM64.WeighJustificationAndFinalization.DoubleLeft
import LanternProofs.ARM64.WeighJustificationAndFinalization.TripleLeft
import LanternProofs.ARM64.WeighJustificationAndFinalization.TwiceTotal
import LanternProofs.ARM64.WeighJustificationAndFinalization.Threshold
import LanternProofs.ARM64.WeighJustificationAndFinalization.Genesis
import LanternProofs.ARM64.WeighJustificationAndFinalization.Back
import LanternProofs.ARM64.WeighJustificationAndFinalization.PreviousSlot
import LanternProofs.ARM64.WeighJustificationAndFinalization.PreviousLimit
import LanternProofs.ARM64.WeighJustificationAndFinalization.MarkPrevious
import LanternProofs.ARM64.WeighJustificationAndFinalization.DoubleRight
import LanternProofs.ARM64.WeighJustificationAndFinalization.TripleRight
import LanternProofs.ARM64.WeighJustificationAndFinalization.CurrentTest
import LanternProofs.ARM64.WeighJustificationAndFinalization.CurrentSlot
import LanternProofs.ARM64.WeighJustificationAndFinalization.CurrentLimit
import LanternProofs.ARM64.WeighJustificationAndFinalization.MarkCurrent
import LanternProofs.ARM64.WeighJustificationAndFinalization.Begin
import LanternProofs.ARM64.WeighJustificationAndFinalization.Mask0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Add0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Compare0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Select0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Mask1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Add1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Compare1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Select1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Mask2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Add2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Compare2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Select2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Mask3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Add3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Compare3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Select3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Final
import LanternProofs.ARM64.WeighJustificationAndFinalization.Commit0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Commit1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Commit2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Commit3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Commit4
import LanternProofs.ARM64.WeighJustificationAndFinalization.WriteBits
import LanternProofs.ARM64.WeighJustificationAndFinalization.Move0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Move1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Move2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Move3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Move4
import LanternProofs.ARM64.WeighJustificationAndFinalization.New
import LanternProofs.ARM64.WeighJustificationAndFinalization.Epoch
import LanternProofs.ARM64.WeighJustificationAndFinalization.Locate
import LanternProofs.ARM64.WeighJustificationAndFinalization.Root0
import LanternProofs.ARM64.WeighJustificationAndFinalization.Root1
import LanternProofs.ARM64.WeighJustificationAndFinalization.Root2
import LanternProofs.ARM64.WeighJustificationAndFinalization.Root3
import LanternProofs.ARM64.WeighJustificationAndFinalization.Done
import LanternProofs.ARM64.WeighJustificationAndFinalization.SlotError
import LanternProofs.ARM64.WeighJustificationAndFinalization.Overflow
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.Branches

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → List Event
  | .doubleLeft => doubleleftLog e a
  | .tripleLeft => tripleleftLog e a
  | .twiceTotal => twicetotalLog e a
  | .threshold => thresholdLog e a
  | .genesis => genesisLog e a
  | .back => backLog e a
  | .previousSlot => previousslotLog e a
  | .previousLimit => previouslimitLog e a
  | .markPrevious => markpreviousLog e a
  | .doubleRight => doublerightLog e a
  | .tripleRight => triplerightLog e a
  | .currentTest => currenttestLog e a
  | .currentSlot => currentslotLog e a
  | .currentLimit => currentlimitLog e a
  | .markCurrent => markcurrentLog e a
  | .begin => beginLog e a
  | .mask0 => mask0Log e a
  | .add0 => add0Log e a
  | .compare0 => compare0Log e a
  | .select0 => select0Log e a
  | .mask1 => mask1Log e a
  | .add1 => add1Log e a
  | .compare1 => compare1Log e a
  | .select1 => select1Log e a
  | .mask2 => mask2Log e a
  | .add2 => add2Log e a
  | .compare2 => compare2Log e a
  | .select2 => select2Log e a
  | .mask3 => mask3Log e a
  | .add3 => add3Log e a
  | .compare3 => compare3Log e a
  | .select3 => select3Log e a
  | .final => finalLog e a
  | .commit0 => commit0Log e a
  | .commit1 => commit1Log e a
  | .commit2 => commit2Log e a
  | .commit3 => commit3Log e a
  | .commit4 => commit4Log e a
  | .writeBits => writebitsLog e a
  | .move0 => move0Log e a
  | .move1 => move1Log e a
  | .move2 => move2Log e a
  | .move3 => move3Log e a
  | .move4 => move4Log e a
  | .new => newLog e a
  | .epoch => epochLog e a
  | .locate => locateLog e a
  | .root0 => root0Log e a
  | .root1 => root1Log e a
  | .root2 => root2Log e a
  | .root3 => root3Log e a
  | .done => doneLog e a
  | .slotError => sloterrorLog e a
  | .overflow => overflowLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 140
  | .slotError => 144
  | .overflow => 148

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 14 := by
  cases x <;> exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 14*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
