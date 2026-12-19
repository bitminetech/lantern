import LanternProofs.X86_64.WeighJustificationAndFinalization.DoubleLeft
import LanternProofs.X86_64.WeighJustificationAndFinalization.TripleLeft
import LanternProofs.X86_64.WeighJustificationAndFinalization.TwiceTotal
import LanternProofs.X86_64.WeighJustificationAndFinalization.Threshold
import LanternProofs.X86_64.WeighJustificationAndFinalization.Genesis
import LanternProofs.X86_64.WeighJustificationAndFinalization.Back
import LanternProofs.X86_64.WeighJustificationAndFinalization.PreviousSlot
import LanternProofs.X86_64.WeighJustificationAndFinalization.PreviousLimit
import LanternProofs.X86_64.WeighJustificationAndFinalization.MarkPrevious
import LanternProofs.X86_64.WeighJustificationAndFinalization.DoubleRight
import LanternProofs.X86_64.WeighJustificationAndFinalization.TripleRight
import LanternProofs.X86_64.WeighJustificationAndFinalization.CurrentTest
import LanternProofs.X86_64.WeighJustificationAndFinalization.CurrentSlot
import LanternProofs.X86_64.WeighJustificationAndFinalization.CurrentLimit
import LanternProofs.X86_64.WeighJustificationAndFinalization.MarkCurrent
import LanternProofs.X86_64.WeighJustificationAndFinalization.Begin
import LanternProofs.X86_64.WeighJustificationAndFinalization.Mask0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Add0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Compare0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Select0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Mask1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Add1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Compare1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Select1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Mask2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Add2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Compare2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Select2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Mask3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Add3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Compare3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Select3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Final
import LanternProofs.X86_64.WeighJustificationAndFinalization.Commit0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Commit1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Commit2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Commit3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Commit4
import LanternProofs.X86_64.WeighJustificationAndFinalization.WriteBits
import LanternProofs.X86_64.WeighJustificationAndFinalization.Move0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Move1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Move2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Move3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Move4
import LanternProofs.X86_64.WeighJustificationAndFinalization.New
import LanternProofs.X86_64.WeighJustificationAndFinalization.Epoch
import LanternProofs.X86_64.WeighJustificationAndFinalization.Locate
import LanternProofs.X86_64.WeighJustificationAndFinalization.Root0
import LanternProofs.X86_64.WeighJustificationAndFinalization.Root1
import LanternProofs.X86_64.WeighJustificationAndFinalization.Root2
import LanternProofs.X86_64.WeighJustificationAndFinalization.Root3
import LanternProofs.X86_64.WeighJustificationAndFinalization.Done
import LanternProofs.X86_64.WeighJustificationAndFinalization.SlotError
import LanternProofs.X86_64.WeighJustificationAndFinalization.Overflow
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.Branches

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → Log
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

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .doubleLeft => doubleleftData e a
  | .tripleLeft => tripleleftData e a
  | .twiceTotal => twicetotalData e a
  | .threshold => thresholdData e a
  | .genesis => genesisData e a
  | .back => backData e a
  | .previousSlot => previousslotData e a
  | .previousLimit => previouslimitData e a
  | .markPrevious => markpreviousData e a
  | .doubleRight => doublerightData e a
  | .tripleRight => triplerightData e a
  | .currentTest => currenttestData e a
  | .currentSlot => currentslotData e a
  | .currentLimit => currentlimitData e a
  | .markCurrent => markcurrentData e a
  | .begin => beginData e a
  | .mask0 => mask0Data e a
  | .add0 => add0Data e a
  | .compare0 => compare0Data e a
  | .select0 => select0Data e a
  | .mask1 => mask1Data e a
  | .add1 => add1Data e a
  | .compare1 => compare1Data e a
  | .select1 => select1Data e a
  | .mask2 => mask2Data e a
  | .add2 => add2Data e a
  | .compare2 => compare2Data e a
  | .select2 => select2Data e a
  | .mask3 => mask3Data e a
  | .add3 => add3Data e a
  | .compare3 => compare3Data e a
  | .select3 => select3Data e a
  | .final => finalData e a
  | .commit0 => commit0Data e a
  | .commit1 => commit1Data e a
  | .commit2 => commit2Data e a
  | .commit3 => commit3Data e a
  | .commit4 => commit4Data e a
  | .writeBits => writebitsData e a
  | .move0 => move0Data e a
  | .move1 => move1Data e a
  | .move2 => move2Data e a
  | .move3 => move3Data e a
  | .move4 => move4Data e a
  | .new => newData e a
  | .epoch => epochData e a
  | .locate => locateData e a
  | .root0 => root0Data e a
  | .root1 => root1Data e a
  | .root2 => root2Data e a
  | .root3 => root3Data e a
  | .done => doneData e a
  | .slotError => sloterrorData e a
  | .overflow => overflowData e a

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 539
  | .slotError => 557
  | .overflow => 575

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

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
