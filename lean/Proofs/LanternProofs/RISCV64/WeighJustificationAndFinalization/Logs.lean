import LanternProofs.RISCV64.WeighJustificationAndFinalization.DoubleLeft
import LanternProofs.RISCV64.WeighJustificationAndFinalization.TripleLeft
import LanternProofs.RISCV64.WeighJustificationAndFinalization.TwiceTotal
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Threshold
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Genesis
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Back
import LanternProofs.RISCV64.WeighJustificationAndFinalization.PreviousSlot
import LanternProofs.RISCV64.WeighJustificationAndFinalization.PreviousLimit
import LanternProofs.RISCV64.WeighJustificationAndFinalization.MarkPrevious
import LanternProofs.RISCV64.WeighJustificationAndFinalization.DoubleRight
import LanternProofs.RISCV64.WeighJustificationAndFinalization.TripleRight
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CurrentTest
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CurrentSlot
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CurrentLimit
import LanternProofs.RISCV64.WeighJustificationAndFinalization.MarkCurrent
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Begin
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Mask0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Add0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Compare0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Select0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Mask1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Add1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Compare1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Select1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Mask2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Add2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Compare2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Select2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Mask3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Add3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Compare3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Select3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Final
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Commit0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Commit1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Commit2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Commit3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Commit4
import LanternProofs.RISCV64.WeighJustificationAndFinalization.WriteBits
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Move0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Move1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Move2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Move3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Move4
import LanternProofs.RISCV64.WeighJustificationAndFinalization.New
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Epoch
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Locate
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Root0
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Root1
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Root2
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Root3
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Done
import LanternProofs.RISCV64.WeighJustificationAndFinalization.SlotError
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Overflow
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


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
  | .done => 580
  | .slotError => 596
  | .overflow => 612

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

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
