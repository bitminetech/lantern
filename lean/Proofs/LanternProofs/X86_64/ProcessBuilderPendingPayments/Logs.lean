import LanternProofs.X86_64.ProcessBuilderPendingPayments.Room
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Scratch
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Init
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Test
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Activation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Exit
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Sum
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Next
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Floor
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Raise
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Scale
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Divide
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Window
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Weight
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Take0
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Put0
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Take1
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Put1
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Take2
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Put2
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Take3
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Put3
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Take4
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Put4
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Advance
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Bump
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Count
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Prepare
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Read
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Write
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Clear
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Rotate
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Done
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Invalid
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Short
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

def commitLog (_e : Env) (_a : Args) : Log := []

def blockLog (e : Env) (a : Args) : Block → Log
  | .room => roomLog e a
  | .scratch => scratchLog e a
  | .init => initLog e a
  | .test => testLog e a
  | .activation idx => activationLog e a idx
  | .exit idx => exitLog e a idx
  | .sum idx => sumLog e a idx
  | .next => nextLog e a
  | .floor => floorLog e a
  | .raise => raiseLog e a
  | .scale => scaleLog e a
  | .divide => divideLog e a
  | .window => windowLog e a
  | .weight idx => weightLog e a idx
  | .take0 idx => take0Log e a idx
  | .put0 k => put0Log e a k
  | .take1 idx => take1Log e a idx
  | .put1 k => put1Log e a k
  | .take2 idx => take2Log e a idx
  | .put2 k => put2Log e a k
  | .take3 idx => take3Log e a idx
  | .put3 k => put3Log e a k
  | .take4 idx => take4Log e a idx
  | .put4 k => put4Log e a k
  | .advance => advanceLog e a
  | .bump => bumpLog e a
  | .count => countLog e a
  | .prepare => prepareLog e a
  | .read idx => readLog e a idx
  | .write idx => writeLog e a idx
  | .clear idx => clearLog e a idx
  | .rotate => rotateLog e a
  | .done => doneLog e a
  | .invalid => invalidLog e a
  | .short => shortLog e a
  | .commit => commitLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def commitData (_e : Env) (_a : Args) : List DataAccess := []

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .room => roomData e a
  | .scratch => scratchData e a
  | .init => initData e a
  | .test => testData e a
  | .activation idx => activationData e a idx
  | .exit idx => exitData e a idx
  | .sum idx => sumData e a idx
  | .next => nextData e a
  | .floor => floorData e a
  | .raise => raiseData e a
  | .scale => scaleData e a
  | .divide => divideData e a
  | .window => windowData e a
  | .weight idx => weightData e a idx
  | .take0 idx => take0Data e a idx
  | .put0 k => put0Data e a k
  | .take1 idx => take1Data e a idx
  | .put1 k => put1Data e a k
  | .take2 idx => take2Data e a idx
  | .put2 k => put2Data e a k
  | .take3 idx => take3Data e a idx
  | .put3 k => put3Data e a k
  | .take4 idx => take4Data e a idx
  | .put4 k => put4Data e a k
  | .advance => advanceData e a
  | .bump => bumpData e a
  | .count => countData e a
  | .prepare => prepareData e a
  | .read idx => readData e a idx
  | .write idx => writeData e a idx
  | .clear idx => clearData e a idx
  | .rotate => rotateData e a
  | .done => doneData e a
  | .invalid => invalidData e a
  | .short => shortData e a
  | .commit => commitData e a

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 340
  | .invalid => 351
  | .short => 357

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

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
