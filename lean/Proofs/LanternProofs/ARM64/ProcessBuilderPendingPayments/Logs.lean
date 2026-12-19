import LanternProofs.ARM64.ProcessBuilderPendingPayments.Room
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Scratch
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Init
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Test
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Activation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Exit
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Sum
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Next
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Floor
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Raise
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Scale
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Divide
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Window
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Weight
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Take0
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Put0
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Take1
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Put1
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Take2
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Put2
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Take3
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Put3
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Take4
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Put4
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Advance
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Bump
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Count
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Prepare
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Read
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Write
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Clear
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Rotate
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Done
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Invalid
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Short
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

def commitLog (_e : Env) (_a : Args) : List Event := []

def blockLog (e : Env) (a : Args) : Block → List Event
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

def returnAt : EndAt → Nat
  | .done => 89
  | .invalid => 93
  | .short => 95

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

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
