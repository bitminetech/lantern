import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Room
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Scratch
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Epoch
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Zero
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Previous
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Prev
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Cur
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Init
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.BeginScan
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Test
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Activation
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.ExitCheck
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Slashed
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Flag
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Emit
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Bump
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Next
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Finish
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Done
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Short
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Invalid
import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → List Event
  | .room => roomLog e a
  | .scratch => scratchLog e a
  | .epoch => epochLog e a
  | .zero => zeroLog e a
  | .previous => previousLog e a
  | .prev => prevLog e a
  | .cur => curLog e a
  | .init => initLog e a
  | .beginScan => beginscanLog e a
  | .test => testLog e a
  | .activation idx => activationLog e a idx
  | .exitCheck idx => exitcheckLog e a idx
  | .slashed idx => slashedLog e a idx
  | .flag idx => flagLog e a idx
  | .emit j => emitLog e a j
  | .bump => bumpLog e a
  | .next => nextLog e a
  | .finish => finishLog e a
  | .done => doneLog e a
  | .short => shortLog e a
  | .invalid => invalidLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 60
  | .short => 62
  | .invalid => 64

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 10 := by
  cases x <;> exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 10*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
