import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Room
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Scratch
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Epoch
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Zero
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Previous
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Prev
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Cur
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Init
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.BeginScan
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Test
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Activation
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.ExitCheck
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Slashed
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Flag
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Emit
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Bump
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Next
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Finish
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Done
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Short
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Invalid
import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → Log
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

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .room => roomData e a
  | .scratch => scratchData e a
  | .epoch => epochData e a
  | .zero => zeroData e a
  | .previous => previousData e a
  | .prev => prevData e a
  | .cur => curData e a
  | .init => initData e a
  | .beginScan => beginscanData e a
  | .test => testData e a
  | .activation idx => activationData e a idx
  | .exitCheck idx => exitcheckData e a idx
  | .slashed idx => slashedData e a idx
  | .flag idx => flagData e a idx
  | .emit j => emitData e a j
  | .bump => bumpData e a
  | .next => nextData e a
  | .finish => finishData e a
  | .done => doneData e a
  | .short => shortData e a
  | .invalid => invalidData e a

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 212
  | .short => 218
  | .invalid => 224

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

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
