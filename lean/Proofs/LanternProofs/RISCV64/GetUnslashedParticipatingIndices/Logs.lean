import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Room
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Scratch
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Epoch
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Zero
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Previous
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Prev
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Cur
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Init
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.BeginScan
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Test
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Activation
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.ExitCheck
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Slashed
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Flag
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Emit
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Bump
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Next
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Finish
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Done
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Short
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Invalid
import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)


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
  | .done => 216
  | .short => 224
  | .invalid => 232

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

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
