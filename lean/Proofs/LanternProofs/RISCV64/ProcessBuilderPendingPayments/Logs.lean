import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Room
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Scratch
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Init
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Test
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Activation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Exit
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Sum
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Next
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Floor
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Raise
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Scale
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Divide
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Window
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Weight
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Take0
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Put0
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Take1
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Put1
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Take2
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Put2
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Take3
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Put3
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Take4
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Put4
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Advance
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Bump
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Count
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Prepare
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Read
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Write
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Clear
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Rotate
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Done
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Invalid
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Short
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Commit
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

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
  | .done => 336
  | .invalid => 352
  | .short => 360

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

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
