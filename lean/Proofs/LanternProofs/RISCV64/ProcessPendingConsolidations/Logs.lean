import LanternProofs.RISCV64.ProcessPendingConsolidations.Init
import LanternProofs.RISCV64.ProcessPendingConsolidations.Test
import LanternProofs.RISCV64.ProcessPendingConsolidations.Slashed
import LanternProofs.RISCV64.ProcessPendingConsolidations.Future
import LanternProofs.RISCV64.ProcessPendingConsolidations.Alias
import LanternProofs.RISCV64.ProcessPendingConsolidations.Amount
import LanternProofs.RISCV64.ProcessPendingConsolidations.Lower
import LanternProofs.RISCV64.ProcessPendingConsolidations.Add
import LanternProofs.RISCV64.ProcessPendingConsolidations.Credit
import LanternProofs.RISCV64.ProcessPendingConsolidations.Reload
import LanternProofs.RISCV64.ProcessPendingConsolidations.Debit
import LanternProofs.RISCV64.ProcessPendingConsolidations.Next
import LanternProofs.RISCV64.ProcessPendingConsolidations.Finish
import LanternProofs.RISCV64.ProcessPendingConsolidations.Count
import LanternProofs.RISCV64.ProcessPendingConsolidations.Compact
import LanternProofs.RISCV64.ProcessPendingConsolidations.CopyTest
import LanternProofs.RISCV64.ProcessPendingConsolidations.ReadSource
import LanternProofs.RISCV64.ProcessPendingConsolidations.PutSource
import LanternProofs.RISCV64.ProcessPendingConsolidations.ReadTarget
import LanternProofs.RISCV64.ProcessPendingConsolidations.PutTarget
import LanternProofs.RISCV64.ProcessPendingConsolidations.Bump
import LanternProofs.RISCV64.ProcessPendingConsolidations.Done
import LanternProofs.RISCV64.ProcessPendingConsolidations.Invalid
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}

variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → List Event
  | .init => initLog e a
  | .test => testLog e a
  | .slashed idx => slashedLog e a idx
  | .future idx => futureLog e a idx
  | .alias idx => aliasLog e a idx
  | .amount idx => amountLog e a idx
  | .lower => lowerLog e a
  | .add idx => addLog e a idx
  | .credit idx => creditLog e a idx
  | .reload idx => reloadLog e a idx
  | .debit idx => debitLog e a idx
  | .next => nextLog e a
  | .finish => finishLog e a
  | .count => countLog e a
  | .compact => compactLog e a
  | .copyTest => copytestLog e a
  | .readSource idx => readsourceLog e a idx
  | .putSource j => putsourceLog e a j
  | .readTarget idx => readtargetLog e a idx
  | .putTarget j => puttargetLog e a j
  | .bump => bumpLog e a
  | .done => doneLog e a
  | .invalid => invalidLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 240
  | .invalid => 256

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 12 := by
  cases x <;> exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 12*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
