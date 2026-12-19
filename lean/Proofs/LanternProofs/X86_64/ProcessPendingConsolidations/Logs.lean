import LanternProofs.X86_64.ProcessPendingConsolidations.Init
import LanternProofs.X86_64.ProcessPendingConsolidations.Test
import LanternProofs.X86_64.ProcessPendingConsolidations.Slashed
import LanternProofs.X86_64.ProcessPendingConsolidations.Future
import LanternProofs.X86_64.ProcessPendingConsolidations.Alias
import LanternProofs.X86_64.ProcessPendingConsolidations.Amount
import LanternProofs.X86_64.ProcessPendingConsolidations.Lower
import LanternProofs.X86_64.ProcessPendingConsolidations.Add
import LanternProofs.X86_64.ProcessPendingConsolidations.Credit
import LanternProofs.X86_64.ProcessPendingConsolidations.Reload
import LanternProofs.X86_64.ProcessPendingConsolidations.Debit
import LanternProofs.X86_64.ProcessPendingConsolidations.Next
import LanternProofs.X86_64.ProcessPendingConsolidations.Finish
import LanternProofs.X86_64.ProcessPendingConsolidations.Count
import LanternProofs.X86_64.ProcessPendingConsolidations.Compact
import LanternProofs.X86_64.ProcessPendingConsolidations.CopyTest
import LanternProofs.X86_64.ProcessPendingConsolidations.ReadSource
import LanternProofs.X86_64.ProcessPendingConsolidations.PutSource
import LanternProofs.X86_64.ProcessPendingConsolidations.ReadTarget
import LanternProofs.X86_64.ProcessPendingConsolidations.PutTarget
import LanternProofs.X86_64.ProcessPendingConsolidations.Bump
import LanternProofs.X86_64.ProcessPendingConsolidations.Done
import LanternProofs.X86_64.ProcessPendingConsolidations.Invalid
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → Log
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

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .init => initData e a
  | .test => testData e a
  | .slashed idx => slashedData e a idx
  | .future idx => futureData e a idx
  | .alias idx => aliasData e a idx
  | .amount idx => amountData e a idx
  | .lower => lowerData e a
  | .add idx => addData e a idx
  | .credit idx => creditData e a idx
  | .reload idx => reloadData e a idx
  | .debit idx => debitData e a idx
  | .next => nextData e a
  | .finish => finishData e a
  | .count => countData e a
  | .compact => compactData e a
  | .copyTest => copytestData e a
  | .readSource idx => readsourceData e a idx
  | .putSource j => putsourceData e a j
  | .readTarget idx => readtargetData e a idx
  | .putTarget j => puttargetData e a j
  | .bump => bumpData e a
  | .done => doneData e a
  | .invalid => invalidData e a

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 225
  | .invalid => 235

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

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
