import LanternProofs.ARM64.ProcessPendingConsolidations.Init
import LanternProofs.ARM64.ProcessPendingConsolidations.Test
import LanternProofs.ARM64.ProcessPendingConsolidations.Slashed
import LanternProofs.ARM64.ProcessPendingConsolidations.Future
import LanternProofs.ARM64.ProcessPendingConsolidations.Alias
import LanternProofs.ARM64.ProcessPendingConsolidations.Amount
import LanternProofs.ARM64.ProcessPendingConsolidations.Lower
import LanternProofs.ARM64.ProcessPendingConsolidations.Add
import LanternProofs.ARM64.ProcessPendingConsolidations.Credit
import LanternProofs.ARM64.ProcessPendingConsolidations.Reload
import LanternProofs.ARM64.ProcessPendingConsolidations.Debit
import LanternProofs.ARM64.ProcessPendingConsolidations.Next
import LanternProofs.ARM64.ProcessPendingConsolidations.Finish
import LanternProofs.ARM64.ProcessPendingConsolidations.Count
import LanternProofs.ARM64.ProcessPendingConsolidations.Compact
import LanternProofs.ARM64.ProcessPendingConsolidations.CopyTest
import LanternProofs.ARM64.ProcessPendingConsolidations.ReadSource
import LanternProofs.ARM64.ProcessPendingConsolidations.PutSource
import LanternProofs.ARM64.ProcessPendingConsolidations.ReadTarget
import LanternProofs.ARM64.ProcessPendingConsolidations.PutTarget
import LanternProofs.ARM64.ProcessPendingConsolidations.Bump
import LanternProofs.ARM64.ProcessPendingConsolidations.Done
import LanternProofs.ARM64.ProcessPendingConsolidations.Invalid
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}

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
  | .done => 65
  | .invalid => 69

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

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
