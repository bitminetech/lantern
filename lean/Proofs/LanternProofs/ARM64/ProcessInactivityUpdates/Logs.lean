import LanternProofs.ARM64.ProcessInactivityUpdates.Room
import LanternProofs.ARM64.ProcessInactivityUpdates.Genesis
import LanternProofs.ARM64.ProcessInactivityUpdates.Final
import LanternProofs.ARM64.ProcessInactivityUpdates.InvalidTime
import LanternProofs.ARM64.ProcessInactivityUpdates.Delay
import LanternProofs.ARM64.ProcessInactivityUpdates.Rate
import LanternProofs.ARM64.ProcessInactivityUpdates.Init
import LanternProofs.ARM64.ProcessInactivityUpdates.Test
import LanternProofs.ARM64.ProcessInactivityUpdates.Activation
import LanternProofs.ARM64.ProcessInactivityUpdates.ExitCheck
import LanternProofs.ARM64.ProcessInactivityUpdates.Slashed
import LanternProofs.ARM64.ProcessInactivityUpdates.Flag
import LanternProofs.ARM64.ProcessInactivityUpdates.Hit
import LanternProofs.ARM64.ProcessInactivityUpdates.Dec
import LanternProofs.ARM64.ProcessInactivityUpdates.Inactive
import LanternProofs.ARM64.ProcessInactivityUpdates.Withdraw
import LanternProofs.ARM64.ProcessInactivityUpdates.Miss
import LanternProofs.ARM64.ProcessInactivityUpdates.Add
import LanternProofs.ARM64.ProcessInactivityUpdates.Advance
import LanternProofs.ARM64.ProcessInactivityUpdates.CheckHit
import LanternProofs.ARM64.ProcessInactivityUpdates.Recover
import LanternProofs.ARM64.ProcessInactivityUpdates.Clamp
import LanternProofs.ARM64.ProcessInactivityUpdates.Sub
import LanternProofs.ARM64.ProcessInactivityUpdates.Store
import LanternProofs.ARM64.ProcessInactivityUpdates.Next
import LanternProofs.ARM64.ProcessInactivityUpdates.Done
import LanternProofs.ARM64.ProcessInactivityUpdates.Short
import LanternProofs.ARM64.ProcessInactivityUpdates.Invalid
import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)

variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → List Event
  | .room => roomLog e a
  | .genesis => genesisLog e a
  | .final => finalLog e a
  | .invalidTime => invalidtimeLog e a
  | .delay => delayLog e a
  | .rate => rateLog e a
  | .init => initLog e a
  | .test => testLog e a
  | .activation idx => activationLog e a idx
  | .exitCheck idx => exitcheckLog e a idx
  | .slashed idx => slashedLog e a idx
  | .flag idx => flagLog e a idx
  | .hit idx => hitLog e a idx
  | .dec => decLog e a
  | .inactive idx => inactiveLog e a idx
  | .withdraw idx => withdrawLog e a idx
  | .miss => missLog e a
  | .add idx => addLog e a idx
  | .advance => advanceLog e a
  | .checkHit => checkhitLog e a
  | .recover => recoverLog e a
  | .clamp => clampLog e a
  | .sub => subLog e a
  | .store idx => storeLog e a idx
  | .next => nextLog e a
  | .done => doneLog e a
  | .short => shortLog e a
  | .invalid => invalidLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 77
  | .short => 79
  | .invalid => 83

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

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
