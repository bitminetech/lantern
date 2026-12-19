import LanternProofs.X86_64.ProcessInactivityUpdates.Room
import LanternProofs.X86_64.ProcessInactivityUpdates.Genesis
import LanternProofs.X86_64.ProcessInactivityUpdates.Final
import LanternProofs.X86_64.ProcessInactivityUpdates.InvalidTime
import LanternProofs.X86_64.ProcessInactivityUpdates.Delay
import LanternProofs.X86_64.ProcessInactivityUpdates.Rate
import LanternProofs.X86_64.ProcessInactivityUpdates.Init
import LanternProofs.X86_64.ProcessInactivityUpdates.Test
import LanternProofs.X86_64.ProcessInactivityUpdates.Activation
import LanternProofs.X86_64.ProcessInactivityUpdates.ExitCheck
import LanternProofs.X86_64.ProcessInactivityUpdates.Slashed
import LanternProofs.X86_64.ProcessInactivityUpdates.Flag
import LanternProofs.X86_64.ProcessInactivityUpdates.Hit
import LanternProofs.X86_64.ProcessInactivityUpdates.Dec
import LanternProofs.X86_64.ProcessInactivityUpdates.Inactive
import LanternProofs.X86_64.ProcessInactivityUpdates.Withdraw
import LanternProofs.X86_64.ProcessInactivityUpdates.Miss
import LanternProofs.X86_64.ProcessInactivityUpdates.Add
import LanternProofs.X86_64.ProcessInactivityUpdates.Advance
import LanternProofs.X86_64.ProcessInactivityUpdates.CheckHit
import LanternProofs.X86_64.ProcessInactivityUpdates.Recover
import LanternProofs.X86_64.ProcessInactivityUpdates.Clamp
import LanternProofs.X86_64.ProcessInactivityUpdates.Sub
import LanternProofs.X86_64.ProcessInactivityUpdates.Store
import LanternProofs.X86_64.ProcessInactivityUpdates.Next
import LanternProofs.X86_64.ProcessInactivityUpdates.Done
import LanternProofs.X86_64.ProcessInactivityUpdates.Short
import LanternProofs.X86_64.ProcessInactivityUpdates.Invalid
import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → Log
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

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .room => roomData e a
  | .genesis => genesisData e a
  | .final => finalData e a
  | .invalidTime => invalidtimeData e a
  | .delay => delayData e a
  | .rate => rateData e a
  | .init => initData e a
  | .test => testData e a
  | .activation idx => activationData e a idx
  | .exitCheck idx => exitcheckData e a idx
  | .slashed idx => slashedData e a idx
  | .flag idx => flagData e a idx
  | .hit idx => hitData e a idx
  | .dec => decData e a
  | .inactive idx => inactiveData e a idx
  | .withdraw idx => withdrawData e a idx
  | .miss => missData e a
  | .add idx => addData e a idx
  | .advance => advanceData e a
  | .checkHit => checkhitData e a
  | .recover => recoverData e a
  | .clamp => clampData e a
  | .sub => subData e a
  | .store idx => storeData e a idx
  | .next => nextData e a
  | .done => doneData e a
  | .short => shortData e a
  | .invalid => invalidData e a

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 268
  | .short => 274
  | .invalid => 284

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

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
