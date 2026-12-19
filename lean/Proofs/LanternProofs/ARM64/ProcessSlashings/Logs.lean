import LanternProofs.ARM64.ProcessSlashings.Scratch
import LanternProofs.ARM64.ProcessSlashings.Init
import LanternProofs.ARM64.ProcessSlashings.Test
import LanternProofs.ARM64.ProcessSlashings.Activation
import LanternProofs.ARM64.ProcessSlashings.Exit
import LanternProofs.ARM64.ProcessSlashings.Sum
import LanternProofs.ARM64.ProcessSlashings.Next
import LanternProofs.ARM64.ProcessSlashings.Floor
import LanternProofs.ARM64.ProcessSlashings.Raise
import LanternProofs.ARM64.ProcessSlashings.Setup
import LanternProofs.ARM64.ProcessSlashings.Recent
import LanternProofs.ARM64.ProcessSlashings.Bump
import LanternProofs.ARM64.ProcessSlashings.Multiply
import LanternProofs.ARM64.ProcessSlashings.Cap
import LanternProofs.ARM64.ProcessSlashings.Limit
import LanternProofs.ARM64.ProcessSlashings.Fork
import LanternProofs.ARM64.ProcessSlashings.Rate
import LanternProofs.ARM64.ProcessSlashings.Enter
import LanternProofs.ARM64.ProcessSlashings.Scan
import LanternProofs.ARM64.ProcessSlashings.Flag
import LanternProofs.ARM64.ProcessSlashings.Due
import LanternProofs.ARM64.ProcessSlashings.Product
import LanternProofs.ARM64.ProcessSlashings.Forked
import LanternProofs.ARM64.ProcessSlashings.Older
import LanternProofs.ARM64.ProcessSlashings.Extra
import LanternProofs.ARM64.ProcessSlashings.Balance
import LanternProofs.ARM64.ProcessSlashings.Clip
import LanternProofs.ARM64.ProcessSlashings.Write
import LanternProofs.ARM64.ProcessSlashings.Advance
import LanternProofs.ARM64.ProcessSlashings.Done
import LanternProofs.ARM64.ProcessSlashings.Invalid
import LanternProofs.ARM64.ProcessSlashings.Short
import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Branches

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

def commitLog (_e : Env) (_a : Args) : List Event := []

def storesumLog (_e : Env) (_a : Args) : List Event := []

def bump0Log (e : Env) (a : Args) : List Event := bumpLog e a

def recent1Log (e : Env) (a : Args) (idx : Nat) : List Event := recentLog e a (idx+1)

def recent2Log (e : Env) (a : Args) (idx : Nat) : List Event := recentLog e a (idx+2)

def recent3Log (e : Env) (a : Args) (idx : Nat) : List Event := recentLog e a (idx+3)

def blockLog (e : Env) (a : Args) : Block → List Event
  | .scratch => scratchLog e a
  | .init => initLog e a
  | .test => testLog e a
  | .activation idx => activationLog e a idx
  | .exit idx => exitLog e a idx
  | .sum idx => sumLog e a idx
  | .next => nextLog e a
  | .floor => floorLog e a
  | .raise => raiseLog e a
  | .setup => setupLog e a
  | .recent idx => recentLog e a idx
  | .bump => bumpLog e a
  | .multiply => multiplyLog e a
  | .cap => capLog e a
  | .limit => limitLog e a
  | .fork => forkLog e a
  | .rate => rateLog e a
  | .enter => enterLog e a
  | .scan => scanLog e a
  | .flag idx => flagLog e a idx
  | .due idx => dueLog e a idx
  | .product idx => productLog e a idx
  | .forked => forkedLog e a
  | .older => olderLog e a
  | .extra => extraLog e a
  | .balance idx => balanceLog e a idx
  | .clip => clipLog e a
  | .write idx => writeLog e a idx
  | .advance => advanceLog e a
  | .done => doneLog e a
  | .invalid => invalidLog e a
  | .short => shortLog e a
  | .commit => commitLog e a
  | .storeSum => storesumLog e a
  | .bump0 => bump0Log e a
  | .recent1 idx => recent1Log e a idx
  | .recent2 idx => recent2Log e a idx
  | .recent3 idx => recent3Log e a idx

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 96
  | .invalid => 100
  | .short => 102

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 16 := by
  cases x <;> exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 16*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.ARM64.ProcessSlashings
