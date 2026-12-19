import LanternProofs.X86_64.ProcessSlashings.Scratch
import LanternProofs.X86_64.ProcessSlashings.Init
import LanternProofs.X86_64.ProcessSlashings.Test
import LanternProofs.X86_64.ProcessSlashings.Activation
import LanternProofs.X86_64.ProcessSlashings.Exit
import LanternProofs.X86_64.ProcessSlashings.Sum
import LanternProofs.X86_64.ProcessSlashings.Next
import LanternProofs.X86_64.ProcessSlashings.Floor
import LanternProofs.X86_64.ProcessSlashings.Raise
import LanternProofs.X86_64.ProcessSlashings.Setup
import LanternProofs.X86_64.ProcessSlashings.Recent
import LanternProofs.X86_64.ProcessSlashings.Bump
import LanternProofs.X86_64.ProcessSlashings.Multiply
import LanternProofs.X86_64.ProcessSlashings.Cap
import LanternProofs.X86_64.ProcessSlashings.Limit
import LanternProofs.X86_64.ProcessSlashings.Fork
import LanternProofs.X86_64.ProcessSlashings.Rate
import LanternProofs.X86_64.ProcessSlashings.Enter
import LanternProofs.X86_64.ProcessSlashings.Scan
import LanternProofs.X86_64.ProcessSlashings.Flag
import LanternProofs.X86_64.ProcessSlashings.Due
import LanternProofs.X86_64.ProcessSlashings.Product
import LanternProofs.X86_64.ProcessSlashings.Forked
import LanternProofs.X86_64.ProcessSlashings.Older
import LanternProofs.X86_64.ProcessSlashings.Balance
import LanternProofs.X86_64.ProcessSlashings.Clip
import LanternProofs.X86_64.ProcessSlashings.Write
import LanternProofs.X86_64.ProcessSlashings.Advance
import LanternProofs.X86_64.ProcessSlashings.Done
import LanternProofs.X86_64.ProcessSlashings.Invalid
import LanternProofs.X86_64.ProcessSlashings.Short
import LanternProofs.X86_64.ProcessSlashings.Recent1
import LanternProofs.X86_64.ProcessSlashings.Recent2
import LanternProofs.X86_64.ProcessSlashings.Recent3
import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Branches

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

def extraLog (_e : Env) (_a : Args) : Log := []

def commitLog (_e : Env) (_a : Args) : Log := []

def storesumLog (_e : Env) (_a : Args) : Log := []

def bump0Log (_e : Env) (_a : Args) : Log := []

def blockLog (e : Env) (a : Args) : Block → Log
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

def extraData (_e : Env) (_a : Args) : List DataAccess := []

def commitData (_e : Env) (_a : Args) : List DataAccess := []

def storesumData (_e : Env) (_a : Args) : List DataAccess := []

def bump0Data (_e : Env) (_a : Args) : List DataAccess := []

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .scratch => scratchData e a
  | .init => initData e a
  | .test => testData e a
  | .activation idx => activationData e a idx
  | .exit idx => exitData e a idx
  | .sum idx => sumData e a idx
  | .next => nextData e a
  | .floor => floorData e a
  | .raise => raiseData e a
  | .setup => setupData e a
  | .recent idx => recentData e a idx
  | .bump => bumpData e a
  | .multiply => multiplyData e a
  | .cap => capData e a
  | .limit => limitData e a
  | .fork => forkData e a
  | .rate => rateData e a
  | .enter => enterData e a
  | .scan => scanData e a
  | .flag idx => flagData e a idx
  | .due idx => dueData e a idx
  | .product idx => productData e a idx
  | .forked => forkedData e a
  | .older => olderData e a
  | .extra => extraData e a
  | .balance idx => balanceData e a idx
  | .clip => clipData e a
  | .write idx => writeData e a idx
  | .advance => advanceData e a
  | .done => doneData e a
  | .invalid => invalidData e a
  | .short => shortData e a
  | .commit => commitData e a
  | .storeSum => storesumData e a
  | .bump0 => bump0Data e a
  | .recent1 idx => recent1Data e a idx
  | .recent2 idx => recent2Data e a idx
  | .recent3 idx => recent3Data e a idx

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 431
  | .invalid => 442
  | .short => 448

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

end Lantern.Proofs.X86_64.ProcessSlashings
