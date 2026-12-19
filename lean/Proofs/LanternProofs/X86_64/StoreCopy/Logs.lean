import LanternProofs.X86_64.StoreCopy.Blocks
import LanternProofs.X86_64.StoreCopy.Count
import LanternProofs.X86_64.StoreCopy.Multiply
import LanternProofs.X86_64.StoreCopy.Offset
import LanternProofs.X86_64.StoreCopy.Header
import LanternProofs.X86_64.StoreCopy.Capacity
import LanternProofs.X86_64.StoreCopy.Setup
import LanternProofs.X86_64.StoreCopy.FixFirst
import LanternProofs.X86_64.StoreCopy.FixSecond
import LanternProofs.X86_64.StoreCopy.FixThird
import LanternProofs.X86_64.StoreCopy.NodeSetup
import LanternProofs.X86_64.StoreCopy.VoteSetup
import LanternProofs.X86_64.StoreCopy.Check
import LanternProofs.X86_64.StoreCopy.Init
import LanternProofs.X86_64.StoreCopy.Blank0
import LanternProofs.X86_64.StoreCopy.Blank1
import LanternProofs.X86_64.StoreCopy.Blank2
import LanternProofs.X86_64.StoreCopy.Blank3
import LanternProofs.X86_64.StoreCopy.Next
import LanternProofs.X86_64.StoreCopy.Good
import LanternProofs.X86_64.StoreCopy.Bad
import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Branches

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
def baseOf : Site → Nat
  | .fixed => 115
  | .nodes => 171
  | .votes => 203

def gateLog (_e : Env) (_a : Args) (_site : Site) : Log :=
  []

def bulkLog (e : Env) (_a : Args) (site : Site) (_idx : Nat) : Log :=
  [entry e (baseOf site + 0) i115]

def tailLog (e : Env) (_a : Args) (site : Site) : Log :=
  [entry e (baseOf site + 0) i115]

def wordLog (_e : Env) (_a : Args) (_site : Site) (_idx : Nat) : Log :=
  []

def blockLog (e : Env) (a : Args) : Block → Log
  | .blocks => blocksLog e a
  | .count => countLog e a
  | .multiply => multiplyLog e a
  | .offset => offsetLog e a
  | .header => headerLog e a
  | .capacity => capacityLog e a
  | .setup => setupLog e a
  | .fixfirst => fixfirstLog e a
  | .fixsecond => fixsecondLog e a
  | .fixthird => fixthirdLog e a
  | .nodesetup => nodesetupLog e a
  | .votesetup => votesetupLog e a
  | .check => checkLog e a
  | .init => initLog e a
  | .blank0 idx => blank0Log e a idx
  | .blank1 idx => blank1Log e a idx
  | .blank2 idx => blank2Log e a idx
  | .blank3 idx => blank3Log e a idx
  | .next idx => nextLog e a idx
  | .good => goodLog e a
  | .bad => badLog e a
  | .gate site => gateLog e a site
  | .bulk site idx => bulkLog e a site idx
  | .tail site => tailLog e a site
  | .word site idx => wordLog e a site idx
def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def gateData (_e : Env) (_a : Args) (_site : Site) : List DataAccess :=
  []

def bulkData (_e : Env) (a : Args) (site : Site) (idx : Nat) : List DataAccess :=
  [rd ((region a site).src + idx) 1,
    wr ((region a site).dst + idx) 1]

def tailData (_e : Env) (_a : Args) (_site : Site) : List DataAccess :=
  []

def wordData (_e : Env) (_a : Args) (_site : Site) (_idx : Nat) : List DataAccess :=
  []

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .blocks => blocksData e a
  | .count => countData e a
  | .multiply => multiplyData e a
  | .offset => offsetData e a
  | .header => headerData e a
  | .capacity => capacityData e a
  | .setup => setupData e a
  | .fixfirst => fixfirstData e a
  | .fixsecond => fixsecondData e a
  | .fixthird => fixthirdData e a
  | .nodesetup => nodesetupData e a
  | .votesetup => votesetupData e a
  | .check => checkData e a
  | .init => initData e a
  | .blank0 idx => blank0Data e a idx
  | .blank1 idx => blank1Data e a idx
  | .blank2 idx => blank2Data e a idx
  | .blank3 idx => blank3Data e a idx
  | .next idx => nextData e a idx
  | .good => goodData e a
  | .bad => badData e a
  | .gate site => gateData e a site
  | .bulk site idx => bulkData e a site idx
  | .tail site => tailData e a site
  | .word site idx => wordData e a site idx
def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 249
  | .short => 255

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


end Lantern.Proofs.X86_64.StoreCopy
