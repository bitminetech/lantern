import LanternProofs.ARM64.StoreCopy.Blocks
import LanternProofs.ARM64.StoreCopy.Count
import LanternProofs.ARM64.StoreCopy.Multiply
import LanternProofs.ARM64.StoreCopy.Offset
import LanternProofs.ARM64.StoreCopy.Header
import LanternProofs.ARM64.StoreCopy.Capacity
import LanternProofs.ARM64.StoreCopy.Setup
import LanternProofs.ARM64.StoreCopy.FixFirst
import LanternProofs.ARM64.StoreCopy.FixSecond
import LanternProofs.ARM64.StoreCopy.FixThird
import LanternProofs.ARM64.StoreCopy.NodeSetup
import LanternProofs.ARM64.StoreCopy.VoteSetup
import LanternProofs.ARM64.StoreCopy.Check
import LanternProofs.ARM64.StoreCopy.Init
import LanternProofs.ARM64.StoreCopy.Blank0
import LanternProofs.ARM64.StoreCopy.Blank1
import LanternProofs.ARM64.StoreCopy.Blank2
import LanternProofs.ARM64.StoreCopy.Blank3
import LanternProofs.ARM64.StoreCopy.Next
import LanternProofs.ARM64.StoreCopy.Good
import LanternProofs.ARM64.StoreCopy.Bad
import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Branches

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
def baseOf : Site → Nat
  | .fixed => 24
  | .nodes => 50
  | .votes => 74

def gateLog (e : Env) (_a : Args) (site : Site) : List Event :=
  [ev e (baseOf site + 0),
    ev e (baseOf site + 1)]

def bulkLog (e : Env) (a : Args) (site : Site) (idx : Nat) : List Event :=
  [ev e (baseOf site + 2) [⟨false,addr ((region a site).src + idx),16⟩, ⟨false,addr ((region a site).src+(idx+16)),16⟩],
    ev e (baseOf site + 3) [⟨false,addr ((region a site).src+(idx+32)),16⟩, ⟨false,addr ((region a site).src+(idx+48)),16⟩],
    ev e (baseOf site + 4) [⟨true,addr ((region a site).dst + idx),16⟩, ⟨true,addr ((region a site).dst+(idx+16)),16⟩],
    ev e (baseOf site + 5) [⟨true,addr ((region a site).dst+(idx+32)),16⟩, ⟨true,addr ((region a site).dst+(idx+48)),16⟩],
    ev e (baseOf site + 6),
    ev e (baseOf site + 7),
    ev e (baseOf site + 8),
    ev e (baseOf site + 9),
    ev e (baseOf site + 10)]

def tailLog (e : Env) (_a : Args) (site : Site) : List Event :=
  [ev e (baseOf site + 11)]

def wordLog (e : Env) (a : Args) (site : Site) (idx : Nat) : List Event :=
  [ev e (baseOf site + 12) [⟨false,addr ((region a site).src + idx),8⟩],
    ev e (baseOf site + 13) [⟨true,addr ((region a site).dst + idx),8⟩],
    ev e (baseOf site + 14),
    ev e (baseOf site + 15),
    ev e (baseOf site + 16),
    ev e (baseOf site + 17)]

def blockLog (e : Env) (a : Args) : Block → List Event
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

def returnAt : EndAt → Nat
  | .done => 102
  | .short => 104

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


end Lantern.Proofs.ARM64.StoreCopy
