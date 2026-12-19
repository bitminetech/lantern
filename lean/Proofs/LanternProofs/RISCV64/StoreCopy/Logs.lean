import LanternProofs.RISCV64.StoreCopy.Blocks
import LanternProofs.RISCV64.StoreCopy.Count
import LanternProofs.RISCV64.StoreCopy.Multiply
import LanternProofs.RISCV64.StoreCopy.Offset
import LanternProofs.RISCV64.StoreCopy.Header
import LanternProofs.RISCV64.StoreCopy.Capacity
import LanternProofs.RISCV64.StoreCopy.Setup
import LanternProofs.RISCV64.StoreCopy.FixFirst
import LanternProofs.RISCV64.StoreCopy.FixSecond
import LanternProofs.RISCV64.StoreCopy.FixThird
import LanternProofs.RISCV64.StoreCopy.NodeSetup
import LanternProofs.RISCV64.StoreCopy.VoteSetup
import LanternProofs.RISCV64.StoreCopy.Check
import LanternProofs.RISCV64.StoreCopy.Init
import LanternProofs.RISCV64.StoreCopy.Blank0
import LanternProofs.RISCV64.StoreCopy.Blank1
import LanternProofs.RISCV64.StoreCopy.Blank2
import LanternProofs.RISCV64.StoreCopy.Blank3
import LanternProofs.RISCV64.StoreCopy.Next
import LanternProofs.RISCV64.StoreCopy.Good
import LanternProofs.RISCV64.StoreCopy.Bad
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
def baseOf : Site → Nat
  | .fixed => 92
  | .nodes => 208
  | .votes => 312

def gateLog (e : Env) (_a : Args) (site : Site) : List Event :=
  [quiet e (baseOf site + 0)]

def bulkLog (e : Env) (a : Args) (site : Site) (idx : Nat) : List Event :=
  [rwEvent e (baseOf site + 4) false ((region a site).src + idx) 8,
    rwEvent e (baseOf site + 8) false ((region a site).src+(idx+8)) 8,
    rwEvent e (baseOf site + 12) false ((region a site).src+(idx+16)) 8,
    rwEvent e (baseOf site + 16) false ((region a site).src+(idx+24)) 8,
    rwEvent e (baseOf site + 20) true ((region a site).dst + idx) 8,
    rwEvent e (baseOf site + 24) true ((region a site).dst+(idx+8)) 8,
    rwEvent e (baseOf site + 28) true ((region a site).dst+(idx+16)) 8,
    rwEvent e (baseOf site + 32) true ((region a site).dst+(idx+24)) 8,
    quiet e (baseOf site + 36),
    quiet e (baseOf site + 40),
    quiet e (baseOf site + 44),
    quiet e (baseOf site + 48)]

def tailLog (e : Env) (_a : Args) (site : Site) : List Event :=
  if site = .votes then [] else [quiet e (baseOf site + 52)]

def wordLog (e : Env) (a : Args) (site : Site) (idx : Nat) : List Event :=
  if site = .votes then [] else [rwEvent e (baseOf site + 56) false ((region a site).src + idx) 8,
    rwEvent e (baseOf site + 60) true ((region a site).dst + idx) 8,
    quiet e (baseOf site + 64),
    quiet e (baseOf site + 68),
    quiet e (baseOf site + 72),
    quiet e (baseOf site + 76)]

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
  | .done => 404
  | .short => 412

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 16 := by
  cases x <;> try exact of_decide_eq_true rfl
  all_goals rename_i z; first | (cases z <;> exact of_decide_eq_true rfl) | (rename_i site; cases site <;> exact of_decide_eq_true rfl)

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 16*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega


end Lantern.Proofs.RISCV64.StoreCopy
