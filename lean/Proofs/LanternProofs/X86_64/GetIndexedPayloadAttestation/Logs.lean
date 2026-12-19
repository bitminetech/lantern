import LanternProofs.X86_64.GetIndexedPayloadAttestation.Room
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Fork
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Window
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Setup
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Load
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Test
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Append
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Next
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Bump
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Header
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Length
import LanternProofs.X86_64.GetIndexedPayloadAttestation.First
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Second
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Third
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Rotate
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Tail
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Short
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Invalid
import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Branches

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
def blockLog (e : Env) (a : Args) : Block → Log
  | .room => roomLog e a
  | .fork => forkLog e a
  | .window => windowLog e a
  | .setup => setupLog e a
  | .load j => loadLog e a j
  | .test j k => testLog e a j k
  | .append j k => appendLog e a j k
  | .next j k => nextLog e a j k
  | .bump j => bumpLog e a j
  | .header => headerLog e a
  | .length => lengthLog e a
  | .first idx => firstLog e a idx
  | .second idx => secondLog e a idx
  | .third idx => thirdLog e a idx
  | .rotate idx => rotateLog e a idx
  | .tail => tailLog e a
  | .short => shortLog e a
  | .invalid => invalidLog e a
def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .room => roomData e a
  | .fork => forkData e a
  | .window => windowData e a
  | .setup => setupData e a
  | .load j => loadData e a j
  | .test j k => testData e a j k
  | .append j k => appendData e a j k
  | .next j k => nextData e a j k
  | .bump j => bumpData e a j
  | .header => headerData e a
  | .length => lengthData e a
  | .first idx => firstData e a idx
  | .second idx => secondData e a idx
  | .third idx => thirdData e a idx
  | .rotate idx => rotateData e a idx
  | .tail => tailData e a
  | .short => shortData e a
  | .invalid => invalidData e a
def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .sort => 248
  | .short => 258
  | .invalid => 264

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


end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
