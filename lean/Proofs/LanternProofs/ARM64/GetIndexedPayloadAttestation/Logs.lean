import LanternProofs.ARM64.GetIndexedPayloadAttestation.Room
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Fork
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Window
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Setup
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Load
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Test
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Append
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Next
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Bump
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Header
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Length
import LanternProofs.ARM64.GetIndexedPayloadAttestation.First
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Second
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Third
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Rotate
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Tail
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Short
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Invalid
import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Branches

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
def blockLog (e : Env) (a : Args) : Block → List Event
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

def returnAt : EndAt → Nat
  | .sort => 59
  | .short => 61
  | .invalid => 63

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


end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
