import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Room
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Fork
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Window
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Setup
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Load
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Test
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Append
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Next
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Bump
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Header
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Length
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.First
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Second
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Third
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Rotate
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Tail
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Short
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Invalid
import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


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
  | .sort => 232
  | .short => 240
  | .invalid => 248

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


end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
