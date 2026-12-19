import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Logs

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

def endOf : Site → Nat
  | .fixed => 42
  | .nodes => 68
  | .votes => 92

structure Pointers (s : State) (q : Lantern.Proofs.StoreCopy.Region) (n : Nat) : Prop where
  src : get s 1 = addr (q.src+n)
  dst : get s 7 = addr (q.dst+n)
  len : get s 3 = addr (q.len-n)

structure Keeps (s t : State) : Prop where
  z0 : get t 0 = get s 0
  z2 : get t 2 = get s 2
  z5 : get t 5 = get s 5
  z6 : get t 6 = get s 6
  z8 : get t 8 = get s 8

theorem Keeps.refl : Keeps s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Keeps.trans (x : Keeps s t) {f : State} (y : Keeps t f) : Keeps s f :=
  ⟨y.z0.trans x.z0,
   y.z2.trans x.z2,
   y.z5.trans x.z5,
   y.z6.trans x.z6,
   y.z8.trans x.z8⟩

end Lantern.Proofs.ARM64.StoreCopy
