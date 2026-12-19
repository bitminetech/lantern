import LanternProofs.PayloadIndexArithmetic
import LanternProofs.ARM64.GetIndexedPayloadAttestation.CpuLemmas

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
def shortLog (e : Env) (_a : Args) : List Event := [
    ev e 60]


theorem runShort (ha : admitted e m a)
    (h : Ready e 60 s) :
    ∃ t, Ready e 61 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s60 := s
  have h60 : Ready e 60 s60 := h
  have b60 : s60.mem.read8 = s.mem.read8 := rfl
  have cpu60 : e.prog.evalInst (movZ 0 0x1) s60 = (put s60 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s61,h61,p60,x60,r60,m60⟩ := register ha h60 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu60 [] (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60]
  exact ⟨_,
    h61,
    p60,
    b61,
    x60⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
