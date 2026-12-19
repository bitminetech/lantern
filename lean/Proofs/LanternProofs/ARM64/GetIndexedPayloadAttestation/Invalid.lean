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
def invalidLog (e : Env) (_a : Args) : List Event := [
    ev e 62]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e 62 s) :
    ∃ t, Ready e 63 t ∧
      Segment e s t (invalidLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (71) := by
  let s62 := s
  have h62 : Ready e 62 s62 := h
  have b62 : s62.mem.read8 = s.mem.read8 := rfl
  have cpu62 : e.prog.evalInst (movZ 0 0x47) s62 = (put s62 0 (addr (71))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=movZ 0 0x47) rfl rfl rfl 0 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62]
  exact ⟨_,
    h63,
    p62,
    b63,
    x62⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
