import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def shortLog (e : Env) (_a : Args) : List Event := [
    ev e 61]


theorem runShort (ha : admitted e m a)
    (h : Ready e 61 s) :
    ∃ t, Ready e 62 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s61 := s
  have h61 : Ready e 61 s61 := h
  have b61 : s61.mem.read8 = s.mem.read8 := rfl
  have cpu61 : e.prog.evalInst (movZ 0 0x1) s61 = (put s61 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := register ha h61 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu61 [] (Event.mk.injEq .. |>.mpr ⟨h61.pc,h61.sp,rfl,rfl⟩)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61]
  exact ⟨_,
    h62,
    p61,
    b62,
    x61⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
