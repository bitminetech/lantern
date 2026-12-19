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

def invalidLog (e : Env) (_a : Args) : List Event := [
    ev e 63]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e 63 s) :
    ∃ t, Ready e 64 t ∧
      Segment e s t (invalidLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (3) := by
  let s63 := s
  have h63 : Ready e 63 s63 := h
  have b63 : s63.mem.read8 = s.mem.read8 := rfl
  have cpu63 : e.prog.evalInst (movZ 0 0x3) s63 = (put s63 0 (addr (3))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s64,h64,p63,x63,r63,m63⟩ := register ha h63 (by decide)
    (op:=movZ 0 0x3) rfl rfl rfl 0 (by decide) _ cpu63 [] (Event.mk.injEq .. |>.mpr ⟨h63.pc,h63.sp,rfl,rfl⟩)
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63]
  exact ⟨_,
    h64,
    p63,
    b64,
    x63⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
