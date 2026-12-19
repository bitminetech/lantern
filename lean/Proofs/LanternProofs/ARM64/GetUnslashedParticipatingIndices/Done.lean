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

def doneLog (e : Env) (_a : Args) : List Event := [
    ev e 59]


theorem runDone (ha : admitted e m a)
    (h : Ready e 59 s) :
    ∃ t, Ready e 60 t ∧
      Segment e s t (doneLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (0) := by
  let s59 := s
  have h59 : Ready e 59 s59 := h
  have b59 : s59.mem.read8 = s.mem.read8 := rfl
  have cpu59 : e.prog.evalInst (movZ 0 0x0) s59 = (put s59 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := register ha h59 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu59 [] (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59]
  exact ⟨_,
    h60,
    p59,
    b60,
    x59⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
