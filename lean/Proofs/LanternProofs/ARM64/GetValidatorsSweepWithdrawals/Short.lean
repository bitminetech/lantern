import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def shortLog (e : Env) (_a : Args) : List Event := [
    ev e 167]


theorem runShort (ha : admitted e m a)
    (h : Ready e 167 s) :
    ∃ t, Ready e 168 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s167 := s
  have h167 : Ready e 167 s167 := h
  have b167 : s167.mem.read8 = s.mem.read8 := rfl
  have cpu167 : e.prog.evalInst (movZ 0 0x1) s167 = (put s167 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s168,h168,p167,x167,r167,m167⟩ := register ha h167 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu167 [] (Event.mk.injEq .. |>.mpr ⟨h167.pc,h167.sp,rfl,rfl⟩)
  have b168 : s168.mem.read8 = s.mem.read8 := by rw [m167]
  exact ⟨_,
    h168,
    p167,
    b168,
    x167⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
