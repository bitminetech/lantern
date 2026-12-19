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

def overflowLog (e : Env) (_a : Args) : List Event := [
    ev e 173]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e 173 s) :
    ∃ t, Ready e 174 t ∧
      Segment e s t (overflowLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (4) := by
  let s173 := s
  have h173 : Ready e 173 s173 := h
  have b173 : s173.mem.read8 = s.mem.read8 := rfl
  have cpu173 : e.prog.evalInst (movZ 0 0x4) s173 = (put s173 0 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s174,h174,p173,x173,r173,m173⟩ := register ha h173 (by decide)
    (op:=movZ 0 0x4) rfl rfl rfl 0 (by decide) _ cpu173 [] (Event.mk.injEq .. |>.mpr ⟨h173.pc,h173.sp,rfl,rfl⟩)
  have b174 : s174.mem.read8 = s.mem.read8 := by rw [m173]
  exact ⟨_,
    h174,
    p173,
    b174,
    x173⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
