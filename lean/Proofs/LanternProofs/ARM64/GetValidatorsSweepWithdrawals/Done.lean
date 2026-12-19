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

def doneLog (e : Env) (_a : Args) : List Event := [
    ev e 165]


theorem runDone (ha : admitted e m a)
    (h : Ready e 165 s) :
    ∃ t, Ready e 166 t ∧
      Segment e s t (doneLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (0) := by
  let s165 := s
  have h165 : Ready e 165 s165 := h
  have b165 : s165.mem.read8 = s.mem.read8 := rfl
  have cpu165 : e.prog.evalInst (movZ 0 0x0) s165 = (put s165 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s166,h166,p165,x165,r165,m165⟩ := register ha h165 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu165 [] (Event.mk.injEq .. |>.mpr ⟨h165.pc,h165.sp,rfl,rfl⟩)
  have b166 : s166.mem.read8 = s.mem.read8 := by rw [m165]
  exact ⟨_,
    h166,
    p165,
    b166,
    x165⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
