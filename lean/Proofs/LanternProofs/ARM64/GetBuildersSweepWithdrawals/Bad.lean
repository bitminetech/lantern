import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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

def badLog (e : Env) (_a : Args) : List Event := [
    ev e 146]


theorem runBad (ha : admitted e m a)
    (h : Ready e 146 s) :
    ∃ t, Ready e 147 t ∧
      Segment e s t (badLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (31) := by
  let s146 := s
  have h146 : Ready e 146 s146 := h
  have b146 : s146.mem.read8 = s.mem.read8 := rfl
  have cpu146 : e.prog.evalInst (movZ 0 0x1f) s146 = (put s146 0 (addr (31))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s147,h147,p146,x146,r146,m146⟩ := register ha h146 (by decide)
    (op:=movZ 0 0x1f) rfl rfl rfl 0 (by decide) _ cpu146 [] (Event.mk.injEq .. |>.mpr ⟨h146.pc,h146.sp,rfl,rfl⟩)
  have b147 : s147.mem.read8 = s.mem.read8 := by rw [m146]
  exact ⟨_,
    h147,
    p146,
    b147,
    x146⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
