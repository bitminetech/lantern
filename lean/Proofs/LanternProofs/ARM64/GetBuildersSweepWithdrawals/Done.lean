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

def doneLog (e : Env) (_a : Args) : List Event := [
    ev e 140]


theorem runDone (ha : admitted e m a)
    (h : Ready e 140 s) :
    ∃ t, Ready e 141 t ∧
      Segment e s t (doneLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (0) := by
  let s140 := s
  have h140 : Ready e 140 s140 := h
  have b140 : s140.mem.read8 = s.mem.read8 := rfl
  have cpu140 : e.prog.evalInst (movZ 0 0x0) s140 = (put s140 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s141,h141,p140,x140,r140,m140⟩ := register ha h140 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu140 [] (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  have b141 : s141.mem.read8 = s.mem.read8 := by rw [m140]
  exact ⟨_,
    h141,
    p140,
    b141,
    x140⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
