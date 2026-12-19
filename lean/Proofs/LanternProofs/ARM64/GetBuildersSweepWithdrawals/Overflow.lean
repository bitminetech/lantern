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

def overflowLog (e : Env) (_a : Args) : List Event := [
    ev e 148]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e 148 s) :
    ∃ t, Ready e 149 t ∧
      Segment e s t (overflowLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (4) := by
  let s148 := s
  have h148 : Ready e 148 s148 := h
  have b148 : s148.mem.read8 = s.mem.read8 := rfl
  have cpu148 : e.prog.evalInst (movZ 0 0x4) s148 = (put s148 0 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s149,h149,p148,x148,r148,m148⟩ := register ha h148 (by decide)
    (op:=movZ 0 0x4) rfl rfl rfl 0 (by decide) _ cpu148 [] (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  have b149 : s149.mem.read8 = s.mem.read8 := by rw [m148]
  exact ⟨_,
    h149,
    p148,
    b149,
    x148⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
