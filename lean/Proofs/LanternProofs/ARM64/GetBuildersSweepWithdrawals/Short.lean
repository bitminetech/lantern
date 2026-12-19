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

def shortLog (e : Env) (_a : Args) : List Event := [
    ev e 142]


theorem runShort (ha : admitted e m a)
    (h : Ready e 142 s) :
    ∃ t, Ready e 143 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s142 := s
  have h142 : Ready e 142 s142 := h
  have b142 : s142.mem.read8 = s.mem.read8 := rfl
  have cpu142 : e.prog.evalInst (movZ 0 0x1) s142 = (put s142 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s143,h143,p142,x142,r142,m142⟩ := register ha h142 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu142 [] (Event.mk.injEq .. |>.mpr ⟨h142.pc,h142.sp,rfl,rfl⟩)
  have b143 : s143.mem.read8 = s.mem.read8 := by rw [m142]
  exact ⟨_,
    h143,
    p142,
    b143,
    x142⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
