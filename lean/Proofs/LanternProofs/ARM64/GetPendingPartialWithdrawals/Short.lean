import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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
    ev e 162]


theorem runShort (ha : admitted e m a)
    (h : Ready e 162 s) :
    ∃ t, Ready e 163 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s162 := s
  have h162 : Ready e 162 s162 := h
  have b162 : s162.mem.read8 = s.mem.read8 := rfl
  have cpu162 : e.prog.evalInst (movZ 0 0x1) s162 = (put s162 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s163,h163,p162,x162,r162,m162⟩ := register ha h162 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu162 [] (Event.mk.injEq .. |>.mpr ⟨h162.pc,h162.sp,rfl,rfl⟩)
  have b163 : s163.mem.read8 = s.mem.read8 := by rw [m162]
  exact ⟨_,
    h163,
    p162,
    b163,
    x162⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
