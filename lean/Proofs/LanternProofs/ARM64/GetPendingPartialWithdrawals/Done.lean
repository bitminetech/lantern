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

def doneLog (e : Env) (_a : Args) : List Event := [
    ev e 160]


theorem runDone (ha : admitted e m a)
    (h : Ready e 160 s) :
    ∃ t, Ready e 161 t ∧
      Segment e s t (doneLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (0) := by
  let s160 := s
  have h160 : Ready e 160 s160 := h
  have b160 : s160.mem.read8 = s.mem.read8 := rfl
  have cpu160 : e.prog.evalInst (movZ 0 0x0) s160 = (put s160 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s161,h161,p160,x160,r160,m160⟩ := register ha h160 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu160 [] (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have b161 : s161.mem.read8 = s.mem.read8 := by rw [m160]
  exact ⟨_,
    h161,
    p160,
    b161,
    x160⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
