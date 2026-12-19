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

def overflowLog (e : Env) (_a : Args) : List Event := [
    ev e 168]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e 168 s) :
    ∃ t, Ready e 169 t ∧
      Segment e s t (overflowLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (4) := by
  let s168 := s
  have h168 : Ready e 168 s168 := h
  have b168 : s168.mem.read8 = s.mem.read8 := rfl
  have cpu168 : e.prog.evalInst (movZ 0 0x4) s168 = (put s168 0 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s169,h169,p168,x168,r168,m168⟩ := register ha h168 (by decide)
    (op:=movZ 0 0x4) rfl rfl rfl 0 (by decide) _ cpu168 [] (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have b169 : s169.mem.read8 = s.mem.read8 := by rw [m168]
  exact ⟨_,
    h169,
    p168,
    b169,
    x168⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
