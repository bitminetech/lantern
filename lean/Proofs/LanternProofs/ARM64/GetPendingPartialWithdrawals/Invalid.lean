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

def invalidLog (e : Env) (_a : Args) : List Event := [
    ev e 164]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e 164 s) :
    ∃ t, Ready e 165 t ∧
      Segment e s t (invalidLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (13) := by
  let s164 := s
  have h164 : Ready e 164 s164 := h
  have b164 : s164.mem.read8 = s.mem.read8 := rfl
  have cpu164 : e.prog.evalInst (movZ 0 0xd) s164 = (put s164 0 (addr (13))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s165,h165,p164,x164,r164,m164⟩ := register ha h164 (by decide)
    (op:=movZ 0 0xd) rfl rfl rfl 0 (by decide) _ cpu164 [] (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have b165 : s165.mem.read8 = s.mem.read8 := by rw [m164]
  exact ⟨_,
    h165,
    p164,
    b165,
    x164⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
