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

def badLog (e : Env) (_a : Args) : List Event := [
    ev e 166]


theorem runBad (ha : admitted e m a)
    (h : Ready e 166 s) :
    ∃ t, Ready e 167 t ∧
      Segment e s t (badLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (31) := by
  let s166 := s
  have h166 : Ready e 166 s166 := h
  have b166 : s166.mem.read8 = s.mem.read8 := rfl
  have cpu166 : e.prog.evalInst (movZ 0 0x1f) s166 = (put s166 0 (addr (31))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s167,h167,p166,x166,r166,m166⟩ := register ha h166 (by decide)
    (op:=movZ 0 0x1f) rfl rfl rfl 0 (by decide) _ cpu166 [] (Event.mk.injEq .. |>.mpr ⟨h166.pc,h166.sp,rfl,rfl⟩)
  have b167 : s167.mem.read8 = s.mem.read8 := by rw [m166]
  exact ⟨_,
    h167,
    p166,
    b167,
    x166⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
