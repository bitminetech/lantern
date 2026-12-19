import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def overflowLog (e : Env) (_a : Args) : List Event := [
    ev e 49]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e 49 s) (orig : s.mem.read8 = m) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (overflowLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (4) := by
  let s49 := s
  have h49 : Ready e 49 s49 := h
  have b49 : s49.mem.read8 = m := orig
  have cpu49 : e.prog.evalInst (movZ 0 0x4) s49 = (put s49 0 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=movZ 0 0x4) rfl rfl rfl 0 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = m := by rw [m49];exact b49
  exact ⟨_,
    h50,
    p49,
    b50,
    x49⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
