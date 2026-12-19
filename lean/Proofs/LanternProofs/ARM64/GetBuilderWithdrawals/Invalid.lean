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

def invalidLog (e : Env) (_a : Args) : List Event := [
    ev e 47]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e 47 s) (orig : s.mem.read8 = m) :
    ∃ t, Ready e 48 t ∧
      Segment e s t (invalidLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (13) := by
  let s47 := s
  have h47 : Ready e 47 s47 := h
  have b47 : s47.mem.read8 = m := orig
  have cpu47 : e.prog.evalInst (movZ 0 0xd) s47 = (put s47 0 (addr (13))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op:=movZ 0 0xd) rfl rfl rfl 0 (by decide) _ cpu47 [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have b48 : s48.mem.read8 = m := by rw [m47];exact b47
  exact ⟨_,
    h48,
    p47,
    b48,
    x47⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
