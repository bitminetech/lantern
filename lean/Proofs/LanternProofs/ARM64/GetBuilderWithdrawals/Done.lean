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

def doneLog (e : Env) (_a : Args) : List Event := [
    ev e 45]


theorem runDone (ha : admitted e m a)
    (h : Ready e 45 s) (orig : Bank m a (total a) s.mem.read8) :
    ∃ t, Ready e 46 t ∧
      Segment e s t (doneLog e a) ∧
      Bank m a (total a) t.mem.read8 ∧
      get t 0 = addr (0) := by
  let s45 := s
  have h45 : Ready e 45 s45 := h
  have b45 : Bank m a (total a) s45.mem.read8 := orig
  have cpu45 : e.prog.evalInst (movZ 0 0x0) s45 = (put s45 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : Bank m a (total a) s46.mem.read8 := by rw [m45];exact b45
  exact ⟨_,
    h46,
    p45,
    b46,
    x45⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
