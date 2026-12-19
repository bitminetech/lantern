import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def shortLog (e : Env) (_a : Args) : List Event := [
    ev e 94]


theorem runShort (ha : admitted e m a)
    (h : Ready e 94 s) :
    ∃ t, Ready e 95 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s94 := s
  have h94 : Ready e 94 s94 := h
  have b94 : s94.mem.read8 = s.mem.read8 := rfl
  have cpu94 : e.prog.evalInst (movZ 0 0x1) s94 = (put s94 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s95,h95,p94,x94,r94,m94⟩ := register ha h94 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu94 [] (Event.mk.injEq .. |>.mpr ⟨h94.pc,h94.sp,rfl,rfl⟩)
  have b95 : s95.mem.read8 = s.mem.read8 := by rw [m94]
  exact ⟨_,
    h95,
    p94,
    b95,
    x94⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
