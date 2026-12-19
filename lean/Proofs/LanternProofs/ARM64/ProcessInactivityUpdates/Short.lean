import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def shortLog (e : Env) (_a : Args) : List Event := [
    ev e 78]


theorem runShort (ha : admitted e m a)
    (h : Ready e 78 s) :
    ∃ t, Ready e 79 t ∧
      Segment e s t (shortLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (1) := by
  let s78 := s
  have h78 : Ready e 78 s78 := h
  have b78 : s78.mem.read8 = s.mem.read8 := rfl
  have cpu78 : e.prog.evalInst (movZ 0 0x1) s78 = (put s78 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s79,h79,p78,x78,r78,m78⟩ := register ha h78 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu78 [] (Event.mk.injEq .. |>.mpr ⟨h78.pc,h78.sp,rfl,rfl⟩)
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78]
  exact ⟨_,
    h79,
    p78,
    b79,
    x78⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
