import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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
    ev e 171]


theorem runBad (ha : admitted e m a)
    (h : Ready e 171 s) :
    ∃ t, Ready e 172 t ∧
      Segment e s t (badLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (31) := by
  let s171 := s
  have h171 : Ready e 171 s171 := h
  have b171 : s171.mem.read8 = s.mem.read8 := rfl
  have cpu171 : e.prog.evalInst (movZ 0 0x1f) s171 = (put s171 0 (addr (31))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s172,h172,p171,x171,r171,m171⟩ := register ha h171 (by decide)
    (op:=movZ 0 0x1f) rfl rfl rfl 0 (by decide) _ cpu171 [] (Event.mk.injEq .. |>.mpr ⟨h171.pc,h171.sp,rfl,rfl⟩)
  have b172 : s172.mem.read8 = s.mem.read8 := by rw [m171]
  exact ⟨_,
    h172,
    p171,
    b172,
    x171⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
