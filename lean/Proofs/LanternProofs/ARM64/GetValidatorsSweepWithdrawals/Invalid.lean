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

def invalidLog (e : Env) (_a : Args) : List Event := [
    ev e 169]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e 169 s) :
    ∃ t, Ready e 170 t ∧
      Segment e s t (invalidLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (13) := by
  let s169 := s
  have h169 : Ready e 169 s169 := h
  have b169 : s169.mem.read8 = s.mem.read8 := rfl
  have cpu169 : e.prog.evalInst (movZ 0 0xd) s169 = (put s169 0 (addr (13))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s170,h170,p169,x169,r169,m169⟩ := register ha h169 (by decide)
    (op:=movZ 0 0xd) rfl rfl rfl 0 (by decide) _ cpu169 [] (Event.mk.injEq .. |>.mpr ⟨h169.pc,h169.sp,rfl,rfl⟩)
  have b170 : s170.mem.read8 = s.mem.read8 := by rw [m169]
  exact ⟨_,
    h170,
    p169,
    b170,
    x169⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
