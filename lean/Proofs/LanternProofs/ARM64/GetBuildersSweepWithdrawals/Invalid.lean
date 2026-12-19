import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
    ev e 144]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e 144 s) :
    ∃ t, Ready e 145 t ∧
      Segment e s t (invalidLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (13) := by
  let s144 := s
  have h144 : Ready e 144 s144 := h
  have b144 : s144.mem.read8 = s.mem.read8 := rfl
  have cpu144 : e.prog.evalInst (movZ 0 0xd) s144 = (put s144 0 (addr (13))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s145,h145,p144,x144,r144,m144⟩ := register ha h144 (by decide)
    (op:=movZ 0 0xd) rfl rfl rfl 0 (by decide) _ cpu144 [] (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  have b145 : s145.mem.read8 = s.mem.read8 := by rw [m144]
  exact ⟨_,
    h145,
    p144,
    b145,
    x144⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
