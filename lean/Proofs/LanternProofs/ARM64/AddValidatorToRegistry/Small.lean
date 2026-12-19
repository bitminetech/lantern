import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Octet

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

open Lantern.Reference.ForkDataRoot (Wrote)

def pathSmallLog (e : Env) (_a : Args) : List Event := [
    ev e 107]

theorem runSmall (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 107 s)
    (orig : s.mem.read8 = m) :
    ∃ t, Ready e 108 t ∧
      Segment e s t (pathSmallLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (1) := by
  let s0 := s
  have h0 : Ready e 107 s0 := h
  have b0 : s0.mem.read8 = m := orig
  have cpu0 : e.prog.evalInst (movZ 0 0x1) s0 = (put s0 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  exact ⟨_,
    h1,
    p0,
    b1,
    by rw [x0]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
