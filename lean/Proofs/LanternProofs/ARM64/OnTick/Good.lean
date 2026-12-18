import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Basic

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def goodLog (e : Env) (_a : Args) := [ev e 50]

theorem runGood (ha : admitted e m a) (_he : Entry m a) (w : Words)
    (h : Ready e 50 s) (bank : Bank m a s.mem.read8 (w)) :
    ∃ t, Ready e 51 t ∧
      Segment e s t (goodLog e a) ∧
      Bank m a t.mem.read8 (w) ∧
      get t 0 = addr 0 := by
  let s50 := s
  have h50 : Ready e 50 s50 := h
  have b50 : Bank m a s50.mem.read8 (w) := bank
  have cpu50 : e.prog.evalInst (movZ 0 0) s50 = (put s50 0 (addr 0)).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s51,h51,p50,x50,r50,m50⟩ := register ha h50 (by decide)
    (op:=movZ 0 0) rfl rfl rfl 0 (by decide) _ cpu50 [] (Event.mk.injEq .. |>.mpr ⟨h50.pc,h50.sp,rfl,rfl⟩)
  have b51 : Bank m a s51.mem.read8 (w) := by rw [m50]; exact b50
  exact ⟨_,
    h51,
    p50,
    b51,
    x50⟩

end Lantern.Proofs.ARM64.OnTick
