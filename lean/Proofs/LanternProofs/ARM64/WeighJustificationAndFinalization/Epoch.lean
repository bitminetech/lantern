import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def epochLog (e : Env) (a : Args) : List Event := [
    ev e 123,
    ev e 124 (wr (cell a 6) 8)]


theorem runEpoch (ha : admitted e m a) (he : Entry m a)
    (_ok : pick a ≠ 0)
    (h : Ready e 123 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 125 t ∧
      Segment e s t (epochLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 6) 8 (chosen a) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (chosen a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s123 := s
  have h123 : Ready e 123 s123 := h
  have b123 : s123.mem.read8 = s.mem.read8 := rfl
  have cpu123 : e.prog.evalInst (immOp .SUB 2 2 0x1) s123 = (put s123 2 (addr (chosen a))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s123 = (put s123 2 (get s123 2 - 1)).advancePC := by
      change (put s123 2 (AddWithCarry64 (get s123 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,g2];exact congrArg (fun w => (put s123 2 w).advancePC) (addrDiff (by omega : 1 ≤ pick a))
  obtain ⟨s124,h124,p123,x123,r123,m123⟩ := register ha h123 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu123 [] (Event.mk.injEq .. |>.mpr ⟨h123.pc,h123.sp,rfl,rfl⟩)
  have b124 : s124.mem.read8 = s.mem.read8 := by rw [m123]
  obtain ⟨s125,h125,p124,wr124,r124⟩ := publish ha h124 (by decide)
    (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).wr 2 7 48 rfl
    (by rw [r123 7 (by decide) (by decide),g7];apply plusAddr (y:=48);unfold cell;omega) (v:=chosen a) (chosenLt a) (by rw [ite_eq_right (by decide)];exact x123)
  rw [b124] at wr124
  have b125 := wr124
  exact ⟨_,
    h125,
    (p123.join p124),
    b125,
    (by rw [r124 0, r123 0 (by decide) (by decide), g0]),
    (by rw [r124 2, x123]),
    (by rw [r124 4, r123 4 (by decide) (by decide), g4]),
    (by rw [r124 7, r123 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
