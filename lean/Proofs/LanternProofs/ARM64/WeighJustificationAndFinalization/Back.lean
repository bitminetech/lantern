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

def backLog (e : Env) (_a : Args) : List Event := [
    ev e 23]


theorem runBack (ha : admitted e m a) (_he : Entry m a)
    (_ok : current a ≠ 0)
    (h : Ready e 23 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (current a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 24 t ∧
      Segment e s t (backLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (previous a) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (shifted a) ∧
      get t 7 = addr (header a) := by
  let s23 := s
  have h23 : Ready e 23 s23 := h
  have b23 : s23.mem.read8 = s.mem.read8 := rfl
  have cpu23 : e.prog.evalInst (immOp .SUB 2 2 0x1) s23 = (put s23 2 (addr (previous a))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s23 = (put s23 2 (get s23 2 - 1)).advancePC := by
      change (put s23 2 (AddWithCarry64 (get s23 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,g2];exact congrArg (fun w => (put s23 2 w).advancePC) (addrDiff (by omega : 1 ≤ current a))
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := register ha h23 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu23 [] (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23]
  exact ⟨_,
    h24,
    p23,
    b24,
    (by rw [r23 0 (by decide) (by decide), g0]),
    (by rw [r23 1 (by decide) (by decide), g1]),
    x23,
    (by rw [r23 3 (by decide) (by decide), g3]),
    (by rw [r23 4 (by decide) (by decide), g4]),
    (by rw [r23 5 (by decide) (by decide), g5]),
    (by rw [r23 6 (by decide) (by decide), g6]),
    (by rw [r23 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
