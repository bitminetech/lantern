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

def markpreviousLog (e : Env) (_a : Args) : List Event := [
    ev e 32,
    ev e 33]


theorem runMarkPrevious (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 32 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (previous a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 34 t ∧
      Segment e s t (markpreviousLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (previous a+1) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (shifted a ||| 2) ∧
      get t 7 = addr (header a) := by
  let s32 := s
  have h32 : Ready e 32 s32 := h
  have b32 : s32.mem.read8 = s.mem.read8 := rfl
  have cpu32 : e.prog.evalInst (immOp .ADD 2 2 0x1) s32 = (put s32 2 (addr (previous a+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g2];exact congrArg (fun w => (put s32 2 w).advancePC) (plusAddr (previous a) (1) (previous a+1) (by rfl))
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=immOp .ADD 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32]
  have cpu33 : e.prog.evalInst (.logicalImm .W64 .ORR (r 6) (r 6) 0x2) s33 = (put s33 6 (addr (shifted a ||| 2))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .ORR (r 6) (r 6) 0x2) s33 =
        (put s33 6 (get s33 6 ||| addr (2))).advancePC := by
      rfl
    rw [mv,r32 6 (by decide) (by decide),g6]
    exact congrArg (fun w => (put s33 6 w).advancePC) (orAddr (shifted a) 2)
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op:=.logicalImm .W64 .ORR (r 6) (r 6) 0x2) rfl rfl rfl 6 (by decide) _ cpu33 [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33];exact b33
  exact ⟨_,
    h34,
    (p32.join p33),
    b34,
    (by rw [r33 0 (by decide) (by decide), r32 0 (by decide) (by decide), g0]),
    (by rw [r33 1 (by decide) (by decide), r32 1 (by decide) (by decide), g1]),
    (by rw [r33 2 (by decide) (by decide), x32]),
    (by rw [r33 3 (by decide) (by decide), r32 3 (by decide) (by decide), g3]),
    (by rw [r33 4 (by decide) (by decide), r32 4 (by decide) (by decide), g4]),
    (by rw [r33 5 (by decide) (by decide), r32 5 (by decide) (by decide), g5]),
    x33,
    (by rw [r33 7 (by decide) (by decide), r32 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
