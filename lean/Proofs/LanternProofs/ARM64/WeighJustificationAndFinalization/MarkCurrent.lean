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

def markcurrentLog (e : Env) (_a : Args) : List Event := [
    ev e 51,
    ev e 52]


theorem runMarkCurrent (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 51 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (current a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 53 t ∧
      Segment e s t (markcurrentLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (current a+1) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (before a ||| 1) ∧
      get t 7 = addr (header a) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : s51.mem.read8 = s.mem.read8 := rfl
  have cpu51 : e.prog.evalInst (immOp .ADD 2 2 0x1) s51 = (put s51 2 (addr (current a+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g2];exact congrArg (fun w => (put s51 2 w).advancePC) (plusAddr (current a) (1) (current a+1) (by rfl))
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op:=immOp .ADD 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu51 [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51]
  have cpu52 : e.prog.evalInst (.logicalImm .W64 .ORR (r 6) (r 6) 0x1) s52 = (put s52 6 (addr (before a ||| 1))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .ORR (r 6) (r 6) 0x1) s52 =
        (put s52 6 (get s52 6 ||| addr (1))).advancePC := by
      rfl
    rw [mv,r51 6 (by decide) (by decide),g6]
    exact congrArg (fun w => (put s52 6 w).advancePC) (orAddr (before a) 1)
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op:=.logicalImm .W64 .ORR (r 6) (r 6) 0x1) rfl rfl rfl 6 (by decide) _ cpu52 [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52];exact b52
  exact ⟨_,
    h53,
    (p51.join p52),
    b53,
    (by rw [r52 0 (by decide) (by decide), r51 0 (by decide) (by decide), g0]),
    (by rw [r52 2 (by decide) (by decide), x51]),
    (by rw [r52 4 (by decide) (by decide), r51 4 (by decide) (by decide), g4]),
    (by rw [r52 5 (by decide) (by decide), r51 5 (by decide) (by decide), g5]),
    x52,
    (by rw [r52 7 (by decide) (by decide), r51 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
