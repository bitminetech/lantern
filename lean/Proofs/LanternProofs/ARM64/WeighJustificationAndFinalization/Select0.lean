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

def select0Log (e : Env) (_a : Args) : List Event := [
    ev e 63,
    ev e 64]


theorem runSelect0 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 63 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 65 t ∧
      Segment e s t (select0Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (cell a 1) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s63 := s
  have h63 : Ready e 63 s63 := h
  have b63 : s63.mem.read8 = s.mem.read8 := rfl
  have cpu63 : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s63 = (put s63 1 (addr (header a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s63 = (put s63 1 (get s63 7)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s63.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g7]
  obtain ⟨s64,h64,p63,x63,r63,m63⟩ := register ha h63 (by decide)
    (op:=.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu63 [] (Event.mk.injEq .. |>.mpr ⟨h63.pc,h63.sp,rfl,rfl⟩)
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63]
  have cpu64 : e.prog.evalInst (immOp .ADD 1 1 0x8) s64 = (put s64 1 (addr (cell a 1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x63];exact congrArg (fun w => (put s64 1 w).advancePC) (plusAddr (header a) (8) (cell a 1) (by rfl))
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := register ha h64 (by decide)
    (op:=immOp .ADD 1 1 0x8) rfl rfl rfl 1 (by decide) _ cpu64 [] (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64];exact b64
  exact ⟨_,
    h65,
    (p63.join p64),
    b65,
    (by rw [r64 0 (by decide) (by decide), r63 0 (by decide) (by decide), g0]),
    x64,
    (by rw [r64 2 (by decide) (by decide), r63 2 (by decide) (by decide), g2]),
    (by rw [r64 4 (by decide) (by decide), r63 4 (by decide) (by decide), g4]),
    (by rw [r64 5 (by decide) (by decide), r63 5 (by decide) (by decide), g5]),
    (by rw [r64 6 (by decide) (by decide), r63 6 (by decide) (by decide), g6]),
    (by rw [r64 7 (by decide) (by decide), r63 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
