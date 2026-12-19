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

def select2Log (e : Env) (_a : Args) : List Event := [
    ev e 85,
    ev e 86]


theorem runSelect2 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 85 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 87 t ∧
      Segment e s t (select2Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (cell a 6) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s85 := s
  have h85 : Ready e 85 s85 := h
  have b85 : s85.mem.read8 = s.mem.read8 := rfl
  have cpu85 : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s85 = (put s85 1 (addr (header a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s85 = (put s85 1 (get s85 7)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s85.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g7]
  obtain ⟨s86,h86,p85,x85,r85,m85⟩ := register ha h85 (by decide)
    (op:=.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu85 [] (Event.mk.injEq .. |>.mpr ⟨h85.pc,h85.sp,rfl,rfl⟩)
  have b86 : s86.mem.read8 = s.mem.read8 := by rw [m85]
  have cpu86 : e.prog.evalInst (immOp .ADD 1 1 0x30) s86 = (put s86 1 (addr (cell a 6))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x85];exact congrArg (fun w => (put s86 1 w).advancePC) (plusAddr (header a) (48) (cell a 6) (by rfl))
  obtain ⟨s87,h87,p86,x86,r86,m86⟩ := register ha h86 (by decide)
    (op:=immOp .ADD 1 1 0x30) rfl rfl rfl 1 (by decide) _ cpu86 [] (Event.mk.injEq .. |>.mpr ⟨h86.pc,h86.sp,rfl,rfl⟩)
  have b87 : s87.mem.read8 = s.mem.read8 := by rw [m86];exact b86
  exact ⟨_,
    h87,
    (p85.join p86),
    b87,
    (by rw [r86 0 (by decide) (by decide), r85 0 (by decide) (by decide), g0]),
    x86,
    (by rw [r86 2 (by decide) (by decide), r85 2 (by decide) (by decide), g2]),
    (by rw [r86 4 (by decide) (by decide), r85 4 (by decide) (by decide), g4]),
    (by rw [r86 5 (by decide) (by decide), r85 5 (by decide) (by decide), g5]),
    (by rw [r86 6 (by decide) (by decide), r85 6 (by decide) (by decide), g6]),
    (by rw [r86 7 (by decide) (by decide), r85 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
