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

def select3Log (e : Env) (_a : Args) : List Event := [
    ev e 96,
    ev e 97]


theorem runSelect3 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 96 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 98 t ∧
      Segment e s t (select3Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (cell a 6) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s96 := s
  have h96 : Ready e 96 s96 := h
  have b96 : s96.mem.read8 = s.mem.read8 := rfl
  have cpu96 : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s96 = (put s96 1 (addr (header a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s96 = (put s96 1 (get s96 7)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s96.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g7]
  obtain ⟨s97,h97,p96,x96,r96,m96⟩ := register ha h96 (by decide)
    (op:=.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu96 [] (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have b97 : s97.mem.read8 = s.mem.read8 := by rw [m96]
  have cpu97 : e.prog.evalInst (immOp .ADD 1 1 0x30) s97 = (put s97 1 (addr (cell a 6))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x96];exact congrArg (fun w => (put s97 1 w).advancePC) (plusAddr (header a) (48) (cell a 6) (by rfl))
  obtain ⟨s98,h98,p97,x97,r97,m97⟩ := register ha h97 (by decide)
    (op:=immOp .ADD 1 1 0x30) rfl rfl rfl 1 (by decide) _ cpu97 [] (Event.mk.injEq .. |>.mpr ⟨h97.pc,h97.sp,rfl,rfl⟩)
  have b98 : s98.mem.read8 = s.mem.read8 := by rw [m97];exact b97
  exact ⟨_,
    h98,
    (p96.join p97),
    b98,
    (by rw [r97 0 (by decide) (by decide), r96 0 (by decide) (by decide), g0]),
    x97,
    (by rw [r97 2 (by decide) (by decide), r96 2 (by decide) (by decide), g2]),
    (by rw [r97 4 (by decide) (by decide), r96 4 (by decide) (by decide), g4]),
    (by rw [r97 5 (by decide) (by decide), r96 5 (by decide) (by decide), g5]),
    (by rw [r97 6 (by decide) (by decide), r96 6 (by decide) (by decide), g6]),
    (by rw [r97 7 (by decide) (by decide), r96 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
