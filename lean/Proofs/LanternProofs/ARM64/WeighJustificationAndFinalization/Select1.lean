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

def select1Log (e : Env) (_a : Args) : List Event := [
    ev e 74,
    ev e 75]


theorem runSelect1 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 74 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 76 t ∧
      Segment e s t (select1Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (cell a 1) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s74 := s
  have h74 : Ready e 74 s74 := h
  have b74 : s74.mem.read8 = s.mem.read8 := rfl
  have cpu74 : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s74 = (put s74 1 (addr (header a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) s74 = (put s74 1 (get s74 7)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s74.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g7]
  obtain ⟨s75,h75,p74,x74,r74,m74⟩ := register ha h74 (by decide)
    (op:=.logicalShift .W64 .ORR (r 1) .xzr (r 7) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu74 [] (Event.mk.injEq .. |>.mpr ⟨h74.pc,h74.sp,rfl,rfl⟩)
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74]
  have cpu75 : e.prog.evalInst (immOp .ADD 1 1 0x8) s75 = (put s75 1 (addr (cell a 1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x74];exact congrArg (fun w => (put s75 1 w).advancePC) (plusAddr (header a) (8) (cell a 1) (by rfl))
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := register ha h75 (by decide)
    (op:=immOp .ADD 1 1 0x8) rfl rfl rfl 1 (by decide) _ cpu75 [] (Event.mk.injEq .. |>.mpr ⟨h75.pc,h75.sp,rfl,rfl⟩)
  have b76 : s76.mem.read8 = s.mem.read8 := by rw [m75];exact b75
  exact ⟨_,
    h76,
    (p74.join p75),
    b76,
    (by rw [r75 0 (by decide) (by decide), r74 0 (by decide) (by decide), g0]),
    x75,
    (by rw [r75 2 (by decide) (by decide), r74 2 (by decide) (by decide), g2]),
    (by rw [r75 4 (by decide) (by decide), r74 4 (by decide) (by decide), g4]),
    (by rw [r75 5 (by decide) (by decide), r74 5 (by decide) (by decide), g5]),
    (by rw [r75 6 (by decide) (by decide), r74 6 (by decide) (by decide), g6]),
    (by rw [r75 7 (by decide) (by decide), r74 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
