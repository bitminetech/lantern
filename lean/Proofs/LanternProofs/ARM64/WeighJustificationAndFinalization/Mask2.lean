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

def mask2Log (e : Env) (_a : Args) : List Event := [
    ev e 76,
    ev e 77,
    ev e 78,
    ev e 79]


theorem runMask2 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 76 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (bits a &&& 7) ≠ 7 then 87 else 80) t ∧
      Segment e s t (mask2Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s76 := s
  have h76 : Ready e 76 s76 := h
  have b76 : s76.mem.read8 = s.mem.read8 := rfl
  have cpu76 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s76 = (put s76 8 (addr (bits a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s76 = (put s76 8 (get s76 6)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s76.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g6]
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := register ha h76 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu76 [] (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76]
  have cpu77 : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0x7) s77 = (put s77 8 (addr (bits a &&& 7))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0x7) s77 =
        (put s77 8 (get s77 8 &&& addr (7))).advancePC := by
      rfl
    rw [mv,x76]
    exact congrArg (fun w => (put s77 8 w).advancePC) (andAddr (bits a) 7)
  obtain ⟨s78,h78,p77,x77,r77,m77⟩ := register ha h77 (by decide)
    (op:=.logicalImm .W64 .AND (r 8) (r 8) 0x7) rfl rfl rfl 8 (by decide) _ cpu77 [] (Event.mk.injEq .. |>.mpr ⟨h77.pc,h77.sp,rfl,rfl⟩)
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  obtain ⟨s79,h79,p78,flags78,m78,r78⟩ := compareImm ha h78 (by decide) 8 0x7 rfl
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78];exact b78
  obtain ⟨s80,h80,p79,m79,r79⟩ := branch ha h79 (by decide) (j:=87) .NE 32
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((bits a &&& 7) ≠ 7)
    (by rw [flags78,x77];simp only [ConditionHolds,subZ];exact notEq (show (bits a &&& 7) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 7 < 2^64 by decide))
  have b80 : s80.mem.read8 = s.mem.read8 := by rw [m79];exact b79
  exact ⟨_,
    h80,
    (((p76.join p77).join p78).join p79),
    b80,
    (by rw [r79 0, r78 0, r77 0 (by decide) (by decide), r76 0 (by decide) (by decide), g0]),
    (by rw [r79 1, r78 1, r77 1 (by decide) (by decide), r76 1 (by decide) (by decide), g1]),
    (by rw [r79 2, r78 2, r77 2 (by decide) (by decide), r76 2 (by decide) (by decide), g2]),
    (by rw [r79 4, r78 4, r77 4 (by decide) (by decide), r76 4 (by decide) (by decide), g4]),
    (by rw [r79 5, r78 5, r77 5 (by decide) (by decide), r76 5 (by decide) (by decide), g5]),
    (by rw [r79 6, r78 6, r77 6 (by decide) (by decide), r76 6 (by decide) (by decide), g6]),
    (by rw [r79 7, r78 7, r77 7 (by decide) (by decide), r76 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
