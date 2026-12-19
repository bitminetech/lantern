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

def mask1Log (e : Env) (_a : Args) : List Event := [
    ev e 65,
    ev e 66,
    ev e 67,
    ev e 68]


theorem runMask1 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 65 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (bits a &&& 6) ≠ 6 then 76 else 69) t ∧
      Segment e s t (mask1Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s65 := s
  have h65 : Ready e 65 s65 := h
  have b65 : s65.mem.read8 = s.mem.read8 := rfl
  have cpu65 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s65 = (put s65 8 (addr (bits a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s65 = (put s65 8 (get s65 6)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s65.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g6]
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := register ha h65 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu65 [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65]
  have cpu66 : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0x6) s66 = (put s66 8 (addr (bits a &&& 6))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0x6) s66 =
        (put s66 8 (get s66 8 &&& addr (6))).advancePC := by
      rfl
    rw [mv,x65]
    exact congrArg (fun w => (put s66 8 w).advancePC) (andAddr (bits a) 6)
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=.logicalImm .W64 .AND (r 8) (r 8) 0x6) rfl rfl rfl 8 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66];exact b66
  obtain ⟨s68,h68,p67,flags67,m67,r67⟩ := compareImm ha h67 (by decide) 8 0x6 rfl
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67];exact b67
  obtain ⟨s69,h69,p68,m68,r68⟩ := branch ha h68 (by decide) (j:=76) .NE 32
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((bits a &&& 6) ≠ 6)
    (by rw [flags67,x66];simp only [ConditionHolds,subZ];exact notEq (show (bits a &&& 6) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 6 < 2^64 by decide))
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68];exact b68
  exact ⟨_,
    h69,
    (((p65.join p66).join p67).join p68),
    b69,
    (by rw [r68 0, r67 0, r66 0 (by decide) (by decide), r65 0 (by decide) (by decide), g0]),
    (by rw [r68 1, r67 1, r66 1 (by decide) (by decide), r65 1 (by decide) (by decide), g1]),
    (by rw [r68 2, r67 2, r66 2 (by decide) (by decide), r65 2 (by decide) (by decide), g2]),
    (by rw [r68 4, r67 4, r66 4 (by decide) (by decide), r65 4 (by decide) (by decide), g4]),
    (by rw [r68 5, r67 5, r66 5 (by decide) (by decide), r65 5 (by decide) (by decide), g5]),
    (by rw [r68 6, r67 6, r66 6 (by decide) (by decide), r65 6 (by decide) (by decide), g6]),
    (by rw [r68 7, r67 7, r66 7 (by decide) (by decide), r65 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
