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

def mask0Log (e : Env) (_a : Args) : List Event := [
    ev e 54,
    ev e 55,
    ev e 56,
    ev e 57]


theorem runMask0 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (bits a &&& 14) ≠ 14 then 65 else 58) t ∧
      Segment e s t (mask0Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  have cpu54 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s54 = (put s54 8 (addr (bits a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s54 = (put s54 8 (get s54 6)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s54.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g6]
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu54 [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  have cpu55 : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0xe) s55 = (put s55 8 (addr (bits a &&& 14))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0xe) s55 =
        (put s55 8 (get s55 8 &&& addr (14))).advancePC := by
      rfl
    rw [mv,x54]
    exact congrArg (fun w => (put s55 8 w).advancePC) (andAddr (bits a) 14)
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=.logicalImm .W64 .AND (r 8) (r 8) 0xe) rfl rfl rfl 8 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  obtain ⟨s57,h57,p56,flags56,m56,r56⟩ := compareImm ha h56 (by decide) 8 0xe rfl
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  obtain ⟨s58,h58,p57,m57,r57⟩ := branch ha h57 (by decide) (j:=65) .NE 32
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((bits a &&& 14) ≠ 14)
    (by rw [flags56,x55];simp only [ConditionHolds,subZ];exact notEq (show (bits a &&& 14) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 14 < 2^64 by decide))
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57];exact b57
  exact ⟨_,
    h58,
    (((p54.join p55).join p56).join p57),
    b58,
    (by rw [r57 0, r56 0, r55 0 (by decide) (by decide), r54 0 (by decide) (by decide), g0]),
    (by rw [r57 1, r56 1, r55 1 (by decide) (by decide), r54 1 (by decide) (by decide), g1]),
    (by rw [r57 2, r56 2, r55 2 (by decide) (by decide), r54 2 (by decide) (by decide), g2]),
    (by rw [r57 4, r56 4, r55 4 (by decide) (by decide), r54 4 (by decide) (by decide), g4]),
    (by rw [r57 5, r56 5, r55 5 (by decide) (by decide), r54 5 (by decide) (by decide), g5]),
    (by rw [r57 6, r56 6, r55 6 (by decide) (by decide), r54 6 (by decide) (by decide), g6]),
    (by rw [r57 7, r56 7, r55 7 (by decide) (by decide), r54 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
