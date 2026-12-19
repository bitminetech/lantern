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

def mask3Log (e : Env) (_a : Args) : List Event := [
    ev e 87,
    ev e 88,
    ev e 89,
    ev e 90]


theorem runMask3 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 87 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (bits a &&& 3) ≠ 3 then 98 else 91) t ∧
      Segment e s t (mask3Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s87 := s
  have h87 : Ready e 87 s87 := h
  have b87 : s87.mem.read8 = s.mem.read8 := rfl
  have cpu87 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s87 = (put s87 8 (addr (bits a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) s87 = (put s87 8 (get s87 6)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s87.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g6]
  obtain ⟨s88,h88,p87,x87,r87,m87⟩ := register ha h87 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu87 [] (Event.mk.injEq .. |>.mpr ⟨h87.pc,h87.sp,rfl,rfl⟩)
  have b88 : s88.mem.read8 = s.mem.read8 := by rw [m87]
  have cpu88 : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0x3) s88 = (put s88 8 (addr (bits a &&& 3))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 0x3) s88 =
        (put s88 8 (get s88 8 &&& addr (3))).advancePC := by
      rfl
    rw [mv,x87]
    exact congrArg (fun w => (put s88 8 w).advancePC) (andAddr (bits a) 3)
  obtain ⟨s89,h89,p88,x88,r88,m88⟩ := register ha h88 (by decide)
    (op:=.logicalImm .W64 .AND (r 8) (r 8) 0x3) rfl rfl rfl 8 (by decide) _ cpu88 [] (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have b89 : s89.mem.read8 = s.mem.read8 := by rw [m88];exact b88
  obtain ⟨s90,h90,p89,flags89,m89,r89⟩ := compareImm ha h89 (by decide) 8 0x3 rfl
  have b90 : s90.mem.read8 = s.mem.read8 := by rw [m89];exact b89
  obtain ⟨s91,h91,p90,m90,r90⟩ := branch ha h90 (by decide) (j:=98) .NE 32
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((bits a &&& 3) ≠ 3)
    (by rw [flags89,x88];simp only [ConditionHolds,subZ];exact notEq (show (bits a &&& 3) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 3 < 2^64 by decide))
  have b91 : s91.mem.read8 = s.mem.read8 := by rw [m90];exact b90
  exact ⟨_,
    h91,
    (((p87.join p88).join p89).join p90),
    b91,
    (by rw [r90 0, r89 0, r88 0 (by decide) (by decide), r87 0 (by decide) (by decide), g0]),
    (by rw [r90 1, r89 1, r88 1 (by decide) (by decide), r87 1 (by decide) (by decide), g1]),
    (by rw [r90 2, r89 2, r88 2 (by decide) (by decide), r87 2 (by decide) (by decide), g2]),
    (by rw [r90 4, r89 4, r88 4 (by decide) (by decide), r87 4 (by decide) (by decide), g4]),
    (by rw [r90 5, r89 5, r88 5 (by decide) (by decide), r87 5 (by decide) (by decide), g5]),
    (by rw [r90 6, r89 6, r88 6 (by decide) (by decide), r87 6 (by decide) (by decide), g6]),
    (by rw [r90 7, r89 7, r88 7 (by decide) (by decide), r87 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
