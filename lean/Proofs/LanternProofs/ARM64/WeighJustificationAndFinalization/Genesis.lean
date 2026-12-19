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

def genesisLog (e : Env) (_a : Args) : List Event := [
    ev e 20,
    ev e 21,
    ev e 22]


theorem runGenesis (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 20 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (_g2 : get s 2 = addr (0))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if current a = 0 then 24 else 23) t ∧
      Segment e s t (genesisLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (current a) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (shifted a) ∧
      get t 7 = addr (header a) := by
  let s20 := s
  have h20 : Ready e 20 s20 := h
  have b20 : s20.mem.read8 = s.mem.read8 := rfl
  have cpu20 : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 5) .LSL 0) s20 = (put s20 2 (addr (current a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 5) .LSL 0) s20 = (put s20 2 (get s20 5)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s20.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g5]
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide)
    (op:=.logicalShift .W64 .ORR (r 2) .xzr (r 5) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu20 [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20]
  obtain ⟨s22,h22,p21,flags21,m21,r21⟩ := compareImm ha h21 (by decide) 2 0x0 rfl
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  obtain ⟨s23,h23,p22,m22,r22⟩ := branch ha h22 (by decide) (j:=24) .EQ 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (current a = 0)
    (by rw [flags21,x20];simp only [ConditionHolds,subZ];exact wordEq (show current a < 2^64 by have := epochBound a;omega) (show 0 < 2^64 by decide))
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  exact ⟨_,
    h23,
    ((p20.join p21).join p22),
    b23,
    (by rw [r22 0, r21 0, r20 0 (by decide) (by decide), g0]),
    (by rw [r22 1, r21 1, r20 1 (by decide) (by decide), g1]),
    (by rw [r22 2, r21 2, x20]),
    (by rw [r22 3, r21 3, r20 3 (by decide) (by decide), g3]),
    (by rw [r22 4, r21 4, r20 4 (by decide) (by decide), g4]),
    (by rw [r22 5, r21 5, r20 5 (by decide) (by decide), g5]),
    (by rw [r22 6, r21 6, r20 6 (by decide) (by decide), g6]),
    (by rw [r22 7, r21 7, r20 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
