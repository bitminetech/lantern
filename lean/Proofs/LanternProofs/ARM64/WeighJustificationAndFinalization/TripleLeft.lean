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

def tripleleftLog (e : Env) (_a : Args) : List Event := [
    ev e 4,
    ev e 5]


theorem runTripleLeft (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.left.toNat+a.left.toNat) < 2^64)
    (h : Ready e 4 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g2 : get s 2 = addr (a.left.toNat))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g8 : get s 8 = addr ((a.left.toNat+a.left.toNat))) :
    ∃ t, Ready e (if 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat then 145 else 6) t ∧
      Segment e s t (tripleleftLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.totalPtr) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
  let s4 := s
  have h4 : Ready e 4 s4 := h
  have b4 : s4.mem.read8 = s.mem.read8 := rfl

  let ps := (AddWithCarry64 (get s4 8) (get s4 2) false).2
  let s5 := ((put s4 8 (addr ((a.left.toNat+a.left.toNat)+a.left.toNat))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 8) (r 8) (r 2) .LSL 0) s4 = s5 := by
    have z : get s4 8 + (get s4 2) = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
      rw [g8,g2];exact plusAddr ((a.left.toNat+a.left.toNat)) (a.left.toNat) ((a.left.toNat+a.left.toNat)+a.left.toNat) (by rfl)
    unfold s5 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r4 (k : Nat) (hk : k < 31) (ne : k ≠ 8) : get s5 k = get s4 k := by
    change get (put s4 8 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h5 : Ready e 5 s5 :=
    ⟨forward (s:=(put s4 8 (addr ((a.left.toNat+a.left.toNat)+a.left.toNat))).setPState ps) h4.pc,h4.running,h4.sp,
      fun k l r => (r4 k (by omega) (by omega)).trans (h4.saved k l r),h4.stable⟩
  have p4 := one ha h4 (by decide) (op:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 2) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have m4 : s5.mem.read8 = s4.mem.read8 := rfl
  have x4 : get s5 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
    change get (put s4 8 _) 8 = _
    apply getPutSame
    decide
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4]
  obtain ⟨s6,h6,p5,m5,r5⟩ := branch ha h5 (by decide) (j:=145) .CS 560
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,g8,g2,addrVal ok,addrVal a.left.toNat_lt,decide_eq_true_eq])
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  exact ⟨_,
    h6,
    (p4.join p5),
    b6,
    (by rw [r5 0, r4 0 (by decide) (by decide), g0]),
    (by rw [r5 1, r4 1 (by decide) (by decide), g1]),
    (by rw [r5 3, r4 3 (by decide) (by decide), g3]),
    (by rw [r5 4, r4 4 (by decide) (by decide), g4]),
    (by rw [r5 8, x4])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
