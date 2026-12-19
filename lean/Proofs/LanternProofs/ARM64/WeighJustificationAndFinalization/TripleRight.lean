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

def triplerightLog (e : Env) (_a : Args) : List Event := [
    ev e 38,
    ev e 39]


theorem runTripleRight (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.right.toNat+a.right.toNat) < 2^64)
    (h : Ready e 38 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (prevPick a))
    (g3 : get s 3 = addr (a.right.toNat))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr ((a.right.toNat+a.right.toNat))) :
    ∃ t, Ready e (if 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat then 145 else 40) t ∧
      Segment e s t (triplerightLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (prevPick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (before a) ∧
      get t 7 = addr (header a) ∧
      get t 8 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by
  let s38 := s
  have h38 : Ready e 38 s38 := h
  have b38 : s38.mem.read8 = s.mem.read8 := rfl

  let ps := (AddWithCarry64 (get s38 8) (get s38 3) false).2
  let s39 := ((put s38 8 (addr ((a.right.toNat+a.right.toNat)+a.right.toNat))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 8) (r 8) (r 3) .LSL 0) s38 = s39 := by
    have z : get s38 8 + (get s38 3) = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by
      rw [g8,g3];exact plusAddr ((a.right.toNat+a.right.toNat)) (a.right.toNat) ((a.right.toNat+a.right.toNat)+a.right.toNat) (by rfl)
    unfold s39 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r38 (k : Nat) (hk : k < 31) (ne : k ≠ 8) : get s39 k = get s38 k := by
    change get (put s38 8 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h39 : Ready e 39 s39 :=
    ⟨forward (s:=(put s38 8 (addr ((a.right.toNat+a.right.toNat)+a.right.toNat))).setPState ps) h38.pc,h38.running,h38.sp,
      fun k l r => (r38 k (by omega) (by omega)).trans (h38.saved k l r),h38.stable⟩
  have p38 := one ha h38 (by decide) (op:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 3) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h38.pc,h38.sp,rfl,rfl⟩)
  have m38 : s39.mem.read8 = s38.mem.read8 := rfl
  have x38 : get s39 8 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by
    change get (put s38 8 _) 8 = _
    apply getPutSame
    decide
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38]
  obtain ⟨s40,h40,p39,m39,r39⟩ := branch ha h39 (by decide) (j:=145) .CS 424
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,g8,g3,addrVal ok,addrVal a.right.toNat_lt,decide_eq_true_eq])
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  exact ⟨_,
    h40,
    (p38.join p39),
    b40,
    (by rw [r39 0, r38 0 (by decide) (by decide), g0]),
    (by rw [r39 1, r38 1 (by decide) (by decide), g1]),
    (by rw [r39 2, r38 2 (by decide) (by decide), g2]),
    (by rw [r39 4, r38 4 (by decide) (by decide), g4]),
    (by rw [r39 5, r38 5 (by decide) (by decide), g5]),
    (by rw [r39 6, r38 6 (by decide) (by decide), g6]),
    (by rw [r39 7, r38 7 (by decide) (by decide), g7]),
    (by rw [r39 8, x38])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
