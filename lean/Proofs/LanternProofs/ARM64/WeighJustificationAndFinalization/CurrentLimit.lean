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

def currentlimitLog (e : Env) (_a : Args) : List Event := [
    ev e 48,
    ev e 49,
    ev e 50]


theorem runCurrentLimit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (current a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr (firstSlot a (current a))) :
    ∃ t, Ready e (if 2^64 ≤ firstSlot a (current a)+history a then 145 else 51) t ∧
      Segment e s t (currentlimitLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (current a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (before a) ∧
      get t 7 = addr (header a) := by
  let s48 := s
  have h48 : Ready e 48 s48 := h
  have b48 : s48.mem.read8 = s.mem.read8 := rfl
  have cpu48 : e.prog.evalInst (movZ 9 (if a.preset = .mainnet then 8192 else 64)) s48 = (put s48 9 (addr (history a))).advancePC := by
    rw [movZStep];unfold history;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := register ha h48 (by decide)
    (op:=movZ 9 (if a.preset = .mainnet then 8192 else 64)) rfl rfl rfl 9 (by decide) _ cpu48 [] (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48]

  let ps := (AddWithCarry64 (get s49 8) (get s49 9) false).2
  let s50 := ((put s49 8 (addr (firstSlot a (current a)+history a))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 8) (r 8) (r 9) .LSL 0) s49 = s50 := by
    have z : get s49 8 + (get s49 9) = addr (firstSlot a (current a)+history a) := by
      rw [r48 8 (by decide) (by decide),g8,x48];exact plusAddr (firstSlot a (current a)) (history a) (firstSlot a (current a)+history a) (by rfl)
    unfold s50 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r49 (k : Nat) (hk : k < 31) (ne : k ≠ 8) : get s50 k = get s49 k := by
    change get (put s49 8 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h50 : Ready e 50 s50 :=
    ⟨forward (s:=(put s49 8 (addr (firstSlot a (current a)+history a))).setPState ps) h49.pc,h49.running,h49.sp,
      fun k l r => (r49 k (by omega) (by omega)).trans (h49.saved k l r),h49.stable⟩
  have p49 := one ha h49 (by decide) (op:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 9) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have m49 : s50.mem.read8 = s49.mem.read8 := rfl
  have x49 : get s50 8 = addr (firstSlot a (current a)+history a) := by
    change get (put s49 8 _) 8 = _
    apply getPutSame
    decide
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  obtain ⟨s51,h51,p50,m50,r50⟩ := branch ha h50 (by decide) (j:=145) .CS 380
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ firstSlot a (current a)+history a)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,r48 8 (by decide) (by decide),g8,x48,addrVal (firstLt (a:=a) (Nat.sub_le _ 1) (Nat.le_refl _)),addrVal (show history a < 2^64 by have := params a;omega),decide_eq_true_eq])
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50];exact b50
  exact ⟨_,
    h51,
    ((p48.join p49).join p50),
    b51,
    (by rw [r50 0, r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), g0]),
    (by rw [r50 2, r49 2 (by decide) (by decide), r48 2 (by decide) (by decide), g2]),
    (by rw [r50 4, r49 4 (by decide) (by decide), r48 4 (by decide) (by decide), g4]),
    (by rw [r50 5, r49 5 (by decide) (by decide), r48 5 (by decide) (by decide), g5]),
    (by rw [r50 6, r49 6 (by decide) (by decide), r48 6 (by decide) (by decide), g6]),
    (by rw [r50 7, r49 7 (by decide) (by decide), r48 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
