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

def previouslimitLog (e : Env) (_a : Args) : List Event := [
    ev e 29,
    ev e 30,
    ev e 31]


theorem runPreviousLimit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (previous a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr (firstSlot a (previous a))) :
    ∃ t, Ready e (if 2^64 ≤ firstSlot a (previous a)+history a then 145 else 32) t ∧
      Segment e s t (previouslimitLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (previous a) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (shifted a) ∧
      get t 7 = addr (header a) := by
  let s29 := s
  have h29 : Ready e 29 s29 := h
  have b29 : s29.mem.read8 = s.mem.read8 := rfl
  have cpu29 : e.prog.evalInst (movZ 9 (if a.preset = .mainnet then 8192 else 64)) s29 = (put s29 9 (addr (history a))).advancePC := by
    rw [movZStep];unfold history;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := register ha h29 (by decide)
    (op:=movZ 9 (if a.preset = .mainnet then 8192 else 64)) rfl rfl rfl 9 (by decide) _ cpu29 [] (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29]

  let ps := (AddWithCarry64 (get s30 8) (get s30 9) false).2
  let s31 := ((put s30 8 (addr (firstSlot a (previous a)+history a))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 8) (r 8) (r 9) .LSL 0) s30 = s31 := by
    have z : get s30 8 + (get s30 9) = addr (firstSlot a (previous a)+history a) := by
      rw [r29 8 (by decide) (by decide),g8,x29];exact plusAddr (firstSlot a (previous a)) (history a) (firstSlot a (previous a)+history a) (by rfl)
    unfold s31 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r30 (k : Nat) (hk : k < 31) (ne : k ≠ 8) : get s31 k = get s30 k := by
    change get (put s30 8 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h31 : Ready e 31 s31 :=
    ⟨forward (s:=(put s30 8 (addr (firstSlot a (previous a)+history a))).setPState ps) h30.pc,h30.running,h30.sp,
      fun k l r => (r30 k (by omega) (by omega)).trans (h30.saved k l r),h30.stable⟩
  have p30 := one ha h30 (by decide) (op:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 9) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  have m30 : s31.mem.read8 = s30.mem.read8 := rfl
  have x30 : get s31 8 = addr (firstSlot a (previous a)+history a) := by
    change get (put s30 8 _) 8 = _
    apply getPutSame
    decide
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  obtain ⟨s32,h32,p31,m31,r31⟩ := branch ha h31 (by decide) (j:=145) .CS 456
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ firstSlot a (previous a)+history a)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,r29 8 (by decide) (by decide),g8,x29,addrVal (firstLt (a:=a) (Nat.le_refl _) (Nat.sub_le _ 1)),addrVal (show history a < 2^64 by have := params a;omega),decide_eq_true_eq])
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  exact ⟨_,
    h32,
    ((p29.join p30).join p31),
    b32,
    (by rw [r31 0, r30 0 (by decide) (by decide), r29 0 (by decide) (by decide), g0]),
    (by rw [r31 1, r30 1 (by decide) (by decide), r29 1 (by decide) (by decide), g1]),
    (by rw [r31 2, r30 2 (by decide) (by decide), r29 2 (by decide) (by decide), g2]),
    (by rw [r31 3, r30 3 (by decide) (by decide), r29 3 (by decide) (by decide), g3]),
    (by rw [r31 4, r30 4 (by decide) (by decide), r29 4 (by decide) (by decide), g4]),
    (by rw [r31 5, r30 5 (by decide) (by decide), r29 5 (by decide) (by decide), g5]),
    (by rw [r31 6, r30 6 (by decide) (by decide), r29 6 (by decide) (by decide), g6]),
    (by rw [r31 7, r30 7 (by decide) (by decide), r29 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
