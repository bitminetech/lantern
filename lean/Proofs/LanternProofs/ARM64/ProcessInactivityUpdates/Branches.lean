import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Basic

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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



variable {idx : Nat}

theorem compareStep (ha : admitted e m a) (h : Ready e i s) (hi : i < 84)
    (x y : Nat) (code : inst a i = regOp .SUBS .xzr (r x) (r y)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s x) (~~~get s y) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s x) (~~~get s y) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl (cmpStep _ _ _ _) [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩


theorem cbz (ha : admitted e m a) (h : Ready e i s) (hi : i < 84) {j : Nat}
    (d : Nat) (o : BitVec 64) (dest : atPC e i + o = atPC e j)
    (code : inst a i = .cbz .W64 false (r d) o) (flag : Prop) [Decidable flag]
    (test : get s d = 0 ↔ flag) :
    Jumped e s i (if flag then j else i+1) := by
  let t := s.setPC (atPC e (if flag then j else i+1))
  have cpu : e.prog.evalInst (.cbz .W64 false (r d) o) s = t := by
    change (if get s d == 0 then s.setPC (s.pc+o) else s.advancePC) = _
    simp only [beq_iff_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,dest]
    · simp only [t,yes,ite_false];exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back23 (ha : admitted e m a) (h : Ready e 23 s) : Jumped e s 23 29 := by
  have cpu : e.prog.evalInst (.b (24)) s = s.setPC (atPC e 29) := by
    change s.setPC (s.pc + (24)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 29),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back50 (ha : admitted e m a) (h : Ready e 50 s) : Jumped e s 50 63 := by
  have cpu : e.prog.evalInst (.b (52)) s = s.setPC (atPC e 63) := by
    change s.setPC (s.pc + (52)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 63),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back62 (ha : admitted e m a) (h : Ready e 62 s) : Jumped e s 62 64 := by
  have cpu : e.prog.evalInst (.b (8)) s = s.setPC (atPC e 64) := by
    change s.setPC (s.pc + (8)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 64),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back67 (ha : admitted e m a) (h : Ready e 67 s) : Jumped e s 67 69 := by
  have cpu : e.prog.evalInst (.b (8)) s = s.setPC (atPC e 69) := by
    change s.setPC (s.pc + (8)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 69),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back74 (ha : admitted e m a) (h : Ready e 74 s) : Jumped e s 74 35 := by
  have cpu : e.prog.evalInst (.b (-156)) s = s.setPC (atPC e 35) := by
    change s.setPC (s.pc + (-156)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 35),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩


theorem subZero (x y : BitVec 64) :
    (ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = true) = (x.toNat < y.toNat) := by
  simp [ConditionHolds,subC]
theorem cbnz (ha : admitted e m a) (h : Ready e i s) (hi : i < 84) {j : Nat}
    (d : Nat) (o : BitVec 64) (dest : atPC e i + o = atPC e j)
    (code : inst a i = .cbz .W64 true (r d) o) (flag : Prop) [Decidable flag]
    (test : get s d ≠ 0 ↔ flag) :
    Jumped e s i (if flag then j else i+1) := by
  let t := s.setPC (atPC e (if flag then j else i+1))
  have cpu : e.prog.evalInst (.cbz .W64 true (r d) o) s = t := by
    change (if !(get s d == 0) then s.setPC (s.pc+o) else s.advancePC) = _
    have yes0 : (!(get s d == 0)) = true ↔ flag := by simp [← test]
    simp only [yes0]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,dest]
    · simp only [t,yes,ite_false];exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩


end Lantern.Proofs.ARM64.ProcessInactivityUpdates
