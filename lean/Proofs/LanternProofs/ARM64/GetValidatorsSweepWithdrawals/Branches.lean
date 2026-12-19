import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Basic

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals hiding field
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


theorem compareStep (ha : admitted e m a) (h : Ready e i s) (hi : i < 175)
    (x y : Nat) (code : inst a i = regOp .SUBS .xzr (r x) (r y)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s x) (~~~get s y) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s x) (~~~get s y) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl (cmpStep _ _ _ _) [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩


theorem cbz (ha : admitted e m a) (h : Ready e i s) (hi : i < 175) {j : Nat}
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

theorem back50 (ha : admitted e m a) (h : Ready e 50 s) : Jumped e s 50 40 := by
  have cpu : e.prog.evalInst (.b (-40)) s = s.setPC (atPC e 40) := by
    change s.setPC (s.pc + (-40)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 40),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back63 (ha : admitted e m a) (h : Ready e 63 s) : Jumped e s 63 53 := by
  have cpu : e.prog.evalInst (.b (-40)) s = s.setPC (atPC e 53) := by
    change s.setPC (s.pc + (-40)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 53),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back85 (ha : admitted e m a) (h : Ready e 85 s) : Jumped e s 85 99 := by
  have cpu : e.prog.evalInst (.b (56)) s = s.setPC (atPC e 99) := by
    change s.setPC (s.pc + (56)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 99),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back164 (ha : admitted e m a) (h : Ready e 164 s) : Jumped e s 164 25 := by
  have cpu : e.prog.evalInst (.b (-556)) s = s.setPC (atPC e 25) := by
    change s.setPC (s.pc + (-556)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 25),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩


theorem subZero (x y : BitVec 64) :
    (ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = true) = (x.toNat < y.toNat) := by
  simp [ConditionHolds,subC]

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
