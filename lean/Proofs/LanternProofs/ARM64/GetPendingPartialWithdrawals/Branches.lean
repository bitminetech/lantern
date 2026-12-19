import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Basic

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals hiding field
open Lantern.Proofs.GetPendingPartialWithdrawals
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


theorem compareStep (ha : admitted e m a) (h : Ready e i s) (hi : i < 170)
    (x y : Nat) (code : inst a i = regOp .SUBS .xzr (r x) (r y)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s x) (~~~get s y) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s x) (~~~get s y) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl (cmpStep _ _ _ _) [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩


theorem cbz (ha : admitted e m a) (h : Ready e i s) (hi : i < 170) {j : Nat}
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

theorem back54 (ha : admitted e m a) (h : Ready e 54 s) : Jumped e s 54 44 := by
  have cpu : e.prog.evalInst (.b (-40)) s = s.setPC (atPC e 44) := by
    change s.setPC (s.pc + (-40)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 44),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back67 (ha : admitted e m a) (h : Ready e 67 s) : Jumped e s 67 57 := by
  have cpu : e.prog.evalInst (.b (-40)) s = s.setPC (atPC e 57) := by
    change s.setPC (s.pc + (-40)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 57),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩

theorem back159 (ha : admitted e m a) (h : Ready e 159 s) : Jumped e s 159 26 := by
  have cpu : e.prog.evalInst (.b (-532)) s = s.setPC (atPC e 26) := by
    change s.setPC (s.pc + (-532)) = _
    rw [h.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨s.setPC (atPC e 26),⟨rfl,h.running,h.sp,h.saved,h.stable⟩,one ha h (by decide) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),rfl,fun _ => rfl⟩


theorem subZero (x y : BitVec 64) :
    (ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = true) = (x.toNat < y.toNat) := by
  simp [ConditionHolds,subC]

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
