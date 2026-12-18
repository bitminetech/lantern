import LanternProofs.ARM64.ConsolidationUpdate.Steps

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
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


variable {j : Nat}

def Jumped (e : Env) (s : State) (i j : Nat) :=
  ∃ t, Ready e j t ∧ Segment e s t [ev e i] ∧ t.mem = s.mem ∧ ∀ d, get t d = get s d

theorem branch (ha : admitted e m a) (h : Ready e i s) (hi : i < 49)
    (cc : CondCode) (o : BitVec 64) (dest : atPC e i + o = atPC e j)
    (code : inst e a i = .bCond cc o) (flag : Prop) [Decidable flag]
    (test : ConditionHolds cc s.pstate = true ↔ flag) :
    Jumped e s i (if flag then j else i+1) := by
  let t := s.setPC (atPC e (if flag then j else i+1))
  have cpu : e.prog.evalInst (.bCond cc o) s = t := by
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc+o) else s.advancePC) = _
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),ite_eq_left yes,h.pc,dest]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes]
      exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem compareStep (ha : admitted e m a) (h : Ready e i s) (hi : i < 49)
    (x y : Nat) (code : inst e a i = cmp x y) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s x) (~~~get s y) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s x) (~~~get s y) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl (cmpStep _ _ _ _) [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem checkSmall (ha : admitted e m a) (h : Ready e 8 s) :
    ∃ t, Ready e 9 t ∧ Segment e s t [ev e 8] ∧
      (t.pstate.z = true ↔ (get s 0).toNat = Status.BUFFER_TOO_SMALL) ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let op := Instr.addSubImm .W64 .SUBS .xzr (r 0) 1 false
  let v := s.setPState (AddWithCarry64 (get s 0) (~~~1#64) true).2
  have cpu : e.prog.evalInst op s = v.advancePC := by
    simp [op,v,Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  refine ⟨v.advancePC,⟨forward (s:=v) h.pc,h.running,h.sp,h.saved,h.stable⟩,
    one ha h (by decide) (op:=op) rfl rfl rfl cpu [] ?_,?_,rfl,fun _ => rfl⟩
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  · change (AddWithCarry64 (get s 0) (~~~1#64) true).2.z = true ↔ (get s 0).toNat = 1
    rw [subZ,beq_iff_eq]
    bv_omega

theorem branch11 (ha : admitted e m a) (h : Ready e 11 s) (flag : Prop) [Decidable flag]
    (test : get s 0 ≠ 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 44 else 12) t ∧ Segment e s t [ev e 11] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 44 else 12))
  have cpu : e.prog.evalInst (.cbz .W64 true (r 0) 132) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 true (r 0) 132) s =
        (if !(get s 0 == 0#64) then s.setPC (s.pc+132#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : (!(get s 0 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 true (r 0) 132) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem branch27 (ha : admitted e m a) (h : Ready e 27 s) (flag : Prop) [Decidable flag]
    (test : get s 2 = 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 44 else 28) t ∧ Segment e s t [ev e 27] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 44 else 28))
  have cpu : e.prog.evalInst (.cbz .W64 false (r 2) 68) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 false (r 2) 68) s =
        (if (get s 2 == 0#64) then s.setPC (s.pc+68#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : ((get s 2 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 false (r 2) 68) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem branch36 (ha : admitted e m a) (h : Ready e 36 s) (flag : Prop) [Decidable flag]
    (test : get s 12 ≠ 0#64 ↔ flag) :
    ∃ t, Ready e (if flag then 44 else 37) t ∧ Segment e s t [ev e 36] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let t := s.setPC (atPC e (if flag then 44 else 37))
  have cpu : e.prog.evalInst (.cbz .W64 true (r 12) 32) s = t := by
    have eval : e.prog.evalInst (.cbz .W64 true (r 12) 32) s =
        (if !(get s 12 == 0#64) then s.setPC (s.pc+32#64) else s.advancePC) := by
      simp [Program.evalInst,execInstWithSvc,State.readReg]
    rw [eval]
    have iff : (!(get s 12 == 0#64)) = true ↔ flag := by simpa using test
    by_cases yes : flag
    · rw [ite_eq_left (iff.mpr yes),h.pc,atPC,BitVec.add_assoc]
      unfold t;rw [ite_eq_left yes];rfl
    · rw [ite_eq_right (mt iff.mp yes)]
      unfold t;rw [ite_eq_right yes];exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.sp,h.saved,h.stable⟩,
    one ha h (by decide) (op := .cbz .W64 true (r 12) 32) rfl rfl rfl cpu [] ?_,rfl,fun _ => rfl⟩
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩


end Lantern.Proofs.ARM64.ConsolidationUpdate
