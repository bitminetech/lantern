import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

theorem jump20 (h : Ready e pr 20 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 416 else 24) v t ∧ Segment e u s v t [quiet e 20] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 0 396 (by decide) hp
  have rt : Retired u s (br 16 0 396 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 0 396 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 0 396 .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 0 then s.pc + (396#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 416 else 24)}
  have cpu : effect s (br 16 0 396 .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode20 pr _ h.board) rt rfl cpu
    h.code (quiet e 20) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump40 (h : Ready e pr 40 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 416 else 44) v t ∧ Segment e u s v t [quiet e 40] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 16 376 (by decide) hp
  have rt : Retired u s (br 15 16 376 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 16 376 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 16 376 .BGEU) := by
      change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (376#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat ≤ (s.reg 15).toNat then s.pc + (376#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 416 else 44)}
  have cpu : effect s (br 15 16 376 .BGEU) = t := by
    change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (376#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode40 pr _ h.board) rt rfl cpu
    h.code (quiet e 40) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump68 (h : Ready e pr 68 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 416 else 72) v t ∧ Segment e u s v t [quiet e 68] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 16 348 (by decide) hp
  have rt : Retired u s (br 15 16 348 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 16 348 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 16 348 .BGEU) := by
      change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (348#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat ≤ (s.reg 15).toNat then s.pc + (348#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 416 else 72)}
  have cpu : effect s (br 15 16 348 .BGEU) = t := by
    change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (348#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode68 pr _ h.board) rt rfl cpu
    h.code (quiet e 68) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump80 (h : Ready e pr 80 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 188 else 84) v t ∧ Segment e u s v t [quiet e 80] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 108 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 188 else 84)}
  have cpu : effect s (br 16 0 108 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (108#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode80 pr _ h.board) rt rfl cpu
    h.code (quiet e 80) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 416 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 16 324 (by decide) hp
  have rt : Retired u s (br 15 16 324 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 16 324 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 16 324 .BGEU) := by
      change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (324#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat ≤ (s.reg 15).toNat then s.pc + (324#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 416 else 96)}
  have cpu : effect s (br 15 16 324 .BGEU) = t := by
    change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (324#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump104 (h : Ready e pr 104 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 416 else 108) v t ∧ Segment e u s v t [quiet e 104] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 16 312 (by decide) hp
  have rt : Retired u s (br 15 16 312 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 16 312 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 16 312 .BGEU) := by
      change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (312#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat ≤ (s.reg 15).toNat then s.pc + (312#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 416 else 108)}
  have cpu : effect s (br 15 16 312 .BGEU) = t := by
    change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (312#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode104 pr _ h.board) rt rfl cpu
    h.code (quiet e 104) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump132 (h : Ready e pr 132 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 416 else 136) v t ∧ Segment e u s v t [quiet e 132] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 16 284 (by decide) hp
  have rt : Retired u s (br 15 16 284 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 16 284 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 16 284 .BGEU) := by
      change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (284#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat ≤ (s.reg 15).toNat then s.pc + (284#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 416 else 136)}
  have cpu : effect s (br 15 16 284 .BGEU) = t := by
    change (if decide ((s.reg 16).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (284#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode132 pr _ h.board) rt rfl cpu
    h.code (quiet e 132) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
