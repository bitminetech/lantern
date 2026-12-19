import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

theorem jump8 (h : Ready e pr 8 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 31).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 620 else 12) v t ∧ Segment e u s v t [quiet e 8] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 31 612 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 31 612 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 31 612 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 31 612 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 31).toNat) then {s with pc := s.pc + (612#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 31).toNat then s.pc + (612#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 620 else 12)}
  have cpu : effect s (br 5 31 612 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 31).toNat) then {s with pc := s.pc + (612#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode8 pr _ h.board) rt rfl cpu
    h.code (quiet e 8) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump20 (h : Ready e pr 20 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 31).toNat < (s.reg 28).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 628 else 24) v t ∧ Segment e u s v t [quiet e 20] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 31 28 608 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 31 28 608 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 31 28 608 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 31 28 608 .BLTU) := by
      change (if decide ((s.reg 31).toNat < (s.reg 28).toNat) then {s with pc := s.pc + (608#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 31).toNat < (s.reg 28).toNat then s.pc + (608#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 628 else 24)}
  have cpu : effect s (br 31 28 608 .BLTU) = t := by
    change (if decide ((s.reg 31).toNat < (s.reg 28).toNat) then {s with pc := s.pc + (608#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode20 pr _ h.board) rt rfl cpu
    h.code (quiet e 20) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump108 (h : Ready e pr 108 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 29).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 612 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 29 504 (by decide) hp
  have rt : Retired u s (br 5 29 504 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 29 504 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 29 504 .BGEU) := by
      change (if decide ((s.reg 29).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (504#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 29).toNat ≤ (s.reg 5).toNat then s.pc + (504#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 612 else 112)}
  have cpu : effect s (br 5 29 504 .BGEU) = t := by
    change (if decide ((s.reg 29).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (504#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump112 (h : Ready e pr 112 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 612 else 116) v t ∧ Segment e u s v t [quiet e 112] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 7 500 (by decide) hp
  have rt : Retired u s (br 5 7 500 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 500 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 500 .BGEU) := by
      change (if decide ((s.reg 7).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (500#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat ≤ (s.reg 5).toNat then s.pc + (500#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 612 else 116)}
  have cpu : effect s (br 5 7 500 .BGEU) = t := by
    change (if decide ((s.reg 7).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (500#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode112 pr _ h.board) rt rfl cpu
    h.code (quiet e 112) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump124 (h : Ready e pr 124 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 31).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 612 else 128) v t ∧ Segment e u s v t [quiet e 124] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 31 488 (by decide) hp
  have rt : Retired u s (br 5 31 488 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 31 488 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 31 488 .BGEU) := by
      change (if decide ((s.reg 31).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (488#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 31).toNat ≤ (s.reg 5).toNat then s.pc + (488#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 612 else 128)}
  have cpu : effect s (br 5 31 488 .BGEU) = t := by
    change (if decide ((s.reg 31).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (488#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode124 pr _ h.board) rt rfl cpu
    h.code (quiet e 124) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump128 (h : Ready e pr 128 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 636 else 132) v t ∧ Segment e u s v t [quiet e 128] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 7 508 (by decide) hp
  have rt : Retired u s (br 15 7 508 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 7 508 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 7 508 .BGEU) := by
      change (if decide ((s.reg 7).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (508#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat ≤ (s.reg 15).toNat then s.pc + (508#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 636 else 132)}
  have cpu : effect s (br 15 7 508 .BGEU) = t := by
    change (if decide ((s.reg 7).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (508#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode128 pr _ h.board) rt rfl cpu
    h.code (quiet e 128) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump148 (h : Ready e pr 148 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 184 else 152) v t ∧ Segment e u s v t [quiet e 148] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 184 else 152)}
  have cpu : effect s (br 16 0 36 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode148 pr _ h.board) rt rfl cpu
    h.code (quiet e 148) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump156 (h : Ready e pr 156 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 17 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 172 else 160) v t ∧ Segment e u s v t [quiet e 156] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 17 16 (by decide) hp
  have rt : Retired u s (br 5 17 16 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 17 16 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 17 16 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 17 then s.pc + (16#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 172 else 160)}
  have cpu : effect s (br 5 17 16 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode156 pr _ h.board) rt rfl cpu
    h.code (quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump168 (h : Ready e pr 168 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 644 else 172) v t ∧ Segment e u s v t [quiet e 168] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 11 5 476 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 11 5 476 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 5 476 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 5 476 .BLTU) := by
      change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (476#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat < (s.reg 5).toNat then s.pc + (476#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 644 else 172)}
  have cpu : effect s (br 11 5 476 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (476#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode168 pr _ h.board) rt rfl cpu
    h.code (quiet e 168) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump180 (h : Ready e pr 180 u s) :
    ∃ v t, Ready e pr 148 v t ∧ Segment e u s v t [quiet e 180] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 148}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode180 pr _ h.board) rt rfl cpu
    h.code (quiet e 180) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump192 (h : Ready e pr 192 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 196) v t ∧ Segment e u s v t [quiet e 192] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 228 else 196)}
  have cpu : effect s (br 16 0 36 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode192 pr _ h.board) rt rfl cpu
    h.code (quiet e 192) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump200 (h : Ready e pr 200 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 17 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 216 else 204) v t ∧ Segment e u s v t [quiet e 200] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 17 16 (by decide) hp
  have rt : Retired u s (br 5 17 16 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 17 16 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 17 16 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 17 then s.pc + (16#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 216 else 204)}
  have cpu : effect s (br 5 17 16 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode200 pr _ h.board) rt rfl cpu
    h.code (quiet e 200) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump212 (h : Ready e pr 212 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 644 else 216) v t ∧ Segment e u s v t [quiet e 212] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 11 5 432 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 11 5 432 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 5 432 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 5 432 .BLTU) := by
      change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (432#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat < (s.reg 5).toNat then s.pc + (432#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 644 else 216)}
  have cpu : effect s (br 11 5 432 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (432#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode212 pr _ h.board) rt rfl cpu
    h.code (quiet e 212) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump224 (h : Ready e pr 224 u s) :
    ∃ v t, Ready e pr 192 v t ∧ Segment e u s v t [quiet e 224] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 192}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode224 pr _ h.board) rt rfl cpu
    h.code (quiet e 224) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump248 (h : Ready e pr 248 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 11).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 644 else 252) v t ∧ Segment e u s v t [quiet e 248] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 11 396 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 11 396 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 11 396 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 11 396 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 11).toNat then s.pc + (396#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 644 else 252)}
  have cpu : effect s (br 5 11 396 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode248 pr _ h.board) rt rfl cpu
    h.code (quiet e 248) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump280 (h : Ready e pr 280 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 16 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 292 else 284) v t ∧ Segment e u s v t [quiet e 280] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 16 12 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 292 else 284)}
  have cpu : effect s (br 5 16 12 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 16) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode280 pr _ h.board) rt rfl cpu
    h.code (quiet e 280) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump288 (h : Ready e pr 288 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 16 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 584 else 292) v t ∧ Segment e u s v t [quiet e 288] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 16 296 (by decide) hp
  have rt : Retired u s (br 5 16 296 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 16 296 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 16 296 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 16) then {s with pc := s.pc + (296#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 16 then s.pc + (296#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 584 else 292)}
  have cpu : effect s (br 5 16 296 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 16) then {s with pc := s.pc + (296#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode288 pr _ h.board) rt rfl cpu
    h.code (quiet e 288) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump296 (h : Ready e pr 296 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 308 else 300) v t ∧ Segment e u s v t [quiet e 296] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 30 5 12 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 30 5 12 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 30 5 12 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 30 5 12 .BLTU) := by
      change (if decide ((s.reg 30).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat < (s.reg 5).toNat then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 308 else 300)}
  have cpu : effect s (br 30 5 12 .BLTU) = t := by
    change (if decide ((s.reg 30).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode296 pr _ h.board) rt rfl cpu
    h.code (quiet e 296) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump300 (h : Ready e pr 300 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 11 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 584 else 304) v t ∧ Segment e u s v t [quiet e 300] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 11 0 284 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 584 else 304)}
  have cpu : effect s (br 11 0 284 .BEQ) = t := by
    change (if decide (s.reg 11 = s.reg 0) then {s with pc := s.pc + (284#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode300 pr _ h.board) rt rfl cpu
    h.code (quiet e 300) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump304 (h : Ready e pr 304 u s) :
    ∃ v t, Ready e pr 352 v t ∧ Segment e u s v t [quiet e 304] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (48)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 352}
  have cpu : effect s (jump (48)) = t := by
    change {s with pc := s.pc + ((48) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode304 pr _ h.board) rt rfl cpu
    h.code (quiet e 304) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump328 (h : Ready e pr 328 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 336 else 332) v t ∧ Segment e u s v t [quiet e 328] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 8 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 336 else 332)}
  have cpu : effect s (br 5 0 8 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode328 pr _ h.board) rt rfl cpu
    h.code (quiet e 328) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump340 (h : Ready e pr 340 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 584 else 344) v t ∧ Segment e u s v t [quiet e 340] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 5 244 (by decide) hp
  have rt : Retired u s (br 16 5 244 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 5 244 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 5 244 .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 5) then {s with pc := s.pc + (244#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 5 then s.pc + (244#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 584 else 344)}
  have cpu : effect s (br 16 5 244 .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 5) then {s with pc := s.pc + (244#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode340 pr _ h.board) rt rfl cpu
    h.code (quiet e 340) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump344 (h : Ready e pr 344 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat ≤ (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 584 else 348) v t ∧ Segment e u s v t [quiet e 344] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 16 11 240 (by decide) hp
  have rt : Retired u s (br 16 11 240 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 11 240 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 11 240 .BGEU) := by
      change (if decide ((s.reg 11).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (240#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat ≤ (s.reg 16).toNat then s.pc + (240#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 584 else 348)}
  have cpu : effect s (br 16 11 240 .BGEU) = t := by
    change (if decide ((s.reg 11).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (240#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode344 pr _ h.board) rt rfl cpu
    h.code (quiet e 344) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump380 (h : Ready e pr 380 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 644 else 384) v t ∧ Segment e u s v t [quiet e 380] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 264 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 644 else 384)}
  have cpu : effect s (br 5 0 264 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (264#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode380 pr _ h.board) rt rfl cpu
    h.code (quiet e 380) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump588 (h : Ready e pr 588 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 15).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 596 else 592) v t ∧ Segment e u s v t [quiet e 588] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 15 7 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 15 7 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 7 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 7 8 .BLTU) := by
      change (if decide ((s.reg 15).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 15).toNat < (s.reg 7).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 596 else 592)}
  have cpu : effect s (br 15 7 8 .BLTU) = t := by
    change (if decide ((s.reg 15).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode588 pr _ h.board) rt rfl cpu
    h.code (quiet e 588) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump608 (h : Ready e pr 608 u s) :
    ∃ v t, Ready e pr 104 v t ∧ Segment e u s v t [quiet e 608] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-504)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 104}
  have cpu : effect s (jump (-504)) = t := by
    change {s with pc := s.pc + ((-504) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode608 pr _ h.board) rt rfl cpu
    h.code (quiet e 608) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
