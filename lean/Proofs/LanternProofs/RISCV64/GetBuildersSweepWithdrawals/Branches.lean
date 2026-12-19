import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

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
    ∃ v t, Ready e pr (if flag then 532 else 12) v t ∧ Segment e u s v t [quiet e 8] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 31 524 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 31 524 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 31 524 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 31 524 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 31).toNat) then {s with pc := s.pc + (524#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 31).toNat then s.pc + (524#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 532 else 12)}
  have cpu : effect s (br 5 31 524 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 31).toNat) then {s with pc := s.pc + (524#13).signExtend 64} else cpuAdvance s 4) = _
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
    ∃ v t, Ready e pr (if flag then 540 else 24) v t ∧ Segment e u s v t [quiet e 20] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 31 28 520 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 31 28 520 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 31 28 520 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 31 28 520 .BLTU) := by
      change (if decide ((s.reg 31).toNat < (s.reg 28).toNat) then {s with pc := s.pc + (520#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 31).toNat < (s.reg 28).toNat then s.pc + (520#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 540 else 24)}
  have cpu : effect s (br 31 28 520 .BLTU) = t := by
    change (if decide ((s.reg 31).toNat < (s.reg 28).toNat) then {s with pc := s.pc + (520#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode20 pr _ h.board) rt rfl cpu
    h.code (quiet e 20) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 29).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 524 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 29 432 (by decide) hp
  have rt : Retired u s (br 5 29 432 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 29 432 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 29 432 .BGEU) := by
      change (if decide ((s.reg 29).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (432#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 29).toNat ≤ (s.reg 5).toNat then s.pc + (432#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 524 else 96)}
  have cpu : effect s (br 5 29 432 .BGEU) = t := by
    change (if decide ((s.reg 29).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (432#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump96 (h : Ready e pr 96 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 524 else 100) v t ∧ Segment e u s v t [quiet e 96] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 7 428 (by decide) hp
  have rt : Retired u s (br 5 7 428 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 428 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 428 .BGEU) := by
      change (if decide ((s.reg 7).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (428#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat ≤ (s.reg 5).toNat then s.pc + (428#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 524 else 100)}
  have cpu : effect s (br 5 7 428 .BGEU) = t := by
    change (if decide ((s.reg 7).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (428#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode96 pr _ h.board) rt rfl cpu
    h.code (quiet e 96) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump108 (h : Ready e pr 108 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 31).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 524 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 31 416 (by decide) hp
  have rt : Retired u s (br 5 31 416 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 31 416 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 31 416 .BGEU) := by
      change (if decide ((s.reg 31).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (416#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 31).toNat ≤ (s.reg 5).toNat then s.pc + (416#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 524 else 112)}
  have cpu : effect s (br 5 31 416 .BGEU) = t := by
    change (if decide ((s.reg 31).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (416#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump112 (h : Ready e pr 112 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 548 else 116) v t ∧ Segment e u s v t [quiet e 112] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 7 436 (by decide) hp
  have rt : Retired u s (br 15 7 436 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 7 436 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 7 436 .BGEU) := by
      change (if decide ((s.reg 7).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (436#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat ≤ (s.reg 15).toNat then s.pc + (436#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 548 else 116)}
  have cpu : effect s (br 15 7 436 .BGEU) = t := by
    change (if decide ((s.reg 7).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (436#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode112 pr _ h.board) rt rfl cpu
    h.code (quiet e 112) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump140 (h : Ready e pr 140 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 144) v t ∧ Segment e u s v t [quiet e 140] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 176 else 144)}
  have cpu : effect s (br 16 0 36 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode140 pr _ h.board) rt rfl cpu
    h.code (quiet e 140) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump148 (h : Ready e pr 148 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 17 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 164 else 152) v t ∧ Segment e u s v t [quiet e 148] ∧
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
  let t := {s with pc := start e + addr (if flag then 164 else 152)}
  have cpu : effect s (br 5 17 16 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode148 pr _ h.board) rt rfl cpu
    h.code (quiet e 148) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump160 (h : Ready e pr 160 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 556 else 164) v t ∧ Segment e u s v t [quiet e 160] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 11 5 396 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 11 5 396 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 5 396 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 5 396 .BLTU) := by
      change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat < (s.reg 5).toNat then s.pc + (396#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 556 else 164)}
  have cpu : effect s (br 11 5 396 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode160 pr _ h.board) rt rfl cpu
    h.code (quiet e 160) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump172 (h : Ready e pr 172 u s) :
    ∃ v t, Ready e pr 140 v t ∧ Segment e u s v t [quiet e 172] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 140}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode172 pr _ h.board) rt rfl cpu
    h.code (quiet e 172) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump184 (h : Ready e pr 184 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 220 else 188) v t ∧ Segment e u s v t [quiet e 184] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 220 else 188)}
  have cpu : effect s (br 16 0 36 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode184 pr _ h.board) rt rfl cpu
    h.code (quiet e 184) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump192 (h : Ready e pr 192 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 17 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 208 else 196) v t ∧ Segment e u s v t [quiet e 192] ∧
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
  let t := {s with pc := start e + addr (if flag then 208 else 196)}
  have cpu : effect s (br 5 17 16 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode192 pr _ h.board) rt rfl cpu
    h.code (quiet e 192) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump204 (h : Ready e pr 204 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 556 else 208) v t ∧ Segment e u s v t [quiet e 204] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 11 5 352 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 11 5 352 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 5 352 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 5 352 .BLTU) := by
      change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (352#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat < (s.reg 5).toNat then s.pc + (352#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 556 else 208)}
  have cpu : effect s (br 11 5 352 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (352#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode204 pr _ h.board) rt rfl cpu
    h.code (quiet e 204) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump216 (h : Ready e pr 216 u s) :
    ∃ v t, Ready e pr 184 v t ∧ Segment e u s v t [quiet e 216] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 184}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode216 pr _ h.board) rt rfl cpu
    h.code (quiet e 216) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump248 (h : Ready e pr 248 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 496 else 252) v t ∧ Segment e u s v t [quiet e 248] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 30 5 248 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 30 5 248 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 30 5 248 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 30 5 248 .BLTU) := by
      change (if decide ((s.reg 30).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (248#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat < (s.reg 5).toNat then s.pc + (248#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 496 else 252)}
  have cpu : effect s (br 30 5 248 .BLTU) = t := by
    change (if decide ((s.reg 30).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (248#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode248 pr _ h.board) rt rfl cpu
    h.code (quiet e 248) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump256 (h : Ready e pr 256 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 11).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 496 else 260) v t ∧ Segment e u s v t [quiet e 256] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 11 5 240 (by decide) hp
  have rt : Retired u s (br 11 5 240 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 5 240 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 5 240 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 11).toNat) then {s with pc := s.pc + (240#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 11).toNat then s.pc + (240#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 496 else 260)}
  have cpu : effect s (br 11 5 240 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 11).toNat) then {s with pc := s.pc + (240#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode256 pr _ h.board) rt rfl cpu
    h.code (quiet e 256) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump292 (h : Ready e pr 292 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 556 else 296) v t ∧ Segment e u s v t [quiet e 292] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 264 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 556 else 296)}
  have cpu : effect s (br 5 0 264 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (264#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode292 pr _ h.board) rt rfl cpu
    h.code (quiet e 292) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump500 (h : Ready e pr 500 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 15).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 508 else 504) v t ∧ Segment e u s v t [quiet e 500] ∧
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
  let t := {s with pc := start e + addr (if flag then 508 else 504)}
  have cpu : effect s (br 15 7 8 .BLTU) = t := by
    change (if decide ((s.reg 15).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode500 pr _ h.board) rt rfl cpu
    h.code (quiet e 500) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump520 (h : Ready e pr 520 u s) :
    ∃ v t, Ready e pr 88 v t ∧ Segment e u s v t [quiet e 520] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-432)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 88}
  have cpu : effect s (jump (-432)) = t := by
    change {s with pc := s.pc + ((-432) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode520 pr _ h.board) rt rfl cpu
    h.code (quiet e 520) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
