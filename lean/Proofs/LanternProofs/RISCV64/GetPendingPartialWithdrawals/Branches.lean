import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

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
    ∃ v t, Ready e pr (if flag then 596 else 12) v t ∧ Segment e u s v t [quiet e 8] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 31 588 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 31 588 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 31 588 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 31 588 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 31).toNat) then {s with pc := s.pc + (588#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 31).toNat then s.pc + (588#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 596 else 12)}
  have cpu : effect s (br 5 31 588 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 31).toNat) then {s with pc := s.pc + (588#13).signExtend 64} else cpuAdvance s 4) = _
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
    ∃ v t, Ready e pr (if flag then 604 else 24) v t ∧ Segment e u s v t [quiet e 20] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 31 28 584 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 31 28 584 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 31 28 584 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 31 28 584 .BLTU) := by
      change (if decide ((s.reg 31).toNat < (s.reg 28).toNat) then {s with pc := s.pc + (584#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 31).toNat < (s.reg 28).toNat then s.pc + (584#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 604 else 24)}
  have cpu : effect s (br 31 28 584 .BLTU) = t := by
    change (if decide ((s.reg 31).toNat < (s.reg 28).toNat) then {s with pc := s.pc + (584#13).signExtend 64} else cpuAdvance s 4) = _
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
    ∃ v t, Ready e pr (if flag then 588 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 29 480 (by decide) hp
  have rt : Retired u s (br 5 29 480 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 29 480 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 29 480 .BGEU) := by
      change (if decide ((s.reg 29).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (480#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 29).toNat ≤ (s.reg 5).toNat then s.pc + (480#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 588 else 112)}
  have cpu : effect s (br 5 29 480 .BGEU) = t := by
    change (if decide ((s.reg 29).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (480#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump120 (h : Ready e pr 120 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 588 else 124) v t ∧ Segment e u s v t [quiet e 120] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 16 468 (by decide) hp
  have rt : Retired u s (br 5 16 468 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 16 468 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 16 468 .BGEU) := by
      change (if decide ((s.reg 16).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (468#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat ≤ (s.reg 5).toNat then s.pc + (468#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 588 else 124)}
  have cpu : effect s (br 5 16 468 .BGEU) = t := by
    change (if decide ((s.reg 16).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (468#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode120 pr _ h.board) rt rfl cpu
    h.code (quiet e 120) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump128 (h : Ready e pr 128 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 31).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 588 else 132) v t ∧ Segment e u s v t [quiet e 128] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 31 460 (by decide) hp
  have rt : Retired u s (br 5 31 460 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 31 460 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 31 460 .BGEU) := by
      change (if decide ((s.reg 31).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (460#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 31).toNat ≤ (s.reg 5).toNat then s.pc + (460#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 588 else 132)}
  have cpu : effect s (br 5 31 460 .BGEU) = t := by
    change (if decide ((s.reg 31).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (460#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode128 pr _ h.board) rt rfl cpu
    h.code (quiet e 128) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump136 (h : Ready e pr 136 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 588 else 140) v t ∧ Segment e u s v t [quiet e 136] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 30 5 452 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 30 5 452 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 30 5 452 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 30 5 452 .BLTU) := by
      change (if decide ((s.reg 30).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (452#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat < (s.reg 5).toNat then s.pc + (452#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 588 else 140)}
  have cpu : effect s (br 30 5 452 .BLTU) = t := by
    change (if decide ((s.reg 30).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (452#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode136 pr _ h.board) rt rfl cpu
    h.code (quiet e 136) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump144 (h : Ready e pr 144 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat ≤ (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 612 else 148) v t ∧ Segment e u s v t [quiet e 144] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 17 7 468 (by decide) hp
  have rt : Retired u s (br 17 7 468 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 7 468 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 7 468 .BGEU) := by
      change (if decide ((s.reg 7).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (468#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat ≤ (s.reg 17).toNat then s.pc + (468#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 612 else 148)}
  have cpu : effect s (br 17 7 468 .BGEU) = t := by
    change (if decide ((s.reg 7).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (468#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode144 pr _ h.board) rt rfl cpu
    h.code (quiet e 144) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump160 (h : Ready e pr 160 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 196 else 164) v t ∧ Segment e u s v t [quiet e 160] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 196 else 164)}
  have cpu : effect s (br 16 0 36 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode160 pr _ h.board) rt rfl cpu
    h.code (quiet e 160) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump168 (h : Ready e pr 168 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 17 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 184 else 172) v t ∧ Segment e u s v t [quiet e 168] ∧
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
  let t := {s with pc := start e + addr (if flag then 184 else 172)}
  have cpu : effect s (br 5 17 16 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode168 pr _ h.board) rt rfl cpu
    h.code (quiet e 168) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump180 (h : Ready e pr 180 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 620 else 184) v t ∧ Segment e u s v t [quiet e 180] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 11 5 440 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 11 5 440 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 5 440 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 5 440 .BLTU) := by
      change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (440#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat < (s.reg 5).toNat then s.pc + (440#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 620 else 184)}
  have cpu : effect s (br 11 5 440 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (440#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode180 pr _ h.board) rt rfl cpu
    h.code (quiet e 180) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump192 (h : Ready e pr 192 u s) :
    ∃ v t, Ready e pr 160 v t ∧ Segment e u s v t [quiet e 192] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 160}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode192 pr _ h.board) rt rfl cpu
    h.code (quiet e 192) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump204 (h : Ready e pr 204 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 240 else 208) v t ∧ Segment e u s v t [quiet e 204] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 16 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 240 else 208)}
  have cpu : effect s (br 16 0 36 .BEQ) = t := by
    change (if decide (s.reg 16 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode204 pr _ h.board) rt rfl cpu
    h.code (quiet e 204) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump212 (h : Ready e pr 212 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 17 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 216) v t ∧ Segment e u s v t [quiet e 212] ∧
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
  let t := {s with pc := start e + addr (if flag then 228 else 216)}
  have cpu : effect s (br 5 17 16 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 17) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode212 pr _ h.board) rt rfl cpu
    h.code (quiet e 212) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump224 (h : Ready e pr 224 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 620 else 228) v t ∧ Segment e u s v t [quiet e 224] ∧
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
  let t := {s with pc := start e + addr (if flag then 620 else 228)}
  have cpu : effect s (br 11 5 396 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode224 pr _ h.board) rt rfl cpu
    h.code (quiet e 224) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump236 (h : Ready e pr 236 u s) :
    ∃ v t, Ready e pr 204 v t ∧ Segment e u s v t [quiet e 236] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 204}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode236 pr _ h.board) rt rfl cpu
    h.code (quiet e 236) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump260 (h : Ready e pr 260 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 11).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 620 else 264) v t ∧ Segment e u s v t [quiet e 260] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 11 360 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 11 360 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 11 360 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 11 360 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (360#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 11).toNat then s.pc + (360#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 620 else 264)}
  have cpu : effect s (br 5 11 360 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (360#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode260 pr _ h.board) rt rfl cpu
    h.code (quiet e 260) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump292 (h : Ready e pr 292 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 16 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 568 else 296) v t ∧ Segment e u s v t [quiet e 292] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 16 276 (by decide) hp
  have rt : Retired u s (br 5 16 276 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 16 276 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 16 276 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 16) then {s with pc := s.pc + (276#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 16 then s.pc + (276#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 568 else 296)}
  have cpu : effect s (br 5 16 276 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 16) then {s with pc := s.pc + (276#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode292 pr _ h.board) rt rfl cpu
    h.code (quiet e 292) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump312 (h : Ready e pr 312 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 568 else 316) v t ∧ Segment e u s v t [quiet e 312] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 16 256 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 16 256 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 16 256 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 16 256 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (256#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 16).toNat then s.pc + (256#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 568 else 316)}
  have cpu : effect s (br 5 16 256 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (256#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode312 pr _ h.board) rt rfl cpu
    h.code (quiet e 312) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump316 (h : Ready e pr 316 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat ≤ (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 568 else 320) v t ∧ Segment e u s v t [quiet e 316] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 16 11 252 (by decide) hp
  have rt : Retired u s (br 16 11 252 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 11 252 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 11 252 .BGEU) := by
      change (if decide ((s.reg 11).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (252#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat ≤ (s.reg 16).toNat then s.pc + (252#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 568 else 320)}
  have cpu : effect s (br 16 11 252 .BGEU) = t := by
    change (if decide ((s.reg 11).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (252#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode316 pr _ h.board) rt rfl cpu
    h.code (quiet e 316) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump328 (h : Ready e pr 328 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 336 else 332) v t ∧ Segment e u s v t [quiet e 328] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 11 8 (by decide) hp
  have rt : Retired u s (br 5 11 8 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 11 8 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 11 8 .BGEU) := by
      change (if decide ((s.reg 11).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat ≤ (s.reg 5).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 336 else 332)}
  have cpu : effect s (br 5 11 8 .BGEU) = t := by
    change (if decide ((s.reg 11).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode328 pr _ h.board) rt rfl cpu
    h.code (quiet e 328) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump364 (h : Ready e pr 364 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 620 else 368) v t ∧ Segment e u s v t [quiet e 364] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 256 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 620 else 368)}
  have cpu : effect s (br 5 0 256 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (256#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode364 pr _ h.board) rt rfl cpu
    h.code (quiet e 364) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump584 (h : Ready e pr 584 u s) :
    ∃ v t, Ready e pr 104 v t ∧ Segment e u s v t [quiet e 584] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-480)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 104}
  have cpu : effect s (jump (-480)) = t := by
    change {s with pc := s.pc + ((-480) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode584 pr _ h.board) rt rfl cpu
    h.code (quiet e 584) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
