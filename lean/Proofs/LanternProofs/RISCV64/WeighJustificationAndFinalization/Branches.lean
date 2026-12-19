import LanternProofs.JustificationBits
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

theorem jump16 (h : Ready e pr 16 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 20) v t ∧ Segment e u s v t [quiet e 16] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 7 584 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 7 584 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 584 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 584 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (584#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 7).toNat then s.pc + (584#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 20)}
  have cpu : effect s (br 5 7 584 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (584#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode16 pr _ h.board) rt rfl cpu
    h.code (quiet e 16) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump28 (h : Ready e pr 28 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 32) v t ∧ Segment e u s v t [quiet e 28] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 7 572 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 7 572 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 572 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 572 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (572#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 7).toNat then s.pc + (572#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 32)}
  have cpu : effect s (br 5 7 572 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (572#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode28 pr _ h.board) rt rfl cpu
    h.code (quiet e 28) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump44 (h : Ready e pr 44 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 48) v t ∧ Segment e u s v t [quiet e 44] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 11 7 556 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 11 7 556 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 11 7 556 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 11 7 556 .BLTU) := by
      change (if decide ((s.reg 11).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (556#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat < (s.reg 7).toNat then s.pc + (556#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 48)}
  have cpu : effect s (br 11 7 556 .BLTU) = t := by
    change (if decide ((s.reg 11).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (556#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode44 pr _ h.board) rt rfl cpu
    h.code (quiet e 44) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump84 (h : Ready e pr 84 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 11).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 144 else 88) v t ∧ Segment e u s v t [quiet e 84] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 11 60 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 11 60 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 11 60 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 11 60 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 11).toNat then s.pc + (60#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 144 else 88)}
  have cpu : effect s (br 5 11 60 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode84 pr _ h.board) rt rfl cpu
    h.code (quiet e 84) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 100 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 0 8 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 100 else 96)}
  have cpu : effect s (br 12 0 8 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump112 (h : Ready e pr 112 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 28).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 584 else 116) v t ∧ Segment e u s v t [quiet e 112] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 28 472 (by decide) hp
  have rt : Retired u s (br 5 28 472 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 28 472 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 28 472 .BGEU) := by
      change (if decide ((s.reg 28).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (472#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 28).toNat ≤ (s.reg 5).toNat then s.pc + (472#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 584 else 116)}
  have cpu : effect s (br 5 28 472 .BGEU) = t := by
    change (if decide ((s.reg 28).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (472#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode112 pr _ h.board) rt rfl cpu
    h.code (quiet e 112) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump132 (h : Ready e pr 132 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 136) v t ∧ Segment e u s v t [quiet e 132] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 7 468 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 7 468 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 468 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 468 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (468#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 7).toNat then s.pc + (468#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 136)}
  have cpu : effect s (br 5 7 468 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (468#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode132 pr _ h.board) rt rfl cpu
    h.code (quiet e 132) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump160 (h : Ready e pr 160 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 164) v t ∧ Segment e u s v t [quiet e 160] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 7 440 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 7 440 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 440 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 440 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (440#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 7).toNat then s.pc + (440#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 164)}
  have cpu : effect s (br 5 7 440 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (440#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode160 pr _ h.board) rt rfl cpu
    h.code (quiet e 160) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump172 (h : Ready e pr 172 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 176) v t ∧ Segment e u s v t [quiet e 172] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 7 428 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 7 428 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 428 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 428 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (428#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 7).toNat then s.pc + (428#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 176)}
  have cpu : effect s (br 5 7 428 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (428#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode172 pr _ h.board) rt rfl cpu
    h.code (quiet e 172) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump176 (h : Ready e pr 176 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 11).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 180) v t ∧ Segment e u s v t [quiet e 176] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 11 52 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 11 52 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 11 52 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 11 52 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 11).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 228 else 180)}
  have cpu : effect s (br 5 11 52 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 11).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode176 pr _ h.board) rt rfl cpu
    h.code (quiet e 176) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump196 (h : Ready e pr 196 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 28).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 584 else 200) v t ∧ Segment e u s v t [quiet e 196] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 28 388 (by decide) hp
  have rt : Retired u s (br 5 28 388 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 28 388 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 28 388 .BGEU) := by
      change (if decide ((s.reg 28).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (388#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 28).toNat ≤ (s.reg 5).toNat then s.pc + (388#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 584 else 200)}
  have cpu : effect s (br 5 28 388 .BGEU) = t := by
    change (if decide ((s.reg 28).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (388#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode196 pr _ h.board) rt rfl cpu
    h.code (quiet e 196) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump216 (h : Ready e pr 216 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 220) v t ∧ Segment e u s v t [quiet e 216] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 7 384 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 7 384 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 7 384 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 7 384 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (384#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 7).toNat then s.pc + (384#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 220)}
  have cpu : effect s (br 5 7 384 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (384#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode216 pr _ h.board) rt rfl cpu
    h.code (quiet e 216) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump244 (h : Ready e pr 244 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 6 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 276 else 248) v t ∧ Segment e u s v t [quiet e 244] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 6 32 (by decide) hp
  have rt : Retired u s (br 5 6 32 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 32 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 32 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 6 then s.pc + (32#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 276 else 248)}
  have cpu : effect s (br 5 6 32 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode244 pr _ h.board) rt rfl cpu
    h.code (quiet e 244) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump260 (h : Ready e pr 260 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 264) v t ∧ Segment e u s v t [quiet e 260] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 7 340 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 7 340 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 7 340 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 7 340 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (340#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 7).toNat then s.pc + (340#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 264)}
  have cpu : effect s (br 13 7 340 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (340#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode260 pr _ h.board) rt rfl cpu
    h.code (quiet e 260) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump264 (h : Ready e pr 264 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 15 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 276 else 268) v t ∧ Segment e u s v t [quiet e 264] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 15 12 (by decide) hp
  have rt : Retired u s (br 13 15 12 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 15 12 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 15 12 .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 15 then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 276 else 268)}
  have cpu : effect s (br 13 15 12 .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode264 pr _ h.board) rt rfl cpu
    h.code (quiet e 264) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump288 (h : Ready e pr 288 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 6 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 320 else 292) v t ∧ Segment e u s v t [quiet e 288] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 6 32 (by decide) hp
  have rt : Retired u s (br 5 6 32 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 32 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 32 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 6 then s.pc + (32#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 320 else 292)}
  have cpu : effect s (br 5 6 32 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode288 pr _ h.board) rt rfl cpu
    h.code (quiet e 288) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump304 (h : Ready e pr 304 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 308) v t ∧ Segment e u s v t [quiet e 304] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 7 296 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 7 296 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 7 296 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 7 296 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (296#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 7).toNat then s.pc + (296#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 308)}
  have cpu : effect s (br 13 7 296 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (296#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode304 pr _ h.board) rt rfl cpu
    h.code (quiet e 304) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump308 (h : Ready e pr 308 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 15 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 320 else 312) v t ∧ Segment e u s v t [quiet e 308] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 15 12 (by decide) hp
  have rt : Retired u s (br 13 15 12 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 15 12 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 15 12 .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 15 then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 320 else 312)}
  have cpu : effect s (br 13 15 12 .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode308 pr _ h.board) rt rfl cpu
    h.code (quiet e 308) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump332 (h : Ready e pr 332 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 6 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 364 else 336) v t ∧ Segment e u s v t [quiet e 332] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 6 32 (by decide) hp
  have rt : Retired u s (br 5 6 32 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 32 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 32 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 6 then s.pc + (32#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 364 else 336)}
  have cpu : effect s (br 5 6 32 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode332 pr _ h.board) rt rfl cpu
    h.code (quiet e 332) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump348 (h : Ready e pr 348 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 352) v t ∧ Segment e u s v t [quiet e 348] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 7 252 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 7 252 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 7 252 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 7 252 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (252#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 7).toNat then s.pc + (252#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 352)}
  have cpu : effect s (br 13 7 252 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (252#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode348 pr _ h.board) rt rfl cpu
    h.code (quiet e 348) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump352 (h : Ready e pr 352 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 15 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 364 else 356) v t ∧ Segment e u s v t [quiet e 352] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 15 12 (by decide) hp
  have rt : Retired u s (br 13 15 12 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 15 12 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 15 12 .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 15 then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 364 else 356)}
  have cpu : effect s (br 13 15 12 .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode352 pr _ h.board) rt rfl cpu
    h.code (quiet e 352) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump376 (h : Ready e pr 376 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 6 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 380) v t ∧ Segment e u s v t [quiet e 376] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 6 32 (by decide) hp
  have rt : Retired u s (br 5 6 32 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 32 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 32 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 6 then s.pc + (32#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 380)}
  have cpu : effect s (br 5 6 32 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode376 pr _ h.board) rt rfl cpu
    h.code (quiet e 376) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump392 (h : Ready e pr 392 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 600 else 396) v t ∧ Segment e u s v t [quiet e 392] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 7 208 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 7 208 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 7 208 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 7 208 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (208#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 7).toNat then s.pc + (208#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 600 else 396)}
  have cpu : effect s (br 13 7 208 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (208#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode392 pr _ h.board) rt rfl cpu
    h.code (quiet e 392) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump396 (h : Ready e pr 396 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 15 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 400) v t ∧ Segment e u s v t [quiet e 396] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 15 12 (by decide) hp
  have rt : Retired u s (br 13 15 12 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 15 12 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 15 12 .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 15 then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 400)}
  have cpu : effect s (br 13 15 12 .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 15) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode396 pr _ h.board) rt rfl cpu
    h.code (quiet e 396) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump408 (h : Ready e pr 408 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 11 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 452 else 412) v t ∧ Segment e u s v t [quiet e 408] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 11 0 44 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 452 else 412)}
  have cpu : effect s (br 11 0 44 .BEQ) = t := by
    change (if decide (s.reg 11 = s.reg 0) then {s with pc := s.pc + (44#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode408 pr _ h.board) rt rfl cpu
    h.code (quiet e 408) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump496 (h : Ready e pr 496 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 568 else 500) v t ∧ Segment e u s v t [quiet e 496] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 0 72 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 568 else 500)}
  have cpu : effect s (br 12 0 72 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode496 pr _ h.board) rt rfl cpu
    h.code (quiet e 496) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
