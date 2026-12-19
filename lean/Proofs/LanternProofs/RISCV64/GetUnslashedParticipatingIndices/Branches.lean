import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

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

theorem jump28 (h : Ready e pr 28 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 220 else 32) v t ∧ Segment e u s v t [quiet e 28] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 7 5 192 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 7 5 192 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 5 192 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 5 192 .BLTU) := by
      change (if decide ((s.reg 7).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat < (s.reg 5).toNat then s.pc + (192#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 220 else 32)}
  have cpu : effect s (br 7 5 192 .BLTU) = t := by
    change (if decide ((s.reg 7).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode28 pr _ h.board) rt rfl cpu
    h.code (quiet e 28) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump44 (h : Ready e pr 44 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 220 else 48) v t ∧ Segment e u s v t [quiet e 44] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 7 5 176 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 7 5 176 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 5 176 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 5 176 .BLTU) := by
      change (if decide ((s.reg 7).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat < (s.reg 5).toNat then s.pc + (176#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 220 else 48)}
  have cpu : effect s (br 7 5 176 .BLTU) = t := by
    change (if decide ((s.reg 7).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode44 pr _ h.board) rt rfl cpu
    h.code (quiet e 44) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump76 (h : Ready e pr 76 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 100 else 80) v t ∧ Segment e u s v t [quiet e 76] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 5 24 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 100 else 80)}
  have cpu : effect s (br 12 5 24 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 5) then {s with pc := s.pc + (24#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode76 pr _ h.board) rt rfl cpu
    h.code (quiet e 76) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump80 (h : Ready e pr 80 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 84) v t ∧ Segment e u s v t [quiet e 80] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 148 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 228 else 84)}
  have cpu : effect s (br 5 0 148 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (148#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode80 pr _ h.board) rt rfl cpu
    h.code (quiet e 80) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump88 (h : Ready e pr 88 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 ≠ s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 92) v t ∧ Segment e u s v t [quiet e 88] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 12 5 140 (by decide) hp
  have rt : Retired u s (br 12 5 140 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 5 140 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 5 140 .BNE) := by
      change (if decide (s.reg 12 ≠ s.reg 5) then {s with pc := s.pc + (140#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 ≠ s.reg 5 then s.pc + (140#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 228 else 92)}
  have cpu : effect s (br 12 5 140 .BNE) = t := by
    change (if decide (s.reg 12 ≠ s.reg 5) then {s with pc := s.pc + (140#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode88 pr _ h.board) rt rfl cpu
    h.code (quiet e 88) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump96 (h : Ready e pr 96 u s) :
    ∃ v t, Ready e pr 104 v t ∧ Segment e u s v t [quiet e 96] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (8)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 104}
  have cpu : effect s (jump (8)) = t := by
    change {s with pc := s.pc + ((8) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode96 pr _ h.board) rt rfl cpu
    h.code (quiet e 96) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump132 (h : Ready e pr 132 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 15).toNat ≤ (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 208 else 136) v t ∧ Segment e u s v t [quiet e 132] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 16 15 76 (by decide) hp
  have rt : Retired u s (br 16 15 76 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 15 76 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 15 76 .BGEU) := by
      change (if decide ((s.reg 15).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (76#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 15).toNat ≤ (s.reg 16).toNat then s.pc + (76#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 208 else 136)}
  have cpu : effect s (br 16 15 76 .BGEU) = t := by
    change (if decide ((s.reg 15).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (76#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode132 pr _ h.board) rt rfl cpu
    h.code (quiet e 132) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump140 (h : Ready e pr 140 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 12).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 144) v t ∧ Segment e u s v t [quiet e 140] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 12 5 52 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 12 5 52 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 5 52 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 5 52 .BLTU) := by
      change (if decide ((s.reg 12).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 12).toNat < (s.reg 5).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 192 else 144)}
  have cpu : effect s (br 12 5 52 .BLTU) = t := by
    change (if decide ((s.reg 12).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode140 pr _ h.board) rt rfl cpu
    h.code (quiet e 140) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump148 (h : Ready e pr 148 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 12).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 152) v t ∧ Segment e u s v t [quiet e 148] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 12 5 44 (by decide) hp
  have rt : Retired u s (br 12 5 44 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 5 44 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 5 44 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (44#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 12).toNat then s.pc + (44#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 192 else 152)}
  have cpu : effect s (br 12 5 44 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (44#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode148 pr _ h.board) rt rfl cpu
    h.code (quiet e 148) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump156 (h : Ready e pr 156 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 160) v t ∧ Segment e u s v t [quiet e 156] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 0 36 (by decide) hp
  have rt : Retired u s (br 5 0 36 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 0 36 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 0 36 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 0 then s.pc + (36#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 192 else 160)}
  have cpu : effect s (br 5 0 36 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode156 pr _ h.board) rt rfl cpu
    h.code (quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump172 (h : Ready e pr 172 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 176) v t ∧ Segment e u s v t [quiet e 172] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 20 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 192 else 176)}
  have cpu : effect s (br 5 0 20 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode172 pr _ h.board) rt rfl cpu
    h.code (quiet e 172) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump204 (h : Ready e pr 204 u s) :
    ∃ v t, Ready e pr 132 v t ∧ Segment e u s v t [quiet e 204] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-72)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 132}
  have cpu : effect s (jump (-72)) = t := by
    change {s with pc := s.pc + ((-72) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode204 pr _ h.board) rt rfl cpu
    h.code (quiet e 204) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
