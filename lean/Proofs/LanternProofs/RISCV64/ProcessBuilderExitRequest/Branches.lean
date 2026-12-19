import LanternProofs.ProcessBuilderExitRequest.Search
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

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

theorem jump28 (h : Ready e pr 28 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 32) v t ∧ Segment e u s v t [quiet e 28] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 13 0 272 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 300 else 32)}
  have cpu : effect s (br 13 0 272 .BEQ) = t := by
    change (if decide (s.reg 13 = s.reg 0) then {s with pc := s.pc + (272#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode28 pr _ h.board) rt rfl cpu
    h.code (quiet e 28) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump52 (h : Ready e pr 52 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 6 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 72 else 56) v t ∧ Segment e u s v t [quiet e 52] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 6 20 (by decide) hp
  have rt : Retired u s (br 5 6 20 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 20 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 20 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 6 then s.pc + (20#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 72 else 56)}
  have cpu : effect s (br 5 6 20 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode52 pr _ h.board) rt rfl cpu
    h.code (quiet e 52) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump64 (h : Ready e pr 64 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 ≠ s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 36 else 68) v t ∧ Segment e u s v t [quiet e 64] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 17 5 (-28) (by decide) hp
  have rt : Retired u s (br 17 5 (-28) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 (-28) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 (-28) .BNE) := by
      change (if decide (s.reg 17 ≠ s.reg 5) then {s with pc := s.pc + ((-28) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 17 ≠ s.reg 5 then s.pc + ((-28) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 36 else 68)}
  have cpu : effect s (br 17 5 (-28) .BNE) = t := by
    change (if decide (s.reg 17 ≠ s.reg 5) then {s with pc := s.pc + ((-28) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode64 pr _ h.board) rt rfl cpu
    h.code (quiet e 64) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump68 (h : Ready e pr 68 u s) :
    ∃ v t, Ready e pr 88 v t ∧ Segment e u s v t [quiet e 68] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (20)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 88}
  have cpu : effect s (jump (20)) = t := by
    change {s with pc := s.pc + ((20) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode68 pr _ h.board) rt rfl cpu
    h.code (quiet e 68) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump84 (h : Ready e pr 84 u s) :
    ∃ v t, Ready e pr 28 v t ∧ Segment e u s v t [quiet e 84] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-56)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 28}
  have cpu : effect s (jump (-56)) = t := by
    change {s with pc := s.pc + ((-56) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode84 pr _ h.board) rt rfl cpu
    h.code (quiet e 84) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump108 (h : Ready e pr 108 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 6 192 (by decide) hp
  have rt : Retired u s (br 5 6 192 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 192 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 192 .BGEU) := by
      change (if decide ((s.reg 6).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat ≤ (s.reg 5).toNat then s.pc + (192#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 300 else 112)}
  have cpu : effect s (br 5 6 192 .BGEU) = t := by
    change (if decide ((s.reg 6).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump120 (h : Ready e pr 120 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 124) v t ∧ Segment e u s v t [quiet e 120] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 0 180 (by decide) hp
  have rt : Retired u s (br 5 0 180 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 0 180 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 0 180 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (180#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 0 then s.pc + (180#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 300 else 124)}
  have cpu : effect s (br 5 0 180 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (180#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode120 pr _ h.board) rt rfl cpu
    h.code (quiet e 120) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump144 (h : Ready e pr 144 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 6 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 148) v t ∧ Segment e u s v t [quiet e 144] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 6 156 (by decide) hp
  have rt : Retired u s (br 5 6 156 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 156 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 156 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (156#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 6 then s.pc + (156#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 300 else 148)}
  have cpu : effect s (br 5 6 156 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 6) then {s with pc := s.pc + (156#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode144 pr _ h.board) rt rfl cpu
    h.code (quiet e 144) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump156 (h : Ready e pr 156 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 ≠ s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 128 else 160) v t ∧ Segment e u s v t [quiet e 156] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 17 5 (-28) (by decide) hp
  have rt : Retired u s (br 17 5 (-28) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 (-28) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 (-28) .BNE) := by
      change (if decide (s.reg 17 ≠ s.reg 5) then {s with pc := s.pc + ((-28) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 17 ≠ s.reg 5 then s.pc + ((-28) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 128 else 160)}
  have cpu : effect s (br 17 5 (-28) .BNE) = t := by
    change (if decide (s.reg 17 ≠ s.reg 5) then {s with pc := s.pc + ((-28) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode156 pr _ h.board) rt rfl cpu
    h.code (quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump188 (h : Ready e pr 188 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 224 else 192) v t ∧ Segment e u s v t [quiet e 188] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 13 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 224 else 192)}
  have cpu : effect s (br 13 0 36 .BEQ) = t := by
    change (if decide (s.reg 13 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode188 pr _ h.board) rt rfl cpu
    h.code (quiet e 188) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump196 (h : Ready e pr 196 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 200) v t ∧ Segment e u s v t [quiet e 196] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 5 16 (by decide) hp
  have rt : Retired u s (br 16 5 16 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 5 16 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 5 16 .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 5) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 5 then s.pc + (16#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 200)}
  have cpu : effect s (br 16 5 16 .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 5) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode196 pr _ h.board) rt rfl cpu
    h.code (quiet e 196) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump208 (h : Ready e pr 208 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 17).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 312 else 212) v t ∧ Segment e u s v t [quiet e 208] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 17 5 104 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 17 5 104 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 104 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 104 .BLTU) := by
      change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (104#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat < (s.reg 5).toNat then s.pc + (104#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 312 else 212)}
  have cpu : effect s (br 17 5 104 .BLTU) = t := by
    change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (104#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode208 pr _ h.board) rt rfl cpu
    h.code (quiet e 208) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump220 (h : Ready e pr 220 u s) :
    ∃ v t, Ready e pr 188 v t ∧ Segment e u s v t [quiet e 220] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 188}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode220 pr _ h.board) rt rfl cpu
    h.code (quiet e 220) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump244 (h : Ready e pr 244 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 260 else 248) v t ∧ Segment e u s v t [quiet e 244] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 5 16 (by decide) hp
  have rt : Retired u s (br 16 5 16 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 5 16 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 5 16 .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 5) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 5 then s.pc + (16#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 260 else 248)}
  have cpu : effect s (br 16 5 16 .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 5) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode244 pr _ h.board) rt rfl cpu
    h.code (quiet e 244) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump256 (h : Ready e pr 256 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 17).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 312 else 260) v t ∧ Segment e u s v t [quiet e 256] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 17 5 56 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 17 5 56 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 56 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 56 .BLTU) := by
      change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (56#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat < (s.reg 5).toNat then s.pc + (56#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 312 else 260)}
  have cpu : effect s (br 17 5 56 .BLTU) = t := by
    change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (56#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode256 pr _ h.board) rt rfl cpu
    h.code (quiet e 256) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump268 (h : Ready e pr 268 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 240 else 272) v t ∧ Segment e u s v t [quiet e 268] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 0 (-28) (by decide) hp
  have rt : Retired u s (br 13 0 (-28) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 0 (-28) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 0 (-28) .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 0) then {s with pc := s.pc + ((-28) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 0 then s.pc + ((-28) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 240 else 272)}
  have cpu : effect s (br 13 0 (-28) .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 0) then {s with pc := s.pc + ((-28) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode268 pr _ h.board) rt rfl cpu
    h.code (quiet e 268) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump272 (h : Ready e pr 272 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 276) v t ∧ Segment e u s v t [quiet e 272] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 17 0 28 (by decide) hp
  have rt : Retired u s (br 17 0 28 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 0 28 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 0 28 .BNE) := by
      change (if decide (s.reg 17 ≠ s.reg 0) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 17 ≠ s.reg 0 then s.pc + (28#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 300 else 276)}
  have cpu : effect s (br 17 0 28 .BNE) = t := by
    change (if decide (s.reg 17 ≠ s.reg 0) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode272 pr _ h.board) rt rfl cpu
    h.code (quiet e 272) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump292 (h : Ready e pr 292 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 6).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 312 else 296) v t ∧ Segment e u s v t [quiet e 292] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 6 20 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 6 20 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 20 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 20 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 6).toNat then s.pc + (20#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 312 else 296)}
  have cpu : effect s (br 5 6 20 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode292 pr _ h.board) rt rfl cpu
    h.code (quiet e 292) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
