import LanternProofs.StoreResizeMemory
import LanternProofs.RISCV64.StoreCopy.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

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

theorem jump12 (h : Ready e pr 12 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat < (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 16) v t ∧ Segment e u s v t [quiet e 12] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 14 17 396 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 14 17 396 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 17 396 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 17 396 .BLTU) := by
      change (if decide ((s.reg 14).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat < (s.reg 17).toNat then s.pc + (396#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 16)}
  have cpu : effect s (br 14 17 396 .BLTU) = t := by
    change (if decide ((s.reg 14).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (396#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode12 pr _ h.board) rt rfl cpu
    h.code (quiet e 12) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump20 (h : Ready e pr 20 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 15).toNat < (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 24) v t ∧ Segment e u s v t [quiet e 20] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 15 17 388 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 15 17 388 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 17 388 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 17 388 .BLTU) := by
      change (if decide ((s.reg 15).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (388#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 15).toNat < (s.reg 17).toNat then s.pc + (388#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 24)}
  have cpu : effect s (br 15 17 388 .BLTU) = t := by
    change (if decide ((s.reg 15).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (388#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode20 pr _ h.board) rt rfl cpu
    h.code (quiet e 20) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump32 (h : Ready e pr 32 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 36) v t ∧ Segment e u s v t [quiet e 32] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 17 0 376 (by decide) hp
  have rt : Retired u s (br 17 0 376 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 0 376 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 0 376 .BNE) := by
      change (if decide (s.reg 17 ≠ s.reg 0) then {s with pc := s.pc + (376#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 17 ≠ s.reg 0 then s.pc + (376#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 36)}
  have cpu : effect s (br 17 0 376 .BNE) = t := by
    change (if decide (s.reg 17 ≠ s.reg 0) then {s with pc := s.pc + (376#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode32 pr _ h.board) rt rfl cpu
    h.code (quiet e 32) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump48 (h : Ready e pr 48 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 52) v t ∧ Segment e u s v t [quiet e 48] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 16 14 360 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 16 14 360 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 14 360 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 14 360 .BLTU) := by
      change (if decide ((s.reg 16).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (360#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat < (s.reg 14).toNat then s.pc + (360#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 52)}
  have cpu : effect s (br 16 14 360 .BLTU) = t := by
    change (if decide ((s.reg 16).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (360#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode48 pr _ h.board) rt rfl cpu
    h.code (quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump56 (h : Ready e pr 56 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 60) v t ∧ Segment e u s v t [quiet e 56] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 16 352 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 16 352 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 16 352 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 16 352 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (352#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 16).toNat then s.pc + (352#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 60)}
  have cpu : effect s (br 13 16 352 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (352#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode56 pr _ h.board) rt rfl cpu
    h.code (quiet e 56) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump68 (h : Ready e pr 68 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 72) v t ∧ Segment e u s v t [quiet e 68] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 15 340 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 15 340 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 15 340 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 15 340 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 15).toNat) then {s with pc := s.pc + (340#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 15).toNat then s.pc + (340#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 72)}
  have cpu : effect s (br 13 15 340 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 15).toNat) then {s with pc := s.pc + (340#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode68 pr _ h.board) rt rfl cpu
    h.code (quiet e 68) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 30).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 144 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 30 52 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 30 52 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 30 52 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 30 52 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 30).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 30).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 144 else 96)}
  have cpu : effect s (br 13 30 52 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 30).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump140 (h : Ready e pr 140 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat ≤ (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 96 else 144) v t ∧ Segment e u s v t [quiet e 140] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 13 30 (-44) (by decide) hp
  have rt : Retired u s (br 13 30 (-44) .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 30 (-44) .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 30 (-44) .BGEU) := by
      change (if decide ((s.reg 30).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat ≤ (s.reg 13).toNat then s.pc + ((-44) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 96 else 144)}
  have cpu : effect s (br 13 30 (-44) .BGEU) = t := by
    change (if decide ((s.reg 30).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode140 pr _ h.board) rt rfl cpu
    h.code (quiet e 140) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump144 (h : Ready e pr 144 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 172 else 148) v t ∧ Segment e u s v t [quiet e 144] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 13 0 28 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 172 else 148)}
  have cpu : effect s (br 13 0 28 .BEQ) = t := by
    change (if decide (s.reg 13 = s.reg 0) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode144 pr _ h.board) rt rfl cpu
    h.code (quiet e 144) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump168 (h : Ready e pr 168 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 148 else 172) v t ∧ Segment e u s v t [quiet e 168] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 0 (-20) (by decide) hp
  have rt : Retired u s (br 13 0 (-20) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 0 (-20) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 0 (-20) .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 0) then {s with pc := s.pc + ((-20) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 0 then s.pc + ((-20) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 148 else 172)}
  have cpu : effect s (br 13 0 (-20) .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 0) then {s with pc := s.pc + ((-20) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode168 pr _ h.board) rt rfl cpu
    h.code (quiet e 168) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump208 (h : Ready e pr 208 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 30).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 260 else 212) v t ∧ Segment e u s v t [quiet e 208] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 30 52 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 30 52 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 30 52 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 30 52 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 30).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 30).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 260 else 212)}
  have cpu : effect s (br 13 30 52 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 30).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode208 pr _ h.board) rt rfl cpu
    h.code (quiet e 208) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump256 (h : Ready e pr 256 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat ≤ (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 260) v t ∧ Segment e u s v t [quiet e 256] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 13 30 (-44) (by decide) hp
  have rt : Retired u s (br 13 30 (-44) .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 30 (-44) .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 30 (-44) .BGEU) := by
      change (if decide ((s.reg 30).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat ≤ (s.reg 13).toNat then s.pc + ((-44) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 260)}
  have cpu : effect s (br 13 30 (-44) .BGEU) = t := by
    change (if decide ((s.reg 30).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode256 pr _ h.board) rt rfl cpu
    h.code (quiet e 256) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump260 (h : Ready e pr 260 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 288 else 264) v t ∧ Segment e u s v t [quiet e 260] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 13 0 28 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 288 else 264)}
  have cpu : effect s (br 13 0 28 .BEQ) = t := by
    change (if decide (s.reg 13 = s.reg 0) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode260 pr _ h.board) rt rfl cpu
    h.code (quiet e 260) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump284 (h : Ready e pr 284 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 13 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 264 else 288) v t ∧ Segment e u s v t [quiet e 284] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 13 0 (-20) (by decide) hp
  have rt : Retired u s (br 13 0 (-20) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 0 (-20) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 0 (-20) .BNE) := by
      change (if decide (s.reg 13 ≠ s.reg 0) then {s with pc := s.pc + ((-20) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 13 ≠ s.reg 0 then s.pc + ((-20) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 264 else 288)}
  have cpu : effect s (br 13 0 (-20) .BNE) = t := by
    change (if decide (s.reg 13 ≠ s.reg 0) then {s with pc := s.pc + ((-20) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode284 pr _ h.board) rt rfl cpu
    h.code (quiet e 284) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump312 (h : Ready e pr 312 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 30).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 364 else 316) v t ∧ Segment e u s v t [quiet e 312] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 30 52 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 30 52 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 30 52 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 30 52 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 30).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 30).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 364 else 316)}
  have cpu : effect s (br 13 30 52 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 30).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode312 pr _ h.board) rt rfl cpu
    h.code (quiet e 312) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump360 (h : Ready e pr 360 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat ≤ (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 316 else 364) v t ∧ Segment e u s v t [quiet e 360] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 13 30 (-44) (by decide) hp
  have rt : Retired u s (br 13 30 (-44) .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 30 (-44) .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 30 (-44) .BGEU) := by
      change (if decide ((s.reg 30).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat ≤ (s.reg 13).toNat then s.pc + ((-44) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 316 else 364)}
  have cpu : effect s (br 13 30 (-44) .BGEU) = t := by
    change (if decide ((s.reg 30).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode360 pr _ h.board) rt rfl cpu
    h.code (quiet e 360) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump364 (h : Ready e pr 364 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 15 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 400 else 368) v t ∧ Segment e u s v t [quiet e 364] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 15 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 400 else 368)}
  have cpu : effect s (br 15 0 36 .BEQ) = t := by
    change (if decide (s.reg 15 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode364 pr _ h.board) rt rfl cpu
    h.code (quiet e 364) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump396 (h : Ready e pr 396 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 15 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 372 else 400) v t ∧ Segment e u s v t [quiet e 396] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 15 0 (-24) (by decide) hp
  have rt : Retired u s (br 15 0 (-24) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 0 (-24) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 0 (-24) .BNE) := by
      change (if decide (s.reg 15 ≠ s.reg 0) then {s with pc := s.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 15 ≠ s.reg 0 then s.pc + ((-24) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 372 else 400)}
  have cpu : effect s (br 15 0 (-24) .BNE) = t := by
    change (if decide (s.reg 15 ≠ s.reg 0) then {s with pc := s.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode396 pr _ h.board) rt rfl cpu
    h.code (quiet e 396) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.StoreCopy
