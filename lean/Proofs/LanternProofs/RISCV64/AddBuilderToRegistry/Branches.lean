import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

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

theorem jump32 (h : Ready e pr 32 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 6 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 64 else 36) v t ∧ Segment e u s v t [quiet e 32] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 6 0 32 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 64 else 36)}
  have cpu : effect s (br 6 0 32 .BEQ) = t := by
    change (if decide (s.reg 6 = s.reg 0) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode32 pr _ h.board) rt rfl cpu
    h.code (quiet e 32) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump40 (h : Ready e pr 40 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat < (s.reg 7).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 52 else 44) v t ∧ Segment e u s v t [quiet e 40] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 16 7 12 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 16 7 12 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 7 12 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 7 12 .BLTU) := by
      change (if decide ((s.reg 16).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat < (s.reg 7).toNat then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 52 else 44)}
  have cpu : effect s (br 16 7 12 .BLTU) = t := by
    change (if decide ((s.reg 16).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode40 pr _ h.board) rt rfl cpu
    h.code (quiet e 40) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump48 (h : Ready e pr 48 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 7 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 108 else 52) v t ∧ Segment e u s v t [quiet e 48] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 7 0 60 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 108 else 52)}
  have cpu : effect s (br 7 0 60 .BEQ) = t := by
    change (if decide (s.reg 7 = s.reg 0) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode48 pr _ h.board) rt rfl cpu
    h.code (quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump60 (h : Ready e pr 60 u s) :
    ∃ v t, Ready e pr 32 v t ∧ Segment e u s v t [quiet e 60] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-28)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 32}
  have cpu : effect s (jump (-28)) = t := by
    change {s with pc := s.pc + ((-28) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode60 pr _ h.board) rt rfl cpu
    h.code (quiet e 60) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat < (s.reg 6).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 364 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 7 6 272 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 7 6 272 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 6 272 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 6 272 .BLTU) := by
      change (if decide ((s.reg 7).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (272#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat < (s.reg 6).toNat then s.pc + (272#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 364 else 96)}
  have cpu : effect s (br 7 6 272 .BLTU) = t := by
    change (if decide ((s.reg 7).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (272#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.AddBuilderToRegistry
