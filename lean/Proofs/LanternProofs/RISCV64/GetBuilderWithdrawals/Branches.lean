import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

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
    (test : (s.reg 12).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 184 else 12) v t ∧ Segment e u s v t [quiet e 8] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 12 14 176 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 12 14 176 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 14 176 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 14 176 .BLTU) := by
      change (if decide ((s.reg 12).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 12).toNat < (s.reg 14).toNat then s.pc + (176#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 184 else 12)}
  have cpu : effect s (br 12 14 176 .BLTU) = t := by
    change (if decide ((s.reg 12).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode8 pr _ h.board) rt rfl cpu
    h.code (quiet e 8) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump32 (h : Ready e pr 32 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 12).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 40 else 36) v t ∧ Segment e u s v t [quiet e 32] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 12 14 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 12 14 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 14 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 14 8 .BLTU) := by
      change (if decide ((s.reg 12).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 12).toNat < (s.reg 14).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 40 else 36)}
  have cpu : effect s (br 12 14 8 .BLTU) = t := by
    change (if decide ((s.reg 12).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode32 pr _ h.board) rt rfl cpu
    h.code (quiet e 32) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump52 (h : Ready e pr 52 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat < (s.reg 12).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 56) v t ∧ Segment e u s v t [quiet e 52] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 14 12 140 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 14 12 140 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 12 140 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 12 140 .BLTU) := by
      change (if decide ((s.reg 14).toNat < (s.reg 12).toNat) then {s with pc := s.pc + (140#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat < (s.reg 12).toNat then s.pc + (140#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 192 else 56)}
  have cpu : effect s (br 14 12 140 .BLTU) = t := by
    change (if decide ((s.reg 14).toNat < (s.reg 12).toNat) then {s with pc := s.pc + (140#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode52 pr _ h.board) rt rfl cpu
    h.code (quiet e 52) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump104 (h : Ready e pr 104 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 108) v t ∧ Segment e u s v t [quiet e 104] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 0 72 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 176 else 108)}
  have cpu : effect s (br 12 0 72 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode104 pr _ h.board) rt rfl cpu
    h.code (quiet e 104) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump172 (h : Ready e pr 172 u s) :
    ∃ v t, Ready e pr 104 v t ∧ Segment e u s v t [quiet e 172] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-68)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 104}
  have cpu : effect s (jump (-68)) = t := by
    change {s with pc := s.pc + ((-68) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode172 pr _ h.board) rt rfl cpu
    h.code (quiet e 172) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
