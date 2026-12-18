import LanternProofs.RISCV64.ShuffledIndex.Enter
import LanternProofs.RISCV64.ShuffledIndex.Decode2
import LanternProofs.RISCV64.ShuffledIndex.Decode3
import LanternProofs.RISCV64.ShuffledIndex.Decode4
import LanternProofs.RISCV64.ShuffledIndex.Decode5
import LanternProofs.RISCV64.ShuffledIndex.Decode7

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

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


theorem jump60 (h : Ready e pr 60 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 18).toNat ≤ (s.reg 9).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 336 else 64) v t ∧ Segment e u s v t [quiet e 60] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 9 18 276 (by decide) hp
  have rt : Retired u s (br 9 18 276 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 9 18 276 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 9 18 276 .BGEU) := by
      change (if decide ((s.reg 18).toNat ≤ (s.reg 9).toNat) then {s with pc := s.pc + (276#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 18).toNat ≤ (s.reg 9).toNat then s.pc + (276#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 336 else 64)}
  have cpu : effect s (br 9 18 276 .BGEU) = t := by
    change (if decide ((s.reg 18).toNat ≤ (s.reg 9).toNat) then {s with pc := s.pc + (276#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode60 pr _ h.board) rt rfl cpu
    h.code (quiet e 60) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump72 (h : Ready e pr 72 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 336 else 76) v t ∧ Segment e u s v t [quiet e 72] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 0 264 (by decide) hp
  have rt : Retired u s (br 5 0 264 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 0 264 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 0 264 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (264#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 0 then s.pc + (264#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 336 else 76)}
  have cpu : effect s (br 5 0 264 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (264#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode72 pr _ h.board) rt rfl cpu
    h.code (quiet e 72) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump120 (h : Ready e pr 120 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 19).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 276 else 124) v t ∧ Segment e u s v t [quiet e 120] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 19 5 156 (by decide) hp
  have rt : Retired u s (br 19 5 156 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 19 5 156 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 19 5 156 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 19).toNat) then {s with pc := s.pc + (156#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 19).toNat then s.pc + (156#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 276 else 124)}
  have cpu : effect s (br 19 5 156 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 19).toNat) then {s with pc := s.pc + (156#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode120 pr _ h.board) rt rfl cpu
    h.code (quiet e 120) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump172 (h : Ready e pr 172 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 20).toNat < (s.reg 18).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 180 else 176) v t ∧ Segment e u s v t [quiet e 172] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 20 18 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 20 18 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 20 18 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 20 18 8 .BLTU) := by
      change (if decide ((s.reg 20).toNat < (s.reg 18).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 20).toNat < (s.reg 18).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 180 else 176)}
  have cpu : effect s (br 20 18 8 .BLTU) = t := by
    change (if decide ((s.reg 20).toNat < (s.reg 18).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode172 pr _ h.board) rt rfl cpu
    h.code (quiet e 172) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump184 (h : Ready e pr 184 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 20).toNat < (s.reg 9).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 188) v t ∧ Segment e u s v t [quiet e 184] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 20 9 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 20 9 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 20 9 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 20 9 8 .BLTU) := by
      change (if decide ((s.reg 20).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 20).toNat < (s.reg 9).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 192 else 188)}
  have cpu : effect s (br 20 9 8 .BLTU) = t := by
    change (if decide ((s.reg 20).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode184 pr _ h.board) rt rfl cpu
    h.code (quiet e 184) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump260 (h : Ready e pr 260 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 268 else 264) v t ∧ Segment e u s v t [quiet e 260] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 5 0 8 (by decide) hp
  have rt : Retired u s (br 5 0 8 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 0 8 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 0 8 .BEQ) := by
      change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 = s.reg 0 then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 268 else 264)}
  have cpu : effect s (br 5 0 8 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode260 pr _ h.board) rt rfl cpu
    h.code (quiet e 260) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

end Lantern.Proofs.RISCV64.ShuffledIndex
