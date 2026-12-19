import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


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
    (test : (s.reg 17).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 392 else 32) v t ∧ Segment e u s v t [quiet e 28] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 17 5 364 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 17 5 364 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 364 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 364 .BLTU) := by
      change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (364#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat < (s.reg 5).toNat then s.pc + (364#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 392 else 32)}
  have cpu : effect s (br 17 5 364 .BLTU) = t := by
    change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (364#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode28 pr _ h.board) rt rfl cpu
    h.code (quiet e 28) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump52 (h : Ready e pr 52 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 14 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 100 else 56) v t ∧ Segment e u s v t [quiet e 52] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 14 0 48 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 100 else 56)}
  have cpu : effect s (br 14 0 48 .BEQ) = t := by
    change (if decide (s.reg 14 = s.reg 0) then {s with pc := s.pc + (48#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode52 pr _ h.board) rt rfl cpu
    h.code (quiet e 52) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump60 (h : Ready e pr 60 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 12).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 88 else 64) v t ∧ Segment e u s v t [quiet e 60] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 12 5 28 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 12 5 28 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 5 28 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 5 28 .BLTU) := by
      change (if decide ((s.reg 12).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 12).toNat < (s.reg 5).toNat then s.pc + (28#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 88 else 64)}
  have cpu : effect s (br 12 5 28 .BLTU) = t := by
    change (if decide ((s.reg 12).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode60 pr _ h.board) rt rfl cpu
    h.code (quiet e 60) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump68 (h : Ready e pr 68 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 12).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 88 else 72) v t ∧ Segment e u s v t [quiet e 68] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 12 5 20 (by decide) hp
  have rt : Retired u s (br 12 5 20 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 5 20 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 5 20 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 12).toNat then s.pc + (20#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 88 else 72)}
  have cpu : effect s (br 12 5 20 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode68 pr _ h.board) rt rfl cpu
    h.code (quiet e 68) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump80 (h : Ready e pr 80 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat < (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 376 else 84) v t ∧ Segment e u s v t [quiet e 80] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 17 296 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 6 17 296 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 17 296 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 17 296 .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (296#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 17).toNat then s.pc + (296#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 376 else 84)}
  have cpu : effect s (br 6 17 296 .BLTU) = t := by
    change (if decide ((s.reg 6).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (296#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode80 pr _ h.board) rt rfl cpu
    h.code (quiet e 80) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump96 (h : Ready e pr 96 u s) :
    ∃ v t, Ready e pr 52 v t ∧ Segment e u s v t [quiet e 96] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-44)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 52}
  have cpu : effect s (jump (-44)) = t := by
    change {s with pc := s.pc + ((-44) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode96 pr _ h.board) rt rfl cpu
    h.code (quiet e 96) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump108 (h : Ready e pr 108 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 116 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 17 5 8 (by decide) hp
  have rt : Retired u s (br 17 5 8 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 8 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 8 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 17).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 116 else 112)}
  have cpu : effect s (br 17 5 8 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump148 (h : Ready e pr 148 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 376 else 152) v t ∧ Segment e u s v t [quiet e 148] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 5 228 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 6 5 228 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 5 228 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 5 228 .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (228#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 5).toNat then s.pc + (228#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 376 else 152)}
  have cpu : effect s (br 6 5 228 .BLTU) = t := by
    change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (228#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode148 pr _ h.board) rt rfl cpu
    h.code (quiet e 148) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump164 (h : Ready e pr 164 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 14 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 140 else 168) v t ∧ Segment e u s v t [quiet e 164] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 14 0 (-24) (by decide) hp
  have rt : Retired u s (br 14 0 (-24) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 0 (-24) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 0 (-24) .BNE) := by
      change (if decide (s.reg 14 ≠ s.reg 0) then {s with pc := s.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 14 ≠ s.reg 0 then s.pc + ((-24) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 140 else 168)}
  have cpu : effect s (br 14 0 (-24) .BNE) = t := by
    change (if decide (s.reg 14 ≠ s.reg 0) then {s with pc := s.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode164 pr _ h.board) rt rfl cpu
    h.code (quiet e 164) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump176 (h : Ready e pr 176 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 376 else 180) v t ∧ Segment e u s v t [quiet e 176] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 12 0 200 (by decide) hp
  have rt : Retired u s (br 12 0 200 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 0 200 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 0 200 .BNE) := by
      change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + (200#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 ≠ s.reg 0 then s.pc + (200#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 376 else 180)}
  have cpu : effect s (br 12 0 200 .BNE) = t := by
    change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + (200#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode176 pr _ h.board) rt rfl cpu
    h.code (quiet e 176) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump184 (h : Ready e pr 184 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 192 else 188) v t ∧ Segment e u s v t [quiet e 184] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 17 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 17 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 17 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 17 8 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 17).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 192 else 188)}
  have cpu : effect s (br 5 17 8 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode184 pr _ h.board) rt rfl cpu
    h.code (quiet e 184) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump208 (h : Ready e pr 208 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 224 else 212) v t ∧ Segment e u s v t [quiet e 208] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 0 16 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 224 else 212)}
  have cpu : effect s (br 12 0 16 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode208 pr _ h.board) rt rfl cpu
    h.code (quiet e 208) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump264 (h : Ready e pr 264 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 14 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 364 else 268) v t ∧ Segment e u s v t [quiet e 264] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 14 0 100 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 364 else 268)}
  have cpu : effect s (br 14 0 100 .BEQ) = t := by
    change (if decide (s.reg 14 = s.reg 0) then {s with pc := s.pc + (100#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode264 pr _ h.board) rt rfl cpu
    h.code (quiet e 264) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump276 (h : Ready e pr 276 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 348 else 280) v t ∧ Segment e u s v t [quiet e 276] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 72 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 348 else 280)}
  have cpu : effect s (br 5 0 72 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode276 pr _ h.board) rt rfl cpu
    h.code (quiet e 276) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump284 (h : Ready e pr 284 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 ≠ s.reg 10 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 348 else 288) v t ∧ Segment e u s v t [quiet e 284] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 10 64 (by decide) hp
  have rt : Retired u s (br 5 10 64 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 10 64 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 10 64 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 10) then {s with pc := s.pc + (64#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 10 then s.pc + (64#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 348 else 288)}
  have cpu : effect s (br 5 10 64 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 10) then {s with pc := s.pc + (64#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode284 pr _ h.board) rt rfl cpu
    h.code (quiet e 284) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump300 (h : Ready e pr 300 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 376 else 304) v t ∧ Segment e u s v t [quiet e 300] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 12 0 76 (by decide) hp
  have rt : Retired u s (br 12 0 76 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 0 76 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 0 76 .BNE) := by
      change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + (76#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 ≠ s.reg 0 then s.pc + (76#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 376 else 304)}
  have cpu : effect s (br 12 0 76 .BNE) = t := by
    change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + (76#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode300 pr _ h.board) rt rfl cpu
    h.code (quiet e 300) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump308 (h : Ready e pr 308 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 328 else 312) v t ∧ Segment e u s v t [quiet e 308] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 17 0 20 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 328 else 312)}
  have cpu : effect s (br 17 0 20 .BEQ) = t := by
    change (if decide (s.reg 17 = s.reg 0) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode308 pr _ h.board) rt rfl cpu
    h.code (quiet e 308) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump320 (h : Ready e pr 320 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 376 else 324) v t ∧ Segment e u s v t [quiet e 320] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 12 0 56 (by decide) hp
  have rt : Retired u s (br 12 0 56 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 0 56 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 0 56 .BNE) := by
      change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + (56#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 ≠ s.reg 0 then s.pc + (56#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 376 else 324)}
  have cpu : effect s (br 12 0 56 .BNE) = t := by
    change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + (56#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode320 pr _ h.board) rt rfl cpu
    h.code (quiet e 320) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump332 (h : Ready e pr 332 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 12).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 340 else 336) v t ∧ Segment e u s v t [quiet e 332] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 12 5 8 (by decide) hp
  have rt : Retired u s (br 12 5 8 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 5 8 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 5 8 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 12).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 340 else 336)}
  have cpu : effect s (br 12 5 8 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode332 pr _ h.board) rt rfl cpu
    h.code (quiet e 332) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump360 (h : Ready e pr 360 u s) :
    ∃ v t, Ready e pr 264 v t ∧ Segment e u s v t [quiet e 360] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-96)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 264}
  have cpu : effect s (jump (-96)) = t := by
    change {s with pc := s.pc + ((-96) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode360 pr _ h.board) rt rfl cpu
    h.code (quiet e 360) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.ProcessSlashings
