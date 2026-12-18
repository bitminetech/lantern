import LanternProofs.RISCV64.ConsolidationUpdate.Access

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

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



theorem jump48 (h : Ready e pr 48 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 10 = s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 224 else 52) v t ∧ Segment e u s v t [quiet e 48] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 10 5 176 (by decide) hp
  have rt : Retired u s (br 10 5 176 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 10 5 176 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 10 5 176 .BEQ) := by
      change (if decide (s.reg 10 = s.reg 5) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 10 = s.reg 5 then s.pc + (176#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 224 else 52)}
  have cpu : effect s (br 10 5 176 .BEQ) = t := by
    change (if decide (s.reg 10 = s.reg 5) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode48 pr _ h.board) rt rfl cpu
    h.code (quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump56 (h : Ready e pr 56 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 10 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 60) v t ∧ Segment e u s v t [quiet e 56] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 10 0 156 (by decide) hp
  have rt : Retired u s (br 10 0 156 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 10 0 156 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 10 0 156 .BNE) := by
      change (if decide (s.reg 10 ≠ s.reg 0) then {s with pc := s.pc + (156#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 10 ≠ s.reg 0 then s.pc + (156#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 60)}
  have cpu : effect s (br 10 0 156 .BNE) = t := by
    change (if decide (s.reg 10 ≠ s.reg 0) then {s with pc := s.pc + (156#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode56 pr _ h.board) rt rfl cpu
    h.code (quiet e 56) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump108 (h : Ready e pr 108 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat ≤ (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 120 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 17 13 12 (by decide) hp
  have rt : Retired u s (br 17 13 12 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 13 12 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 13 12 .BGEU) := by
      change (if decide ((s.reg 13).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat ≤ (s.reg 17).toNat then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 120 else 112)}
  have cpu : effect s (br 17 13 12 .BGEU) = t := by
    change (if decide ((s.reg 13).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump116 (h : Ready e pr 116 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 0 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 124 else 120) v t ∧ Segment e u s v t [quiet e 116] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 0 0 8 (by decide) hp
  have rt : Retired u s (br 0 0 8 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 0 0 8 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 0 0 8 .BEQ) := by
      change (if decide (s.reg 0 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 0 = s.reg 0 then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 124 else 120)}
  have cpu : effect s (br 0 0 8 .BEQ) = t := by
    change (if decide (s.reg 0 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    have hf := test.mp rfl
    simp only [decide_eq_true_eq,hf,ite_true,h.pc,t,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode116 pr _ h.board) rt rfl cpu
    h.code (quiet e 116) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump124 (h : Ready e pr 124 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 11).toNat ≤ (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 184 else 128) v t ∧ Segment e u s v t [quiet e 124] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 16 11 60 (by decide) hp
  have rt : Retired u s (br 16 11 60 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 11 60 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 11 60 .BGEU) := by
      change (if decide ((s.reg 11).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 11).toNat ≤ (s.reg 16).toNat then s.pc + (60#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 184 else 128)}
  have cpu : effect s (br 16 11 60 .BGEU) = t := by
    change (if decide ((s.reg 11).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode124 pr _ h.board) rt rfl cpu
    h.code (quiet e 124) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump128 (h : Ready e pr 128 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 132) v t ∧ Segment e u s v t [quiet e 128] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 12 0 84 (by decide) hp
  have rt : Retired u s (br 12 0 84 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 0 84 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 0 84 .BEQ) := by
      change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (84#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 = s.reg 0 then s.pc + (84#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 132)}
  have cpu : effect s (br 12 0 84 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (84#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode128 pr _ h.board) rt rfl cpu
    h.code (quiet e 128) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump152 (h : Ready e pr 152 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat < (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 156) v t ∧ Segment e u s v t [quiet e 152] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 7 13 60 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 7 13 60 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 13 60 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 13 60 .BLTU) := by
      change (if decide ((s.reg 7).toNat < (s.reg 13).toNat) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat < (s.reg 13).toNat then s.pc + (60#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 156)}
  have cpu : effect s (br 7 13 60 .BLTU) = t := by
    change (if decide ((s.reg 7).toNat < (s.reg 13).toNat) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode152 pr _ h.board) rt rfl cpu
    h.code (quiet e 152) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump168 (h : Ready e pr 168 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 28 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 172) v t ∧ Segment e u s v t [quiet e 168] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 28 0 44 (by decide) hp
  have rt : Retired u s (br 28 0 44 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 28 0 44 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 28 0 44 .BNE) := by
      change (if decide (s.reg 28 ≠ s.reg 0) then {s with pc := s.pc + (44#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 28 ≠ s.reg 0 then s.pc + (44#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 172)}
  have cpu : effect s (br 28 0 44 .BNE) = t := by
    change (if decide (s.reg 28 ≠ s.reg 0) then {s with pc := s.pc + (44#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode168 pr _ h.board) rt rfl cpu
    h.code (quiet e 168) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump176 (h : Ready e pr 176 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 28).toNat < (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 180) v t ∧ Segment e u s v t [quiet e 176] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 28 16 36 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 28 16 36 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 28 16 36 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 28 16 36 .BLTU) := by
      change (if decide ((s.reg 28).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 28).toNat < (s.reg 16).toNat then s.pc + (36#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 180)}
  have cpu : effect s (br 28 16 36 .BLTU) = t := by
    change (if decide ((s.reg 28).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode176 pr _ h.board) rt rfl cpu
    h.code (quiet e 176) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump208 (h : Ready e pr 208 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 0 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 220 else 212) v t ∧ Segment e u s v t [quiet e 208] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 0 0 12 (by decide) hp
  have rt : Retired u s (br 0 0 12 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 0 0 12 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 0 0 12 .BEQ) := by
      change (if decide (s.reg 0 = s.reg 0) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 0 = s.reg 0 then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 220 else 212)}
  have cpu : effect s (br 0 0 12 .BEQ) = t := by
    change (if decide (s.reg 0 = s.reg 0) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    have hf := test.mp rfl
    simp only [decide_eq_true_eq,hf,ite_true,h.pc,t,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode208 pr _ h.board) rt rfl cpu
    h.code (quiet e 208) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp


end Lantern.Proofs.RISCV64.ConsolidationUpdate
