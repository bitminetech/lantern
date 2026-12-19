import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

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

theorem jump48 (h : Ready e pr 48 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 52) v t ∧ Segment e u s v t [quiet e 48] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 0 128 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 176 else 52)}
  have cpu : effect s (br 12 0 128 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (128#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode48 pr _ h.board) rt rfl cpu
    h.code (quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump76 (h : Ready e pr 76 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 164 else 80) v t ∧ Segment e u s v t [quiet e 76] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 0 88 (by decide) hp
  have rt : Retired u s (br 16 0 88 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 0 88 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 0 88 .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + (88#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 0 then s.pc + (88#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 164 else 80)}
  have cpu : effect s (br 16 0 88 .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + (88#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode76 pr _ h.board) rt rfl cpu
    h.code (quiet e 76) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump84 (h : Ready e pr 84 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat < (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 88) v t ∧ Segment e u s v t [quiet e 84] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 14 16 92 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 14 16 92 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 16 92 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 16 92 .BLTU) := by
      change (if decide ((s.reg 14).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (92#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat < (s.reg 16).toNat then s.pc + (92#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 176 else 88)}
  have cpu : effect s (br 14 16 92 .BLTU) = t := by
    change (if decide ((s.reg 14).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (92#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode84 pr _ h.board) rt rfl cpu
    h.code (quiet e 84) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 = s.reg 15 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 164 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 17 15 72 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 164 else 96)}
  have cpu : effect s (br 17 15 72 .BEQ) = t := by
    change (if decide (s.reg 17 = s.reg 15) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump128 (h : Ready e pr 128 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 136 else 132) v t ∧ Segment e u s v t [quiet e 128] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 16 5 8 (by decide) hp
  have rt : Retired u s (br 16 5 8 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 5 8 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 5 8 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 16).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 136 else 132)}
  have cpu : effect s (br 16 5 8 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 16).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode128 pr _ h.board) rt rfl cpu
    h.code (quiet e 128) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump144 (h : Ready e pr 144 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 16).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 244 else 148) v t ∧ Segment e u s v t [quiet e 144] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 16 5 100 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 16 5 100 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 5 100 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 5 100 .BLTU) := by
      change (if decide ((s.reg 16).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (100#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 16).toNat < (s.reg 5).toNat then s.pc + (100#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 244 else 148)}
  have cpu : effect s (br 16 5 100 .BLTU) = t := by
    change (if decide ((s.reg 16).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (100#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode144 pr _ h.board) rt rfl cpu
    h.code (quiet e 144) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump172 (h : Ready e pr 172 u s) :
    ∃ v t, Ready e pr 48 v t ∧ Segment e u s v t [quiet e 172] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-124)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 48}
  have cpu : effect s (jump (-124)) = t := by
    change {s with pc := s.pc + ((-124) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode172 pr _ h.board) rt rfl cpu
    h.code (quiet e 172) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump180 (h : Ready e pr 180 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 5 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 232 else 184) v t ∧ Segment e u s v t [quiet e 180] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 5 52 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 232 else 184)}
  have cpu : effect s (br 12 5 52 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 5) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode180 pr _ h.board) rt rfl cpu
    h.code (quiet e 180) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump196 (h : Ready e pr 196 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 232 else 200) v t ∧ Segment e u s v t [quiet e 196] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 12 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 232 else 200)}
  have cpu : effect s (br 12 0 36 .BEQ) = t := by
    change (if decide (s.reg 12 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode196 pr _ h.board) rt rfl cpu
    h.code (quiet e 196) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump228 (h : Ready e pr 228 u s) :
    ∃ v t, Ready e pr 196 v t ∧ Segment e u s v t [quiet e 228] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-32)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 196}
  have cpu : effect s (jump (-32)) = t := by
    change {s with pc := s.pc + ((-32) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode228 pr _ h.board) rt rfl cpu
    h.code (quiet e 228) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
