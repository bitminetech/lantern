import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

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

theorem jump44 (h : Ready e pr 44 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 284 else 48) v t ∧ Segment e u s v t [quiet e 44] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 5 240 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 6 5 240 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 5 240 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 5 240 .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (240#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 5).toNat then s.pc + (240#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 284 else 48)}
  have cpu : effect s (br 6 5 240 .BLTU) = t := by
    change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (240#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode44 pr _ h.board) rt rfl cpu
    h.code (quiet e 44) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump56 (h : Ready e pr 56 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 14 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 272 else 60) v t ∧ Segment e u s v t [quiet e 56] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 14 0 216 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 272 else 60)}
  have cpu : effect s (br 14 0 216 .BEQ) = t := by
    change (if decide (s.reg 14 = s.reg 0) then {s with pc := s.pc + (216#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode56 pr _ h.board) rt rfl cpu
    h.code (quiet e 56) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump80 (h : Ready e pr 80 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 92 else 84) v t ∧ Segment e u s v t [quiet e 80] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 14 12 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 14 12 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 14 12 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 14 12 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 14).toNat then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 92 else 84)}
  have cpu : effect s (br 5 14 12 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode80 pr _ h.board) rt rfl cpu
    h.code (quiet e 80) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump88 (h : Ready e pr 88 u s) :
    ∃ v t, Ready e pr 108 v t ∧ Segment e u s v t [quiet e 88] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (20)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 108}
  have cpu : effect s (jump (20)) = t := by
    change {s with pc := s.pc + ((20) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode88 pr _ h.board) rt rfl cpu
    h.code (quiet e 88) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump100 (h : Ready e pr 100 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 108 else 104) v t ∧ Segment e u s v t [quiet e 100] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 14 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 14 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 14 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 14 8 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 14).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 108 else 104)}
  have cpu : effect s (br 5 14 8 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode100 pr _ h.board) rt rfl cpu
    h.code (quiet e 100) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump132 (h : Ready e pr 132 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 272 else 136) v t ∧ Segment e u s v t [quiet e 132] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 17 0 140 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 272 else 136)}
  have cpu : effect s (br 17 0 140 .BEQ) = t := by
    change (if decide (s.reg 17 = s.reg 0) then {s with pc := s.pc + (140#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode132 pr _ h.board) rt rfl cpu
    h.code (quiet e 132) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump140 (h : Ready e pr 140 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 188 else 144) v t ∧ Segment e u s v t [quiet e 140] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 14 48 (by decide) hp
  have rt : Retired u s (br 5 14 48 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 14 48 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 14 48 .BGEU) := by
      change (if decide ((s.reg 14).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (48#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat ≤ (s.reg 5).toNat then s.pc + (48#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 188 else 144)}
  have cpu : effect s (br 5 14 48 .BGEU) = t := by
    change (if decide ((s.reg 14).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (48#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode140 pr _ h.board) rt rfl cpu
    h.code (quiet e 140) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump148 (h : Ready e pr 148 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 188 else 152) v t ∧ Segment e u s v t [quiet e 148] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 14 40 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 14 40 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 14 40 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 14 40 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 14).toNat then s.pc + (40#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 188 else 152)}
  have cpu : effect s (br 5 14 40 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) = _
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
    ∃ v t, Ready e pr (if flag then 204 else 160) v t ∧ Segment e u s v t [quiet e 156] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 0 48 (by decide) hp
  have rt : Retired u s (br 5 0 48 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 0 48 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 0 48 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (48#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 0 then s.pc + (48#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 204 else 160)}
  have cpu : effect s (br 5 0 48 .BNE) = t := by
    change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (48#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode156 pr _ h.board) rt rfl cpu
    h.code (quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump168 (h : Ready e pr 168 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 204 else 172) v t ∧ Segment e u s v t [quiet e 168] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 36 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 204 else 172)}
  have cpu : effect s (br 5 0 36 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (36#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode168 pr _ h.board) rt rfl cpu
    h.code (quiet e 168) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump176 (h : Ready e pr 176 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 180) v t ∧ Segment e u s v t [quiet e 176] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 52 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 228 else 180)}
  have cpu : effect s (br 5 0 52 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode176 pr _ h.board) rt rfl cpu
    h.code (quiet e 176) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump184 (h : Ready e pr 184 u s) :
    ∃ v t, Ready e pr 228 v t ∧ Segment e u s v t [quiet e 184] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (44)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 228}
  have cpu : effect s (jump (44)) = t := by
    change {s with pc := s.pc + ((44) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode184 pr _ h.board) rt rfl cpu
    h.code (quiet e 184) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump192 (h : Ready e pr 192 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 5 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 252 else 196) v t ∧ Segment e u s v t [quiet e 192] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 5 0 60 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 252 else 196)}
  have cpu : effect s (br 5 0 60 .BEQ) = t := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (60#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode192 pr _ h.board) rt rfl cpu
    h.code (quiet e 192) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump200 (h : Ready e pr 200 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 252 else 204) v t ∧ Segment e u s v t [quiet e 200] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 14 5 52 (by decide) hp
  have rt : Retired u s (br 14 5 52 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 5 52 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 5 52 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 14).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 14).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 252 else 204)}
  have cpu : effect s (br 14 5 52 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 14).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode200 pr _ h.board) rt rfl cpu
    h.code (quiet e 200) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump204 (h : Ready e pr 204 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 11 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 292 else 208) v t ∧ Segment e u s v t [quiet e 204] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 11 0 88 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 292 else 208)}
  have cpu : effect s (br 11 0 88 .BEQ) = t := by
    change (if decide (s.reg 11 = s.reg 0) then {s with pc := s.pc + (88#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode204 pr _ h.board) rt rfl cpu
    h.code (quiet e 204) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump220 (h : Ready e pr 220 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 6).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 292 else 224) v t ∧ Segment e u s v t [quiet e 220] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 6 72 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 6 72 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 6 72 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 72 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 6).toNat then s.pc + (72#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 292 else 224)}
  have cpu : effect s (br 5 6 72 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode220 pr _ h.board) rt rfl cpu
    h.code (quiet e 220) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump224 (h : Ready e pr 224 u s) :
    ∃ v t, Ready e pr 232 v t ∧ Segment e u s v t [quiet e 224] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (8)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 232}
  have cpu : effect s (jump (8)) = t := by
    change {s with pc := s.pc + ((8) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode224 pr _ h.board) rt rfl cpu
    h.code (quiet e 224) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump228 (h : Ready e pr 228 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 11 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 292 else 232) v t ∧ Segment e u s v t [quiet e 228] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 11 0 64 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 292 else 232)}
  have cpu : effect s (br 11 0 64 .BEQ) = t := by
    change (if decide (s.reg 11 = s.reg 0) then {s with pc := s.pc + (64#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode228 pr _ h.board) rt rfl cpu
    h.code (quiet e 228) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump232 (h : Ready e pr 232 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 12).toNat ≤ (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 244 else 236) v t ∧ Segment e u s v t [quiet e 232] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 5 12 12 (by decide) hp
  have rt : Retired u s (br 5 12 12 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 12 12 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 12 12 .BGEU) := by
      change (if decide ((s.reg 12).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 12).toNat ≤ (s.reg 5).toNat then s.pc + (12#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 244 else 236)}
  have cpu : effect s (br 5 12 12 .BGEU) = t := by
    change (if decide ((s.reg 12).toNat ≤ (s.reg 5).toNat) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode232 pr _ h.board) rt rfl cpu
    h.code (quiet e 232) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump240 (h : Ready e pr 240 u s) :
    ∃ v t, Ready e pr 248 v t ∧ Segment e u s v t [quiet e 240] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (8)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 248}
  have cpu : effect s (jump (8)) = t := by
    change {s with pc := s.pc + ((8) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode240 pr _ h.board) rt rfl cpu
    h.code (quiet e 240) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump268 (h : Ready e pr 268 u s) :
    ∃ v t, Ready e pr 132 v t ∧ Segment e u s v t [quiet e 268] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-136)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 132}
  have cpu : effect s (jump (-136)) = t := by
    change {s with pc := s.pc + ((-136) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode268 pr _ h.board) rt rfl cpu
    h.code (quiet e 268) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
