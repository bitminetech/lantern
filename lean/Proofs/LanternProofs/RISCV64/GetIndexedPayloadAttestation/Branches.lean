import LanternProofs.PayloadIndexAgreement
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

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
    (test : (s.reg 14).toNat < (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 236 else 16) v t ∧ Segment e u s v t [quiet e 12] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 14 15 224 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 14 15 224 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 15 224 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 15 224 .BLTU) := by
      change (if decide ((s.reg 14).toNat < (s.reg 15).toNat) then {s with pc := s.pc + (224#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat < (s.reg 15).toNat then s.pc + (224#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 236 else 16)}
  have cpu : effect s (br 14 15 224 .BLTU) = t := by
    change (if decide ((s.reg 14).toNat < (s.reg 15).toNat) then {s with pc := s.pc + (224#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode12 pr _ h.board) rt rfl cpu
    h.code (quiet e 12) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump36 (h : Ready e pr 36 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 17).toNat < (s.reg 16).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 244 else 40) v t ∧ Segment e u s v t [quiet e 36] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 17 16 208 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 17 16 208 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 16 208 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 16 208 .BLTU) := by
      change (if decide ((s.reg 17).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (208#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat < (s.reg 16).toNat then s.pc + (208#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 244 else 40)}
  have cpu : effect s (br 17 16 208 .BLTU) = t := by
    change (if decide ((s.reg 17).toNat < (s.reg 16).toNat) then {s with pc := s.pc + (208#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode36 pr _ h.board) rt rfl cpu
    h.code (quiet e 36) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump52 (h : Ready e pr 52 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 244 else 56) v t ∧ Segment e u s v t [quiet e 52] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 17 5 192 (by decide) hp
  have rt : Retired u s (br 17 5 192 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 192 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 192 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 17).toNat then s.pc + (192#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 244 else 56)}
  have cpu : effect s (br 17 5 192 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode52 pr _ h.board) rt rfl cpu
    h.code (quiet e 52) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump112 (h : Ready e pr 112 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 17 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 128 else 116) v t ∧ Segment e u s v t [quiet e 112] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 17 0 16 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 128 else 116)}
  have cpu : effect s (br 17 0 16 .BEQ) = t := by
    change (if decide (s.reg 17 = s.reg 0) then {s with pc := s.pc + (16#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode112 pr _ h.board) rt rfl cpu
    h.code (quiet e 112) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump140 (h : Ready e pr 140 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 15 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 108 else 144) v t ∧ Segment e u s v t [quiet e 140] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 15 0 (-32) (by decide) hp
  have rt : Retired u s (br 15 0 (-32) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 0 (-32) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 0 (-32) .BNE) := by
      change (if decide (s.reg 15 ≠ s.reg 0) then {s with pc := s.pc + ((-32) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 15 ≠ s.reg 0 then s.pc + ((-32) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 108 else 144)}
  have cpu : effect s (br 15 0 (-32) .BNE) = t := by
    change (if decide (s.reg 15 ≠ s.reg 0) then {s with pc := s.pc + ((-32) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode140 pr _ h.board) rt rfl cpu
    h.code (quiet e 140) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump152 (h : Ready e pr 152 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 100 else 156) v t ∧ Segment e u s v t [quiet e 152] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 0 (-52) (by decide) hp
  have rt : Retired u s (br 16 0 (-52) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 0 (-52) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 0 (-52) .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + ((-52) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 0 then s.pc + ((-52) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 100 else 156)}
  have cpu : effect s (br 16 0 (-52) .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + ((-52) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode152 pr _ h.board) rt rfl cpu
    h.code (quiet e 152) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump224 (h : Ready e pr 224 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 16 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 188 else 228) v t ∧ Segment e u s v t [quiet e 224] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 16 0 (-36) (by decide) hp
  have rt : Retired u s (br 16 0 (-36) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 16 0 (-36) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 16 0 (-36) .BNE) := by
      change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + ((-36) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 16 ≠ s.reg 0 then s.pc + ((-36) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 188 else 228)}
  have cpu : effect s (br 16 0 (-36) .BNE) = t := by
    change (if decide (s.reg 16 ≠ s.reg 0) then {s with pc := s.pc + ((-36) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode224 pr _ h.board) rt rfl cpu
    h.code (quiet e 224) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
