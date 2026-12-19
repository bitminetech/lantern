import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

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

theorem jump48 (h : Ready e pr 48 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 356 else 52) v t ∧ Segment e u s v t [quiet e 48] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 14 5 308 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 14 5 308 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 14 5 308 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 14 5 308 .BLTU) := by
      change (if decide ((s.reg 14).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (308#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat < (s.reg 5).toNat then s.pc + (308#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 356 else 52)}
  have cpu : effect s (br 14 5 308 .BLTU) = t := by
    change (if decide ((s.reg 14).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (308#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode48 pr _ h.board) rt rfl cpu
    h.code (quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump84 (h : Ready e pr 84 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 17).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 356 else 88) v t ∧ Segment e u s v t [quiet e 84] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 17 5 272 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 17 5 272 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 17 5 272 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 17 5 272 .BLTU) := by
      change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (272#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat < (s.reg 5).toNat then s.pc + (272#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 356 else 88)}
  have cpu : effect s (br 17 5 272 .BLTU) = t := by
    change (if decide ((s.reg 17).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (272#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode84 pr _ h.board) rt rfl cpu
    h.code (quiet e 84) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump108 (h : Ready e pr 108 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 14 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 156 else 112) v t ∧ Segment e u s v t [quiet e 108] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (br 14 0 48 .BEQ) :=
    ProduceInSlashing.retireBeq _ _ h.agree h.board _ _ _ (by decide) hp
  let t := {s with pc := start e + addr (if flag then 156 else 112)}
  have cpu : effect s (br 14 0 48 .BEQ) = t := by
    change (if decide (s.reg 14 = s.reg 0) then {s with pc := s.pc + (48#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode108 pr _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump116 (h : Ready e pr 116 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 12).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 144 else 120) v t ∧ Segment e u s v t [quiet e 116] ∧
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
  let t := {s with pc := start e + addr (if flag then 144 else 120)}
  have cpu : effect s (br 12 5 28 .BLTU) = t := by
    change (if decide ((s.reg 12).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode116 pr _ h.board) rt rfl cpu
    h.code (quiet e 116) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump124 (h : Ready e pr 124 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 12).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 144 else 128) v t ∧ Segment e u s v t [quiet e 124] ∧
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
  let t := {s with pc := start e + addr (if flag then 144 else 128)}
  have cpu : effect s (br 12 5 20 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode124 pr _ h.board) rt rfl cpu
    h.code (quiet e 124) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump136 (h : Ready e pr 136 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat < (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 340 else 140) v t ∧ Segment e u s v t [quiet e 136] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 17 204 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 6 17 204 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 17 204 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 17 204 .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (204#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 17).toNat then s.pc + (204#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 340 else 140)}
  have cpu : effect s (br 6 17 204 .BLTU) = t := by
    change (if decide ((s.reg 6).toNat < (s.reg 17).toNat) then {s with pc := s.pc + (204#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode136 pr _ h.board) rt rfl cpu
    h.code (quiet e 136) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump152 (h : Ready e pr 152 u s) :
    ∃ v t, Ready e pr 108 v t ∧ Segment e u s v t [quiet e 152] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  have rt : Retired u s (jump (-44)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _ (by decide) hp
  let t := {s with pc := start e + addr 108}
  have cpu : effect s (jump (-44)) = t := by
    change {s with pc := s.pc + ((-44) : BitVec 21).signExtend 64} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode152 pr _ h.board) rt rfl cpu
    h.code (quiet e 152) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump164 (h : Ready e pr 164 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 17).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 172 else 168) v t ∧ Segment e u s v t [quiet e 164] ∧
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
  let t := {s with pc := start e + addr (if flag then 172 else 168)}
  have cpu : effect s (br 17 5 8 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 17).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode164 pr _ h.board) rt rfl cpu
    h.code (quiet e 164) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump216 (h : Ready e pr 216 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 268 else 220) v t ∧ Segment e u s v t [quiet e 216] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 14 52 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 14 52 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 14 52 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 14 52 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 14).toNat then s.pc + (52#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 268 else 220)}
  have cpu : effect s (br 5 14 52 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (52#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode216 pr _ h.board) rt rfl cpu
    h.code (quiet e 216) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump276 (h : Ready e pr 276 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 212 else 280) v t ∧ Segment e u s v t [quiet e 276] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 12 0 (-64) (by decide) hp
  have rt : Retired u s (br 12 0 (-64) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 0 (-64) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 0 (-64) .BNE) := by
      change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + ((-64) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 ≠ s.reg 0 then s.pc + ((-64) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 212 else 280)}
  have cpu : effect s (br 12 0 (-64) .BNE) = t := by
    change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + ((-64) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode276 pr _ h.board) rt rfl cpu
    h.code (quiet e 276) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump324 (h : Ready e pr 324 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 12 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 328) v t ∧ Segment e u s v t [quiet e 324] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 12 0 (-24) (by decide) hp
  have rt : Retired u s (br 12 0 (-24) .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 12 0 (-24) .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 12 0 (-24) .BNE) := by
      change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 12 ≠ s.reg 0 then s.pc + ((-24) : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 300 else 328)}
  have cpu : effect s (br 12 0 (-24) .BNE) = t := by
    change (if decide (s.reg 12 ≠ s.reg 0) then {s with pc := s.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode324 pr _ h.board) rt rfl cpu
    h.code (quiet e 324) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp


end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
