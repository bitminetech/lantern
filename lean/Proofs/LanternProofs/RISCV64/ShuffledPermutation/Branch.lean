import LanternProofs.RISCV64.ShuffledPermutation.Decode2
import LanternProofs.RISCV64.ShuffledPermutation.Decode3
import LanternProofs.RISCV64.ShuffledPermutation.Decode4
import LanternProofs.RISCV64.ShuffledPermutation.Decode5
import LanternProofs.RISCV64.ShuffledPermutation.Decode6
import LanternProofs.RISCV64.ShuffledPermutation.Decode7
import LanternProofs.RISCV64.ShuffledPermutation.Decode8
import LanternProofs.RISCV64.ShuffledPermutation.Decode9
import LanternProofs.RISCV64.ShuffledPermutation.Decode10
import LanternProofs.RISCV64.ShuffledPermutation.Decode11
import LanternProofs.RISCV64.ShuffledPermutation.Read
import LanternProofs.RISCV64.ShuffledPermutation.Decode2
import LanternProofs.RISCV64.ShuffledPermutation.Decode3
import LanternProofs.RISCV64.ShuffledPermutation.Decode4
import LanternProofs.RISCV64.ShuffledPermutation.Decode5
import LanternProofs.RISCV64.ShuffledPermutation.Decode7

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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



theorem jump72 (h : Ready e pr 72 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 9).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 464 else 76) v t ∧ Segment e u s v t [quiet e 72] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 9 392 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 9 392 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 9 392 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 9 392 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (392#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 9).toNat then s.pc + (392#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 464 else 76)}
  have cpu : effect s (br 5 9 392 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (392#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode72 pr _ h.board) rt rfl cpu
    h.code (quiet e 72) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump96 (h : Ready e pr 96 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 520 else 100) v t ∧ Segment e u s v t [quiet e 96] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 5 424 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 6 5 424 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 5 424 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 5 424 .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (424#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 5).toNat then s.pc + (424#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 520 else 100)}
  have cpu : effect s (br 6 5 424 .BLTU) = t := by
    change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (424#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode96 pr _ h.board) rt rfl cpu
    h.code (quiet e 96) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump112 (h : Ready e pr 112 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 6).toNat < (s.reg 5).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 520 else 116) v t ∧ Segment e u s v t [quiet e 112] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 5 408 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 6 5 408 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 5 408 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 5 408 .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (408#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 5).toNat then s.pc + (408#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 520 else 116)}
  have cpu : effect s (br 6 5 408 .BLTU) = t := by
    change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc + (408#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode112 pr _ h.board) rt rfl cpu
    h.code (quiet e 112) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump128 (h : Ready e pr 128 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 9 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 132) v t ∧ Segment e u s v t [quiet e 128] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 9 0 280 (by decide) hp
  have rt : Retired u s (br 9 0 280 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 9 0 280 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 9 0 280 .BEQ) := by
      change (if decide (s.reg 9 = s.reg 0) then {s with pc := s.pc + (280#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 9 = s.reg 0 then s.pc + (280#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 132)}
  have cpu : effect s (br 9 0 280 .BEQ) = t := by
    change (if decide (s.reg 9 = s.reg 0) then {s with pc := s.pc + (280#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode128 pr _ h.board) rt rfl cpu
    h.code (quiet e 128) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump156 (h : Ready e pr 156 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 9).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 144 else 160) v t ∧ Segment e u s v t [quiet e 156] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 9 8180 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 9 8180 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 9 8180 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 9 8180 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8180#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 9).toNat then s.pc + (8180#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 144 else 160)}
  have cpu : effect s (br 5 9 8180 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8180#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode156 pr _ h.board) rt rfl cpu
    h.code (quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump208 (h : Ready e pr 208 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat ≤ (s.reg 22).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 408 else 212) v t ∧ Segment e u s v t [quiet e 208] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 22 5 200 (by decide) hp
  have rt : Retired u s (br 22 5 200 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 22 5 200 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 22 5 200 .BGEU) := by
      change (if decide ((s.reg 5).toNat ≤ (s.reg 22).toNat) then {s with pc := s.pc + (200#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat ≤ (s.reg 22).toNat then s.pc + (200#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 408 else 212)}
  have cpu : effect s (br 22 5 200 .BGEU) = t := by
    change (if decide ((s.reg 5).toNat ≤ (s.reg 22).toNat) then {s with pc := s.pc + (200#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode208 pr _ h.board) rt rfl cpu
    h.code (quiet e 208) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump256 (h : Ready e pr 256 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 24).toNat ≤ (s.reg 26).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 312 else 260) v t ∧ Segment e u s v t [quiet e 256] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 26 24 56 (by decide) hp
  have rt : Retired u s (br 26 24 56 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 26 24 56 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 26 24 56 .BGEU) := by
      change (if decide ((s.reg 24).toNat ≤ (s.reg 26).toNat) then {s with pc := s.pc + (56#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 24).toNat ≤ (s.reg 26).toNat then s.pc + (56#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 312 else 260)}
  have cpu : effect s (br 26 24 56 .BGEU) = t := by
    change (if decide ((s.reg 24).toNat ≤ (s.reg 26).toNat) then {s with pc := s.pc + (56#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode256 pr _ h.board) rt rfl cpu
    h.code (quiet e 256) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump332 (h : Ready e pr 332 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat < (s.reg 9).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 340 else 336) v t ∧ Segment e u s v t [quiet e 332] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 7 9 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 7 9 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 9 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 9 8 .BLTU) := by
      change (if decide ((s.reg 7).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat < (s.reg 9).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 340 else 336)}
  have cpu : effect s (br 7 9 8 .BLTU) = t := by
    change (if decide ((s.reg 7).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode332 pr _ h.board) rt rfl cpu
    h.code (quiet e 332) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump344 (h : Ready e pr 344 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 7).toNat < (s.reg 6).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 352 else 348) v t ∧ Segment e u s v t [quiet e 344] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 7 6 8 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 7 6 8 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 6 8 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 6 8 .BLTU) := by
      change (if decide ((s.reg 7).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 7).toNat < (s.reg 6).toNat then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 352 else 348)}
  have cpu : effect s (br 7 6 8 .BLTU) = t := by
    change (if decide ((s.reg 7).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode344 pr _ h.board) rt rfl cpu
    h.code (quiet e 344) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump376 (h : Ready e pr 376 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 29 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 384 else 380) v t ∧ Segment e u s v t [quiet e 376] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 29 0 8 (by decide) hp
  have rt : Retired u s (br 29 0 8 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 29 0 8 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 29 0 8 .BEQ) := by
      change (if decide (s.reg 29 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 29 = s.reg 0 then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 384 else 380)}
  have cpu : effect s (br 29 0 8 .BEQ) = t := by
    change (if decide (s.reg 29 = s.reg 0) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode376 pr _ h.board) rt rfl cpu
    h.code (quiet e 376) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump396 (h : Ready e pr 396 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 9).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 320 else 400) v t ∧ Segment e u s v t [quiet e 396] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 9 8116 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 9 8116 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 9 8116 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 9 8116 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8116#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 9).toNat then s.pc + (8116#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 320 else 400)}
  have cpu : effect s (br 5 9 8116 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 9).toNat) then {s with pc := s.pc + (8116#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode396 pr _ h.board) rt rfl cpu
    h.code (quiet e 396) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

end Lantern.Proofs.RISCV64.ShuffledPermutation
