import LanternProofs.RISCV64.ComputeCommittee.Decode2
import LanternProofs.RISCV64.ComputeCommittee.Decode3
import LanternProofs.RISCV64.ComputeCommittee.Decode4
import LanternProofs.RISCV64.ComputeCommittee.Decode5
import LanternProofs.RISCV64.ComputeCommittee.Decode6
import LanternProofs.RISCV64.ComputeCommittee.Decode7
import LanternProofs.RISCV64.ComputeCommittee.Decode8
import LanternProofs.RISCV64.ComputeCommittee.Enter
import LanternProofs.RISCV64.ComputeCommittee.Decode2
import LanternProofs.RISCV64.ComputeCommittee.Decode3
import LanternProofs.RISCV64.ComputeCommittee.Decode4
import LanternProofs.RISCV64.ComputeCommittee.Decode5
import LanternProofs.RISCV64.ComputeCommittee.Decode7

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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



theorem jump76 (h : Ready e pr 76 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 7 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 292 else 80) v t ∧ Segment e u s v t [quiet e 76] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 7 0 216 (by decide) hp
  have rt : Retired u s (br 7 0 216 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 7 0 216 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 7 0 216 .BEQ) := by
      change (if decide (s.reg 7 = s.reg 0) then {s with pc := s.pc + (216#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 7 = s.reg 0 then s.pc + (216#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 292 else 80)}
  have cpu : effect s (br 7 0 216 .BEQ) = t := by
    change (if decide (s.reg 7 = s.reg 0) then {s with pc := s.pc + (216#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode76 pr _ h.board) rt rfl cpu
    h.code (quiet e 76) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump84 (h : Ready e pr 84 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 6 = s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 284 else 88) v t ∧ Segment e u s v t [quiet e 84] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 6 0 200 (by decide) hp
  have rt : Retired u s (br 6 0 200 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 6 0 200 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 0 200 .BEQ) := by
      change (if decide (s.reg 6 = s.reg 0) then {s with pc := s.pc + (200#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 6 = s.reg 0 then s.pc + (200#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 284 else 88)}
  have cpu : effect s (br 6 0 200 .BEQ) = t := by
    change (if decide (s.reg 6 = s.reg 0) then {s with pc := s.pc + (200#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode84 pr _ h.board) rt rfl cpu
    h.code (quiet e 84) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump92 (h : Ready e pr 92 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 29 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 284 else 96) v t ∧ Segment e u s v t [quiet e 92] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 29 0 192 (by decide) hp
  have rt : Retired u s (br 29 0 192 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 29 0 192 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 29 0 192 .BNE) := by
      change (if decide (s.reg 29 ≠ s.reg 0) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 29 ≠ s.reg 0 then s.pc + (192#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 284 else 96)}
  have cpu : effect s (br 29 0 192 .BNE) = t := by
    change (if decide (s.reg 29 ≠ s.reg 0) then {s with pc := s.pc + (192#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode92 pr _ h.board) rt rfl cpu
    h.code (quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump112 (h : Ready e pr 112 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 19 = s.reg 20 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 120 else 116) v t ∧ Segment e u s v t [quiet e 112] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board 19 20 8 (by decide) hp
  have rt : Retired u s (br 19 20 8 .BEQ) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 19 20 8 .BEQ) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 19 20 8 .BEQ) := by
      change (if decide (s.reg 19 = s.reg 20) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 19 = s.reg 20 then s.pc + (8#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 120 else 116)}
  have cpu : effect s (br 19 20 8 .BEQ) = t := by
    change (if decide (s.reg 19 = s.reg 20) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode112 pr _ h.board) rt rfl cpu
    h.code (quiet e 112) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump116 (h : Ready e pr 116 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 5).toNat < (s.reg 20).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 292 else 120) v t ∧ Segment e u s v t [quiet e 116] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 20 176 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 5 20 176 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 5 20 176 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 20 176 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 20).toNat) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 20).toNat then s.pc + (176#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 292 else 120)}
  have cpu : effect s (br 5 20 176 .BLTU) = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 20).toNat) then {s with pc := s.pc + (176#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode116 pr _ h.board) rt rfl cpu
    h.code (quiet e 116) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump136 (h : Ready e pr 136 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 30).toNat < (s.reg 29).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 300 else 140) v t ∧ Segment e u s v t [quiet e 136] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 30 29 164 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 30 29 164 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 30 29 164 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 30 29 164 .BLTU) := by
      change (if decide ((s.reg 30).toNat < (s.reg 29).toNat) then {s with pc := s.pc + (164#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 30).toNat < (s.reg 29).toNat then s.pc + (164#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 300 else 140)}
  have cpu : effect s (br 30 29 164 .BLTU) = t := by
    change (if decide ((s.reg 30).toNat < (s.reg 29).toNat) then {s with pc := s.pc + (164#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode136 pr _ h.board) rt rfl cpu
    h.code (quiet e 136) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump156 (h : Ready e pr 156 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 20).toNat ≤ (s.reg 19).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 228 else 160) v t ∧ Segment e u s v t [quiet e 156] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 19 20 72 (by decide) hp
  have rt : Retired u s (br 19 20 72 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 19 20 72 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 19 20 72 .BGEU) := by
      change (if decide ((s.reg 20).toNat ≤ (s.reg 19).toNat) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 20).toNat ≤ (s.reg 19).toNat then s.pc + (72#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 228 else 160)}
  have cpu : effect s (br 19 20 72 .BGEU) = t := by
    change (if decide ((s.reg 20).toNat ≤ (s.reg 19).toNat) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode156 pr _ h.board) rt rfl cpu
    h.code (quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

theorem jump192 (h : Ready e pr 192 u s) (flag : Prop) [Decidable flag]
    (test : s.reg 10 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e pr (if flag then 232 else 196) v t ∧ Segment e u s v t [quiet e 192] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 10 0 40 (by decide) hp
  have rt : Retired u s (br 10 0 40 .BNE) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 10 0 40 .BNE) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 10 0 40 .BNE) := by
      change (if decide (s.reg 10 ≠ s.reg 0) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 10 ≠ s.reg 0 then s.pc + (40#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 232 else 196)}
  have cpu : effect s (br 10 0 40 .BNE) = t := by
    change (if decide (s.reg 10 ≠ s.reg 0) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode192 pr _ h.board) rt rfl cpu
    h.code (quiet e 192) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  split <;> exact h.sp

end Lantern.Proofs.RISCV64.ComputeCommittee
