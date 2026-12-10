import LanternReference.IsEligibleForActivationQueue
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_eligible_for_activation_queueImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.lantern_is_eligible_for_activation_queue.SailHelper

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_is_eligible_for_activation_queue` (`<fork>.o`, 8 forks × 2 presets) over the
pinned `LeanRV64D` Sail model, reusing `LanternProofs.RISCV64.Helpers` and covering all
7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_eligible_for_activation_queue

open Lantern.Reference Lantern.Reference.IsEligibleForActivationQueue
open Lantern.Contract Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_eligible_for_activation_queue
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.RISCV64.lantern_is_eligible_for_activation_queue.SailPort
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev spec := Lantern.Reference.IsEligibleForActivationQueue.spec


/-- Linked RV64GC code image with both `R_RISCV_BRANCH` relocations (`0x8 → .local+0x1c`
and `0x16 → .local+0x1c`) resolved for `isElectra = false` (`bytes0`) and `isElectra = true` (`bytes1`). -/
def linkedBytes (isElectra : Bool) : ByteArray :=
  if isElectra then
    ByteArray.mk #[
      0x30, 0x71, 0x34, 0x69, 0x81, 0x47, 0x7d, 0x58,
      0x63, 0x1a, 0x06, 0x01,
      0x37, 0xd7, 0x1d, 0x00,
      0x13, 0x07, 0x57, 0xd6,
      0x3a, 0x07,
      0x63, 0xe3, 0xe6, 0x00,
      0x85, 0x47, 0x9c, 0xe1, 0x01, 0x45, 0x82, 0x80
    ]
  else
    ByteArray.mk #[
      0x30, 0x71, 0x34, 0x69, 0x81, 0x47, 0x7d, 0x58,
      0x63, 0x1a, 0x06, 0x01,
      0x37, 0xd7, 0x1d, 0x00,
      0x13, 0x07, 0x57, 0xd6,
      0x3a, 0x07,
      0x63, 0x93, 0xe6, 0x00,
      0x85, 0x47, 0x9c, 0xe1, 0x01, 0x45, 0x82, 0x80
    ]

private theorem linkedBytes_size (isElectra : Bool) : (linkedBytes isElectra).size = 34 := by
  cases isElectra <;> decide

private theorem bytes0_size : bytes0.size = 34 := by decide
private theorem bytes1_size : bytes1.size = 34 := by decide

theorem relocation_spec0 :
    relocations0 = [⟨0x8, ".local+0x1c", "R_RISCV_BRANCH"⟩, ⟨0x16, ".local+0x1c", "R_RISCV_BRANCH"⟩] ∧
    (∀ i < 34, i ≠ 9 → i ≠ 23 → (linkedBytes false)[i]! = bytes0[i]!) ∧
    ((((linkedBytes false)[11]!.toBitVec.append (linkedBytes false)[10]!.toBitVec).append
        (linkedBytes false)[9]!.toBitVec).append (linkedBytes false)[8]!.toBitVec) =
      (((((bytes0[11]!.toBitVec.append bytes0[10]!.toBitVec).append
          bytes0[9]!.toBitVec).append bytes0[8]!.toBitVec) ||| 0x00000a00#32)) ∧
    ((((linkedBytes false)[25]!.toBitVec.append (linkedBytes false)[24]!.toBitVec).append
        (linkedBytes false)[23]!.toBitVec).append (linkedBytes false)[22]!.toBitVec) =
      (((((bytes0[25]!.toBitVec.append bytes0[24]!.toBitVec).append
          bytes0[23]!.toBitVec).append bytes0[22]!.toBitVec) ||| 0x00000300#32)) := by
  refine ⟨rfl, fun i hi h9 h23 => ?_, by decide, by decide⟩
  match i with
  | 0|1|2|3|4|5|6|7|8|10|11|12|13|14|15|16|17|18|19|20|21|22|24|25|26|27|28|29|30|31|32|33 => decide
  | 9|23 => contradiction
  | _ + 34 => omega

theorem relocation_spec1 :
    relocations1 = [⟨0x8, ".local+0x1c", "R_RISCV_BRANCH"⟩, ⟨0x16, ".local+0x1c", "R_RISCV_BRANCH"⟩] ∧
    (∀ i < 34, i ≠ 9 → i ≠ 23 → (linkedBytes true)[i]! = bytes1[i]!) ∧
    ((((linkedBytes true)[11]!.toBitVec.append (linkedBytes true)[10]!.toBitVec).append
        (linkedBytes true)[9]!.toBitVec).append (linkedBytes true)[8]!.toBitVec) =
      (((((bytes1[11]!.toBitVec.append bytes1[10]!.toBitVec).append
          bytes1[9]!.toBitVec).append bytes1[8]!.toBitVec) ||| 0x00000a00#32)) ∧
    ((((linkedBytes true)[25]!.toBitVec.append (linkedBytes true)[24]!.toBitVec).append
        (linkedBytes true)[23]!.toBitVec).append (linkedBytes true)[22]!.toBitVec) =
      (((((bytes1[25]!.toBitVec.append bytes1[24]!.toBitVec).append
          bytes1[23]!.toBitVec).append bytes1[22]!.toBitVec) ||| 0x00000300#32)) := by
  refine ⟨rfl, fun i hi h9 h23 => ?_, by decide, by decide⟩
  match i with
  | 0|1|2|3|4|5|6|7|8|10|11|12|13|14|15|16|17|18|19|20|21|22|24|25|26|27|28|29|30|31|32|33 => decide
  | 9|23 => contradiction
  | _ + 34 => omega

private def inst0 : instruction := .Make_instruction_C (.C_LD (12#5, .Cregidx 2#3, .Cregidx 4#3))
private def inst1 : instruction := .Make_instruction_C (.C_LD (10#5, .Cregidx 2#3, .Cregidx 5#3))
private def inst2 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 15#5))
private def inst3 : instruction := .Make_instruction_C (.C_LI (0x3f#6, .Regidx 16#5))
private def inst4 : instruction := .Make_instruction_B (.BTYPE (20#13, .Regidx 16#5, .Regidx 12#5, .BNE))
private def inst5 : instruction := .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 14#5, .LUI))
private def inst6 : instruction := .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
private def inst7 : instruction := .Make_instruction_C (.C_SLLI (14#6, .Regidx 14#5))
private def inst8 (isElectra : Bool) : instruction :=
  .Make_instruction_B (.BTYPE (6#13, .Regidx 14#5, .Regidx 13#5, if isElectra then .BLTU else .BNE))
private def inst9 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 15#5))
private def inst10 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 7#3))
private def inst11 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private def inst12 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

structure StateAgrees (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees canRead s.mem m

def store64Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 7#64 then v.extractLsb' 56 8
  else if p = a + 6#64 then v.extractLsb' 48 8
  else if p = a + 5#64 then v.extractLsb' 40 8
  else if p = a + 4#64 then v.extractLsb' 32 8
  else if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (12#5, .Cregidx 2#3, .Cregidx 4#3)) => [⟨false, s.reg 10#5 + 96#64, 8⟩]
  | .Make_instruction_C (.C_LD (10#5, .Cregidx 2#3, .Cregidx 5#3)) => [⟨false, s.reg 10#5 + 80#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 7#3)) => [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (12#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 12#5 (read64Mem s.mem (s.reg 10#5 + 96#64))
  | .Make_instruction_C (.C_LD (10#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 13#5 (read64Mem s.mem (s.reg 10#5 + 80#64))
  | .Make_instruction_C (.C_LI (0#6, .Regidx 15#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 15#5 0#64
  | .Make_instruction_C (.C_LI (0x3f#6, .Regidx 16#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 16#5 0xffffffffffffffff#64
  | .Make_instruction_B (.BTYPE (20#13, .Regidx 16#5, .Regidx 12#5, .BNE)) =>
      if s.reg 12#5 ≠ s.reg 16#5 then { s with pc := s.pc + 20#64 } else { s with pc := s.pc + 4#64 }
  | .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 14#5, .LUI)) =>
      writeRegCpu { s with pc := s.pc + 4#64 } 14#5 0x1dd000#64
  | .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 14#5, .Regidx 14#5, .ADDI)) =>
      writeRegCpu { s with pc := s.pc + 4#64 } 14#5 (s.reg 14#5 + (0xd65#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SLLI (14#6, .Regidx 14#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 14#5 (s.reg 14#5 <<< 14)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 14#5, .Regidx 13#5, .BLTU)) =>
      if (s.reg 13#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 6#64 } else { s with pc := s.pc + 4#64 }
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 14#5, .Regidx 13#5, .BNE)) =>
      if s.reg 13#5 ≠ s.reg 14#5 then { s with pc := s.pc + 6#64 } else { s with pc := s.pc + 4#64 }
  | .Make_instruction_C (.C_LI (1#6, .Regidx 15#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 15#5 1#64
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      { s with pc := s.pc + 2#64, mem := store64Mem s.mem (s.reg 11#5) (s.reg 15#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      writeRegCpu { s with pc := s.pc + 2#64 } 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_inst0 (s : CPU) :
    cpuStep s inst0 = writeRegCpu { s with pc := s.pc + 2#64 } 12#5 (read64Mem s.mem (s.reg 10#5 + 96#64)) := rfl

private theorem cpuStep_inst1 (s : CPU) :
    cpuStep s inst1 = writeRegCpu { s with pc := s.pc + 2#64 } 13#5 (read64Mem s.mem (s.reg 10#5 + 80#64)) := rfl

private theorem cpuStep_inst4 (s : CPU) :
    cpuStep s inst4 = if s.reg 12#5 ≠ s.reg 16#5 then { s with pc := s.pc + 20#64 } else { s with pc := s.pc + 4#64 } := rfl

private theorem cpuStep_inst6 (s : CPU) :
    cpuStep s inst6 = writeRegCpu { s with pc := s.pc + 4#64 } 14#5 (s.reg 14#5 + (0xd65#12 : BitVec 12).signExtend 64) := rfl

private theorem cpuStep_inst7 (s : CPU) :
    cpuStep s inst7 = writeRegCpu { s with pc := s.pc + 2#64 } 14#5 (s.reg 14#5 <<< 14) := rfl

private theorem cpuStep_inst8_false (s : CPU) :
    cpuStep s (inst8 false) = if s.reg 13#5 ≠ s.reg 14#5 then { s with pc := s.pc + 6#64 } else { s with pc := s.pc + 4#64 } := rfl

private theorem cpuStep_inst8_true (s : CPU) :
    cpuStep s (inst8 true) = if (s.reg 13#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 6#64 } else { s with pc := s.pc + 4#64 } := rfl

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      i = inst12 →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      i ≠ inst12 →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hEq₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      exact ⟨rfl, rfl, rfl⟩
    | step hNe₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.symm.trans hEq₁) hNe₂
  | step hNe₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | last hEq₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.trans hEq₂) hNe₁
    | step _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, by rw [hevs]⟩

def HasImage (e : Env) (v : Variant) : Prop :=
  let isElectra := decide (v.imageIdx ≠ 0)
  e.textBytes = 34 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 36 ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < 34, e.cpu.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec) ∧
    e.canRead (e.base + 34#64) 1 = true ∧ e.canRead (e.base + 35#64) 1 = true) ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) : (v.imageIdx ≠ 0) ↔ 5 ≤ fk.number := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hfk <;> decide

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

/-! ## Concrete Decode Proofs -/

private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7130#16).run s = .ok inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6934#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4781#16).run s = .ok inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x587d#16).run s = .ok inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst3
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x01061a63#32).run s = .ok inst4 s := by
  unfold ext_decode encdec_backwards inst4
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x001dd737#32).run s = .ok inst5 s := by
  unfold ext_decode encdec_backwards inst5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0xd6570713#32).run s = .ok inst6 s := by
  unfold ext_decode encdec_backwards inst6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x073a#16).run s = .ok inst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec8 (isElectra : Bool) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (if isElectra then 0x00e6e363#32 else 0x00e69363#32)).run s =
      .ok (inst8 isElectra) s := by
  cases isElectra
  · unfold ext_decode encdec_backwards inst8
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
      run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
      Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl
  · unfold ext_decode encdec_backwards inst8
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
      run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
      Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl

private theorem dec9 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4785#16).run s = .ok inst9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst9
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe19c#16).run s = .ok inst10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst10
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst11 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec12 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Memory, BitVec, and Fetch Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem addr_within_sub {base len off k j : Nat} (hFits : Fits base len)
    (hOff : off + k ≤ len) (hj : j < k) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)]
  omega

private theorem append8_toNat {k : Nat} (hi : BitVec k) (lo : BitVec 8) :
    (hi.append lo).toNat = lo.toNat + 256 * hi.toNat := by
  have heq : hi.append lo = hi +++ lo := rfl
  rw [heq, BitVec.toNat_append]
  let hi' : BitVec (k + 8) := hi.setWidth (k + 8) <<< 8
  let lo' : BitVec (k + 8) := lo.setWidth (k + 8)
  have hMulLe : hi.toNat * 2 ^ 8 + 2 ^ 8 ≤ 2 ^ (k + 8) := by
    have := Nat.mul_le_mul_right (2 ^ 8) (Nat.succ_le_of_lt hi.isLt)
    rw [Nat.succ_mul, ← Nat.pow_add] at this
    exact this
  have hHiToNat : hi'.toNat = hi.toNat <<< 8 := by
    simp only [hi', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact Nat.mod_eq_of_lt (by omega)
  have hLoToNat : lo'.toNat = lo.toNat := by
    simp only [lo', BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hAnd0 : hi' &&& lo' = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    rw [BitVec.getLsbD_and, show (0 : BitVec (k + 8)).getLsbD i = false by simp]
    by_cases h8 : i < 8
    · have : hi'.getLsbD i = false := by simp [hi', BitVec.getLsbD_shiftLeft, h8]
      rw [this, Bool.false_and]
    · have : lo'.getLsbD i = false := by
        have hge := BitVec.getLsbD_of_ge lo i (by omega)
        simp [lo', hiLt, hge]
      rw [this, Bool.and_false]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero hi' lo' hAnd0
  have hOrToNat : (hi' ||| lo').toNat = hi.toNat <<< 8 ||| lo.toNat := by
    rw [BitVec.toNat_or, hHiToNat, hLoToNat]
  have hSumLt : hi.toNat * 2 ^ 8 + lo.toNat < 2 ^ (k + 8) := by
    have h2 := lo.isLt
    have h256 : (2 ^ 8 : Nat) = 256 := by decide
    omega
  rw [← hOrToNat, ← hAdd, BitVec.toNat_add, hHiToNat, hLoToNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hSumLt, show (2 ^ 8 : Nat) = 256 by decide]
  omega

private theorem read64Mem_toNat_eq (m : Lantern.Reference.Memory) (a : Nat) :
    (read64Mem m (addr a)).toNat = u64At m a := by
  have hb (k : Nat) : m (addr a + BitVec.ofNat 64 k) = (byteAt m (a + k)).toBitVec := by
    rw [addr_add_nat]; rfl
  have hb0 : m (addr a) = (byteAt m a).toBitVec := rfl
  have ha2 : a + 1 + 1 = a + 2 := by omega
  have ha3 : a + 2 + 1 = a + 3 := by omega
  have ha4 : a + 3 + 1 = a + 4 := by omega
  have ha5 : a + 4 + 1 = a + 5 := by omega
  have ha6 : a + 5 + 1 = a + 6 := by omega
  have ha7 : a + 6 + 1 = a + 7 := by omega
  simp only [read64Mem, u64At, readLE, Nat.add_zero, Nat.mul_zero, hb0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7,
    ha2, ha3, ha4, ha5, ha6, ha7, append8_toNat, UInt8.toNat_toBitVec]

private theorem holdsU64_store64 (m : Lantern.Reference.Memory) (base : Nat) (hFits : Fits base 8)
    (b : Bool) :
    HoldsU64 (store64Mem m (addr base) (if b then 1#64 else 0#64)) base (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  change u64At (store64Mem m (addr base) (if b then 1#64 else 0#64)) base = if b then 1 else 0
  have heq : ∀ j k : Nat, j < 8 → k < 8 →
      (addr (base + j) = addr base + BitVec.ofNat 64 k ↔ j = k) := by
    intro j k hj hk
    rw [addr_add_nat]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [addr, BitVec.toNat_ofNat] at ht
      have hj1 : base + j < 2 ^ 64 := by unfold Fits at hFits; omega
      have hk1 : base + k < 2 ^ 64 := by unfold Fits at hFits; omega
      rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hk1] at ht
      omega
    · intro h; subst h; rfl
  have hb : ∀ j < 8,
      (byteAt (store64Mem m (addr base) (if b then 1#64 else 0#64)) (base + j)).toNat =
        ((if b then 1#64 else 0#64).extractLsb' (8 * j) 8).toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [byteAt, store64Mem,
        show (addr (base + _) = addr base + 7#64) ↔ _ from heq _ 7 (by omega) (by omega),
        show (addr (base + _) = addr base + 6#64) ↔ _ from heq _ 6 (by omega) (by omega),
        show (addr (base + _) = addr base + 5#64) ↔ _ from heq _ 5 (by omega) (by omega),
        show (addr (base + _) = addr base + 4#64) ↔ _ from heq _ 4 (by omega) (by omega),
        show (addr (base + _) = addr base + 3#64) ↔ _ from heq _ 3 (by omega) (by omega),
        show (addr (base + _) = addr base + 2#64) ↔ _ from heq _ 2 (by omega) (by omega),
        show (addr (base + _) = addr base + 1#64) ↔ _ from heq _ 1 (by omega) (by omega),
        show (addr (base + _) = addr base) ↔ _ from by
          simpa using heq _ 0 (by omega) (by omega)]
      rfl
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  cases b <;> decide

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem int_ofNat_tmod_zero (n k : Nat) (hk : n % k = 0) :
    (Int.ofNat n).tmod (k : Int) = 0 := by
  rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod, hk]; rfl

private theorem is_aligned_paddr_8 (a : Addr) (h : a.toNat % 8 = 0) :
    is_aligned_paddr (.Physaddr a) 8 = true := by
  simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
  exact int_ofNat_tmod_zero a.toNat 8 h

private theorem is_aligned_paddr_k (a : Addr) (k : Nat) (h : a.toNat % k = 0) :
    is_aligned_paddr (.Physaddr a) k = true := by
  simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
  exact int_ofNat_tmod_zero a.toNat k h

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem fetchAt_ok (e : Env) (m : SailMachine) (s : CPU)
    (off : Nat) (hoff : off < 34) (heven : off % 2 = 0)
    (board : ScalarBoard m) (regs : RegistersAgree m s) (ram : RAMAgrees e.canRead s.mem m)
    (hpc : s.pc = e.base + BitVec.ofNat 64 off)
    (hText : e.textBytes = 34) (hBaseAlign : e.base.toNat % 4 = 0) (hWin : RAMWindow e.base 36)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPad34 : e.canRead (e.base + 34#64) 1 = true)
    (hPad35 : e.canRead (e.base + 35#64) 1 = true)
    (hEvenLen : off % 4 = 0 → off + 4 ≤ 36)
    (hOddLen : off % 4 ≠ 0 → off + 4 ≤ 36) :
    (fetch ()).run m = .ok (instructionBits s.mem (e.base + BitVec.ofNat 64 off)) m := by
  have hRegPC : m.regs.get? .PC = some (e.base + BitVec.ofNat 64 off) := by
    rw [← hpc]; exact regs.pc
  have hFit : e.base.toNat + 36 ≤ 2 ^ 64 := hWin.noWrap
  have hPcNat : (e.base + BitVec.ofNat 64 off).toNat = e.base.toNat + off := by
    have hlt1 : off < 2 ^ 64 := by omega
    have hlt2 : e.base.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hHalf : Sail.BitVec.access (e.base + BitVec.ofNat 64 off) 0 = 0#1 :=
    halfwordAddress _ (by rw [hPcNat]; omega)
  have hSpan : ∀ k : Nat, off + k ≤ 36 →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) k = true := by
    intro k hk
    apply canReadSpan_of
    intro j hj
    have hAdd : e.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = e.base + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAdd]
    by_cases hlt34 : off + j < 34
    · apply hImgRead
      show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 (off + j))
      rw [hText]
      unfold Within
      have h1 : off + j < 2 ^ 64 := by omega
      have h2 : e.base.toNat + (off + j) < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      omega
    · rcases (by omega : off + j = 34 ∨ off + j = 35) with heq | heq <;>
      · rw [heq]; first | exact hPad34 | exact hPad35
  refine fetch_RAM m s.mem (e.base + BitVec.ofNat 64 off) hRegPC hHalf board.compressed
    board.bare ram ?_ ?_ ?_
  · intro hAligned
    have hoff4 : off % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat, beq_iff_eq] at hAligned
      rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod] at hAligned
      have hmod : (e.base.toNat + off) % 4 = 0 := Int.ofNat.inj hAligned
      omega
    have h4 := hEvenLen hoff4
    have hWin4 := hWin.offset (k := off) (size := 4) h4 (by decide)
    have hAl4 := is_aligned_paddr_k (e.base + BitVec.ofNat 64 off) 4 (by rw [hPcNat]; omega)
    exact ⟨board.physical hWin4 hAl4 (Or.inr (Or.inr rfl)), (board.ordinary hWin4).1, hSpan 4 h4⟩
  · intro _
    have h2 : off + 2 ≤ 36 := by omega
    have hWin2 := hWin.offset (k := off) (size := 2) h2 (by decide)
    have hAl2 := is_aligned_paddr_k (e.base + BitVec.ofNat 64 off) 2 (by rw [hPcNat]; omega)
    exact ⟨board.physical hWin2 hAl2 (Or.inr (Or.inr rfl)), (board.ordinary hWin2).1, hSpan 2 h2⟩
  · intro hNotAligned _
    have hoff4 : off % 4 ≠ 0 := by
      intro h0
      have hAlV : is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true := by
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat, beq_iff_eq]
        exact int_ofNat_tmod_zero (e.base.toNat + off) 4 (by omega)
      rw [hAlV] at hNotAligned
      exact absurd hNotAligned (by decide)
    have h4 := hOddLen hoff4
    have h2 : (off + 2) + 2 ≤ 36 := by omega
    have hWin2 := hWin.offset (k := off + 2) (size := 2) h2 (by decide)
    have hPc2 : e.base + BitVec.ofNat 64 off + 2#64 = e.base + BitVec.ofNat 64 (off + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hPc2Nat : (e.base + BitVec.ofNat 64 off + 2#64).toNat = e.base.toNat + (off + 2) := by
      rw [hPc2, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + (off + 2) < 2 ^ 64)]
    have hAl2 := is_aligned_paddr_k (e.base + BitVec.ofNat 64 off + 2#64) 2 (by rw [hPc2Nat]; omega)
    have hSpan2 : canReadSpan e.canRead (e.base + BitVec.ofNat 64 off + 2#64) 2 = true := by
      rw [hPc2]
      apply canReadSpan_of
      intro j hj
      have hAdd : e.base + BitVec.ofNat 64 (off + 2) + BitVec.ofNat 64 j =
          e.base + BitVec.ofNat 64 (off + 2 + j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hAdd]
      by_cases hlt34 : off + 2 + j < 34
      · apply hImgRead
        show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 (off + 2 + j))
        rw [hText]; unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : e.base.toNat + (off + 2 + j) < 2 ^ 64)]
        omega
      · rcases (by omega : off + 2 + j = 34 ∨ off + 2 + j = 35) with heq | heq <;>
        · rw [heq]; first | exact hPad34 | exact hPad35
    rw [← hPc2] at hWin2
    refine ⟨board.physical hWin2 hAl2 (Or.inr (Or.inr rfl)), (board.ordinary hWin2).1, hSpan2⟩

private theorem read16Mem_code (s : CPU) (base : Addr) (off : Nat) (isElectra : Bool)
    (hoff : off + 1 < 34)
    (hMem : ∀ i < 34, s.mem (base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec) :
    read16Mem s.mem (base + BitVec.ofNat 64 off) =
      (((linkedBytes isElectra)[off + 1]!.toBitVec).append ((linkedBytes isElectra)[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32Mem_code (s : CPU) (base : Addr) (off : Nat) (isElectra : Bool)
    (hoff : off + 3 < 34)
    (hMem : ∀ i < 34, s.mem (base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec) :
    read32Mem s.mem (base + BitVec.ofNat 64 off) =
      (((((linkedBytes isElectra)[off + 3]!.toBitVec).append ((linkedBytes isElectra)[off + 2]!.toBitVec)).append
        ((linkedBytes isElectra)[off + 1]!.toBitVec)).append ((linkedBytes isElectra)[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) (by omega)
  have h2 := hMem (off + 2) (by omega)
  have h3 := hMem (off + 3) hoff
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem cpuPut_advance_comm (s : CPU) (n : Nat) (d : Reg) (v : Addr) :
    writeRegCpu ({ s with pc := s.pc + BitVec.ofNat 64 n }) d v =
      { writeRegCpu s d v with pc := s.pc + BitVec.ofNat 64 n } := by
  by_cases hd : d = 0#5 <;> simp [writeRegCpu, hd]




private theorem mask_not0_bit :
    ∀ j : Fin 64, j.val ≠ 0 → (18446744073709551614#64 : BitVec 64)[j.val] = true := by
  decide

private theorem writeGpr_mem (m : SailMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).mem = m.mem := by
  unfold writeGpr; split <;> rfl

private theorem mem_eq_of_store64_ram_eq (canRead : Addr → Nat → Bool)
    (mem : Lantern.Reference.Memory) (mBefore mAfter : SailMachine)
    (base : Addr) (v : BitVec 64)
    (hCan : ∀ j < 8, canRead (base + BitVec.ofNat 64 j) 1 = true)
    (hBefore : RAMAgrees canRead mem mBefore)
    (hAfter : RAMAgrees canRead (store64Mem mem base v) mAfter)
    (hMemEq : mAfter.mem = mBefore.mem) :
    store64Mem mem base v = mem := by
  funext p
  by_cases hp : ∃ j < 8, p = base + BitVec.ofNat 64 j
  · rcases hp with ⟨j, hj, rfl⟩
    have h1 := hAfter (base + BitVec.ofNat 64 j) (hCan j hj)
    have h2 := hBefore (base + BitVec.ofNat 64 j) (hCan j hj)
    rw [hMemEq, h2] at h1
    exact Option.some.inj h1.symm
  · have hne : ∀ j < 8, p ≠ base + BitVec.ofNat 64 j := fun j hj heq => hp ⟨j, hj, heq⟩
    simp only [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega),
      hne 4 (by omega), hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
      by simpa using hne 0 (by omega), ite_false]

private theorem lp64dPreserved_ne_10 {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 10#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega

private theorem lp64dPreserved_ne_branch {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem access0_eq_zero_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hx0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    exact decide_eq_false (by omega)
  simp [Sail.BitVec.access, hx0]

private theorem readLE_congr {k base : Nat} {m₁ m₂ : Lantern.Reference.Memory}
    (hb : ∀ j < k, byteAt m₁ (base + j) = byteAt m₂ (base + j)) :
    readLE m₁ base k = readLE m₂ base k := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readLE]
    have h0 : byteAt m₁ base = byteAt m₂ base := by simpa using hb 0 (by omega)
    have ht := ih (base := base + 1) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hb (j + 1) (by omega)
    rw [h0, ht]

/-! ## Shared Tail (`0x1c -> 0x1e -> 0x20`: `c.sd a5, 0(a1)`, `c.li a0, 0`, `c.jr ra`) -/

private theorem exec_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (isElectra : Bool)
    (htext : e.textBytes = 34) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hWinCode : RAMWindow e.base 36) (hBaseAlign : e.base.toNat % 4 = 0)
    (hPad34 : e.canRead (e.base + 34#64) 1 = true)
    (hPad35 : e.canRead (e.base + 35#64) 1 = true)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (mT : SailMachine) (sT : CPU)
    (hBT : ScalarBoard mT) (hVT : StateAgrees e.canRead mT sT)
    (hPcT : sT.pc = e.base + BitVec.ofNat 64 28)
    (hA1T : sT.reg 11#5 = addr a.out)
    (hA5T : sT.reg 15#5 = (if eligibleBool m a then 1#64 else 0#64))
    (hR1T : sT.reg 1#5 = e.cpu.reg 1#5)
    (hR2T : sT.reg 2#5 = e.cpu.reg 2#5)
    (hPresT : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hMemT : ∀ p, sT.mem p = m p)
    (hCodeT : ∀ i < 34, sT.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec) :
    ∃ evs ms f, SailWalk e.canRead mT sT ms f evs ∧
      evs = [⟨e.base + 28#64, e.cpu.reg 2#5, [⟨true, addr a.out, 8⟩], none⟩,
             ⟨e.base + 30#64, e.cpu.reg 2#5, [], none⟩,
             ⟨e.base + 32#64, e.cpu.reg 2#5, [], none⟩] ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      HoldsU64 f.mem a.out (if eligibleBool m a then 1 else 0) := by
  rcases hEnt with ⟨_, _, hOAlign, hOFits, _⟩
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj
  have hOutCan : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).1
  have hWinOut : RAMWindow (addr a.out) 8 :=
    ramWindow8_of (by unfold Fits at hOFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin hOutCan
  have hAlOut : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hOFits; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
    exact hOAlign
  -- Step 10 (off 28): c.sd a5, 0(a1) -> 0xe19c#16
  have hF10 : (fetch ()).run mT = .ok (.F_RVC 0xe19c#16) mT := by
    have hf := fetchAt_ok e mT sT 28 (by decide) (by decide) hBT hVT.regs hVT.ram hPcT
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr16 := read16Mem_code sT e.base 28 isElectra (by decide) hCodeT
    have hb16 : (((linkedBytes isElectra)[29]!.toBitVec).append ((linkedBytes isElectra)[28]!.toBitVec)) =
        0xe19c#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0xe19c#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next10 := setNextPC mT (sT.pc + 2#64)
  have hBN10 : ScalarBoard next10 := hBT.of_system (SystemRegistersAgree.setNextPC mT _)
  have hVN10 : RegistersAgree next10 sT := hVT.regs.next _
  have hRN10 : RAMAgrees e.canRead sT.mem next10 := hVT.ram.of_mem_eq rfl
  have ha10 : sT.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by simp [hA1T]
  have hExec10 := execute_STORE8_RAM next10 sT 15#5 11#5 0#12 hBN10.bare hVN10 hRN10
    (by rw [ha10]; exact scalarDataRAM8_of_aligned next10 _ hBN10.security hAlOut)
    (by rw [ha10]; exact hBN10.physical hWinOut (is_aligned_paddr_8 _ hAlOut) (Or.inr (Or.inl rfl)))
    (by rw [ha10]; exact (hBN10.ordinary hWinOut).2)
  obtain ⟨m10raw, hRun10, hRegs10, hRam10raw⟩ := hExec10
  rw [ha10, hA5T] at hRam10raw
  let resBit : BitVec 64 := if eligibleBool m a then 1#64 else 0#64
  let s11 : CPU := { sT with pc := sT.pc + 2#64, mem := store64Mem sT.mem (addr a.out) resBit }
  let m11 := setPC m10raw (sT.pc + 2#64)
  have hTarget10 : m10raw.regs.get? .nextPC = some (sT.pc + 2#64) := by
    rw [hRegs10]; exact lookup_setNextPC mT _
  have hExp10 : (executeSupported inst10).run next10 =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 15#5, .Regidx 11#5, 8)))) next10 := rfl
  have hRun10' : (executeSupported (.Make_instruction_S (.STORE (0#12, .Regidx 15#5, .Regidx 11#5, 8)))).run next10 =
      .ok (.Retire_Success ()) m10raw := by
    simpa [executeSupported, executeScalar] using hRun10
  have hStep10 : stepScalar.run mT = .ok (some inst10) m11 :=
    run_stepScalar_rvc mT m11 0xe19c#16 inst10 hF10 hBT.compressed (dec10 mT hBT)
      (run_retireScalar_expanded mT m10raw sT hVT.regs 2 inst10 _ (sT.pc + 2#64) hExp10 hRun10' hTarget10)
  have hB11 : ScalarBoard m11 := hBT.of_system
    (((SystemRegistersAgree.setNextPC mT _).trans (fun _ _ => by rw [hRegs10])).trans
      (SystemRegistersAgree.setPC m10raw _))
  have hV11 : StateAgrees e.canRead m11 s11 := by
    refine ⟨?_, ?_⟩
    · have hReg10' : RegistersAgree m10raw sT :=
        ⟨hRegs10 ▸ hVN10.pc, fun r => by simpa [readGpr, hRegs10] using hVN10.gprs r⟩
      have hReg11 := hReg10'.setPC (sT.pc + 2#64)
      refine ⟨by simpa [s11] using hReg11.pc, fun r => ?_⟩
      simpa [s11, CPU.reg] using hReg11.gprs r
    · refine RAMAgrees.of_mem_eq (before := m10raw) ?_ rfl
      intro p hp
      rw [show s11.mem = store64Mem sT.mem (addr a.out) resBit from rfl]
      exact hRam10raw p hp
  have hPc11 : s11.pc = e.base + BitVec.ofNat 64 30 := by
    rw [show s11.pc = sT.pc + 2#64 from rfl, hPcT, BitVec.add_assoc]; rfl
  have hCode11 : ∀ i < 34, s11.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi
    have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart (e.base + BitVec.ofNat 64 i) hw
      show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      rw [htext]; unfold Within
      have h1 : i < 2 ^ 64 := by omega
      have h2 : e.base.toNat + i < 2 ^ 64 := by have := hWinCode.noWrap; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      omega
    have heq_lt : ∀ j < 8, e.base + BitVec.ofNat 64 i ≠ addr a.out + BitVec.ofNat 64 j := by
      intro j hj heq
      apply hNotW; rw [heq]; exact addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj
    have hs11m : s11.mem (e.base + BitVec.ofNat 64 i) = sT.mem (e.base + BitVec.ofNat 64 i) := by
      simp only [s11, store64Mem, heq_lt 7 (by omega), heq_lt 6 (by omega), heq_lt 5 (by omega),
        heq_lt 4 (by omega), heq_lt 3 (by omega), heq_lt 2 (by omega), heq_lt 1 (by omega),
        by simpa using heq_lt 0 (by omega), ite_false]
    rw [hs11m]; exact hCodeT i hi
  -- Step 11 (off 30): c.li a0, 0 -> 0x4501#16
  have hF11 : (fetch ()).run m11 = .ok (.F_RVC 0x4501#16) m11 := by
    have hf := fetchAt_ok e m11 s11 30 (by decide) (by decide) hB11 hV11.regs hV11.ram hPc11
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun h => absurd h (by decide)) (fun _ => by decide)
    have hr16 := read16Mem_code s11 e.base 30 isElectra (by decide) hCode11
    have hb16 : (((linkedBytes isElectra)[31]!.toBitVec).append ((linkedBytes isElectra)[30]!.toBitVec)) =
        0x4501#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x4501#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next11 := setNextPC m11 (s11.pc + 2#64)
  have hVN11 : RegistersAgree next11 s11 := hV11.regs.next _
  have hExp11 : (executeSupported inst11).run next11 =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) next11 := rfl
  have hExec11 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run next11 =
      .ok (.Retire_Success ()) (writeGpr next11 10#5 0#64) := by
    have hi := exec_ITYPE next11 s11 hVN11 0#12 0#5 10#5 .ADDI
    have hs0 : s11.reg 0#5 = 0#64 := by simp [CPU.reg]
    simpa [hs0] using hi
  let s12 : CPU := writeRegCpu { s11 with pc := s11.pc + 2#64 } 10#5 0#64
  let m12 := setPC (writeGpr next11 10#5 0#64) (s11.pc + 2#64)
  have hTarget11 : (writeGpr next11 10#5 0#64).regs.get? .nextPC = some (s11.pc + 2#64) :=
    (lookup_writeGpr_nextPC next11 10#5 0#64).trans (lookup_setNextPC m11 _)
  have hStep11 : stepScalar.run m11 = .ok (some inst11) m12 :=
    run_stepScalar_rvc m11 m12 0x4501#16 inst11 hF11 hB11.compressed (dec11 m11 hB11)
      (run_retireScalar_expanded m11 _ s11 hV11.regs 2 inst11 _ (s11.pc + 2#64) hExp11 hExec11 hTarget11)
  have hB12 : ScalarBoard m12 := hB11.of_system
    (((SystemRegistersAgree.setNextPC m11 _).trans (SystemRegistersAgree.writeGpr next11 10#5 0#64)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV12 : StateAgrees e.canRead m12 s12 := by
    refine ⟨?_, ?_⟩
    · rw [show s12 = writeRegCpu { s11 with pc := s11.pc + 2#64 } 10#5 0#64 from rfl,
          cpuPut_advance_comm]
      exact (hVN11.writeGpr 10#5 0#64).setPC (s11.pc + 2#64)
    · have hM12 : m12.mem = m11.mem := rfl
      have hS12M : s12.mem = s11.mem := by simp [s12, writeRegCpu]
      rw [hS12M]; exact hV11.ram.of_mem_eq hM12
  have hPc12 : s12.pc = e.base + BitVec.ofNat 64 32 := by
    have hpc' : s12.pc = s11.pc + 2#64 := by simp [s12, writeRegCpu]
    rw [hpc', hPc11, BitVec.add_assoc]; rfl
  have hS12M : s12.mem = s11.mem := by simp [s12, writeRegCpu]
  have hCode12 : ∀ i < 34, s12.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS12M]; exact hCode11 i hi
  -- Step 12 (off 32): c.jr ra -> 0x8082#16
  have hF12 : (fetch ()).run m12 = .ok (.F_RVC 0x8082#16) m12 := by
    have hf := fetchAt_ok e m12 s12 32 (by decide) (by decide) hB12 hV12.regs hV12.ram hPc12
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr16 := read16Mem_code s12 e.base 32 isElectra (by decide) hCode12
    have hb16 : (((linkedBytes isElectra)[33]!.toBitVec).append ((linkedBytes isElectra)[32]!.toBitVec)) =
        0x8082#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x8082#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next12 := setNextPC m12 (s12.pc + 2#64)
  have hBN12 : ScalarBoard next12 := hB12.of_system (SystemRegistersAgree.setNextPC m12 _)
  have hVN12 : RegistersAgree next12 s12 := hV12.regs.next _
  let exp12 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hzreg : zreg = .Regidx 0#5 := rfl
  have hExp12 : (executeSupported inst12).run next12 = .ok (.ExecuteAs exp12) next12 := by
    simp [executeSupported, executeScalar, inst12, exp12, zeros]
  have hS12R1 : s12.reg 1#5 = e.cpu.reg 1#5 := by
    have hr := reg_writeRegCpu_other { s11 with pc := s11.pc + 2#64 } (r := 10#5) (r' := 1#5) (by decide) 0#64
    simpa [s12, s11] using hr.trans hR1T
  have hRa1 : (e.cpu.reg 1#5).toNat % 2 = 0 := by simpa using hAdm.raEven
  have hAlJ : Sail.BitVec.access (s12.reg 1#5) 0 = 0#1 := by
    rw [hS12R1]; exact access0_eq_zero_of_even _ hRa1
  have hUpdJ : Sail.BitVec.update (s12.reg 1#5) 0 0#1 = e.cpu.reg 1#5 := by
    rw [hS12R1]
    have hx0 : (e.cpu.reg 1#5)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange']
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [hx0]
    · simp [BitVec.getLsbD_eq_getElem hi, mask_not0_bit ⟨i, hi⟩ hi0]
  let m12next := setNextPC next12 (e.cpu.reg 1#5)
  have hExec12 : (executeSupported exp12).run next12 = .ok (.Retire_Success ()) m12next := by
    have hnext : next12.regs.get? .nextPC = some (s12.pc + 2#64) := lookup_setNextPC m12 _
    have hCf : (currentlyEnabled .Ext_Zicfilp).run next12 = .ok false next12 := run_zicfilp_off next12 hBN12.bare
    simp [executeSupported, executeScalar, execute_JALR, exp12, update_elp_state,
      hCf, get_next_pc, run_readRegister next12 hnext,
      run_readGpr next12 s12 hVN12 1#5, sign_extend, Sail.BitVec.signExtend, hUpdJ,
      run_jump_to next12 (e.cpu.reg 1#5) hBN12.bare (hS12R1 ▸ hAlJ), run_map,
      run_writeGpr m12next 0#5 (s12.pc + 2#64), hzreg, writeGpr, m12next]
  let m13 := setPC m12next (e.cpu.reg 1#5)
  let s13 : CPU := { s12 with pc := e.cpu.reg 1#5 }
  have hTarget12 : m12next.regs.get? .nextPC = some (e.cpu.reg 1#5) :=
    lookup_setNextPC next12 _
  have hStep12 : stepScalar.run m12 = .ok (some inst12) m13 :=
    run_stepScalar_rvc m12 m13 0x8082#16 inst12 hF12 hB12.compressed (dec12 m12 hB12)
      (run_retireScalar_expanded m12 m12next s12 hV12.regs 2 inst12 exp12 (e.cpu.reg 1#5) hExp12 hExec12 hTarget12)
  have hV13 : StateAgrees e.canRead m13 s13 :=
    ⟨(hVN12.next (e.cpu.reg 1#5)).setPC (e.cpu.reg 1#5),
     by have hS13M : s13.mem = s12.mem := rfl
        have hM13 : m13.mem = m12.mem := rfl
        rw [hS13M, hS12M]; exact hV11.ram.of_mem_eq hM13⟩
  have hS11sp : s11.reg 2#5 = e.cpu.reg 2#5 := hR2T
  have hS12sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
    have hr := reg_writeRegCpu_other { s11 with pc := s11.pc + 2#64 } (r := 10#5) (r' := 2#5) (by decide) 0#64
    exact hr.trans hR2T
  have hCpu10 : s11 = cpuStep sT inst10 := by
    simp [s11, cpuStep, inst10, hA1T, hA5T, resBit]
  have hCpu11 : s12 = cpuStep s11 inst11 := rfl
  have hCpu12 : s13 = cpuStep s12 inst12 := by
    change { s12 with pc := e.cpu.reg 1#5 } = { s12 with pc := s12.reg 1#5 &&& ~~~(1 : Addr) }
    rw [hS12R1, mask1_eq_of_even _ hRa1]
  have hRunAll : SailWalk e.canRead mT sT m13 s13
      [⟨e.base + 28#64, e.cpu.reg 2#5, [⟨true, addr a.out, 8⟩], none⟩,
       ⟨e.base + 30#64, e.cpu.reg 2#5, [], none⟩,
       ⟨e.base + 32#64, e.cpu.reg 2#5, [], none⟩] := by
    have hEv10 : (⟨sT.pc, sT.reg 2#5, dataAccessesAt sT inst10, none⟩ : Event) =
        ⟨e.base + 28#64, e.cpu.reg 2#5, [⟨true, addr a.out, 8⟩], none⟩ := by
      simp [hPcT, hR2T, dataAccessesAt, inst10, hA1T]
    have hEv11 : (⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 inst11, none⟩ : Event) =
        ⟨e.base + 30#64, e.cpu.reg 2#5, [], none⟩ := by
      simp [hPc11, hS11sp, dataAccessesAt, inst11]
    have hEv12 : (⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 inst12, none⟩ : Event) =
        ⟨e.base + 32#64, e.cpu.reg 2#5, [], none⟩ := by
      simp [hPc12, hS12sp, dataAccessesAt, inst12]
    rw [← hEv10, ← hEv11, ← hEv12]
    exact .step (by simp [inst10, inst12]) hStep10 hCpu10 hV11
      (.step (by simp [inst11, inst12]) hStep11 hCpu11 hV12
        (.last rfl hStep12 hCpu12 hV13))
  have hX10 : (s13.reg 10#5).toNat = Status.OK := by
    have h12 : s12.reg 10#5 = 0#64 := reg_writeRegCpu_self { s11 with pc := s11.pc + 2#64 } (r := 10#5) (by decide) 0#64
    have h13 : s13.reg 10#5 = s12.reg 10#5 := rfl
    rw [h13, h12]; decide
  have hRet : Returned e ⟨m13, s13⟩ := by
    refine ⟨rfl, fun r hr => ?_⟩
    have hne10 := lp64dPreserved_ne_10 hr
    have h13 : s13.reg (BitVec.ofNat 5 r) = s12.reg (BitVec.ofNat 5 r) := rfl
    have h12 : s12.reg (BitVec.ofNat 5 r) = s11.reg (BitVec.ofNat 5 r) :=
      reg_writeRegCpu_other { s11 with pc := s11.pc + 2#64 } hne10 0#64
    rw [h13, h12]; exact hPresT r hr
  have hUnch : ∀ p, ¬spec.writable m a p → s13.mem p = m p := by
    intro p hp
    have hne : ∀ j < 8, p ≠ addr a.out + BitVec.ofNat 64 j := fun j hj heq => by
      apply hp; rw [heq]; exact hOutWrite j hj
    have hs11eq : s11.mem p = sT.mem p := by
      simp only [s11, store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega),
        hne 4 (by omega), hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
        by simpa using hne 0 (by omega), ite_false]
    change s12.mem p = m p
    rw [hS12M, hs11eq, hMemT p]
  have hOut : HoldsU64 s13.mem a.out (if eligibleBool m a then 1 else 0) := by
    change HoldsU64 s12.mem a.out _
    rw [hS12M]
    exact holdsU64_store64 sT.mem a.out hOFits (eligibleBool m a)
  exact ⟨_, m13, s13, hRunAll, rfl, hX10, hRet, hUnch, hOut⟩

/-! ## Balance Check (`0x0c -> 0x1c`: `lui`, `addi`, `c.slli`, `bltu`/`bne`, optional `c.li`) -/

set_option maxHeartbeats 800000 in
private theorem exec_bal_check (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (isElectra : Bool)
    (hForkEq : isElectra = decide (5 ≤ a.fork.number))
    (htext : e.textBytes = 34) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hWinCode : RAMWindow e.base 36) (hBaseAlign : e.base.toNat % 4 = 0)
    (hPad34 : e.canRead (e.base + 34#64) 1 = true)
    (hPad35 : e.canRead (e.base + 35#64) 1 = true)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m5 : SailMachine) (s5 : CPU)
    (hB5 : ScalarBoard m5) (hV5 : StateAgrees e.canRead m5 s5)
    (hPc5 : s5.pc = e.base + BitVec.ofNat 64 12)
    (hA1_5 : s5.reg 11#5 = addr a.out)
    (hA3_5 : s5.reg 13#5 = read64Mem m (addr (a.validator + 80)))
    (hA5_5 : s5.reg 15#5 = 0#64)
    (hEligTrue : u64At m (a.validator + 96) = 2 ^ 64 - 1)
    (hR1_5 : s5.reg 1#5 = e.cpu.reg 1#5)
    (hR2_5 : s5.reg 2#5 = e.cpu.reg 2#5)
    (hPres5 : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hMem5 : ∀ p, s5.mem p = m p)
    (hCode5 : ∀ i < 34, s5.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec) :
    ∃ evs ms f, SailWalk e.canRead m5 s5 ms f evs ∧
      (evs.length = 7 ∨ evs.length = 8) ∧
      (evs.length = if (if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                        else u64At m (a.validator + 80) = 32000000000) then 8 else 7) ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      HoldsU64 f.mem a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        acc.write = true ∧ Within a.out 8 p) ∧
      (((evs.flatMap Event.accesses).filter fun acc => acc.write == false).flatMap DataAccess.addresses) = [] ∧
      (((evs.flatMap Event.accesses).filter fun acc => acc.write == true).flatMap DataAccess.addresses) =
        DataAccess.addresses ⟨true, addr a.out, 8⟩ ∧
      (evs.filterMap fun ev => ev.target.map e.calleeName) = [] := by
  have hOFits := hEnt.2.2.2.1
  -- Step 5 (off 12): lui a4, 0x1dd -> 0x001dd737#32
  have hF5 : (fetch ()).run m5 = .ok (.F_Base 0x001dd737#32) m5 := by
    have hf := fetchAt_ok e m5 s5 12 (by decide) (by decide) hB5 hV5.regs hV5.ram hPc5
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr32 := read32Mem_code s5 e.base 12 isElectra (by decide) hCode5
    have hr16 := read16Mem_code s5 e.base 12 isElectra (by decide) hCode5
    have hb32 : (((((linkedBytes isElectra)[15]!.toBitVec).append ((linkedBytes isElectra)[14]!.toBitVec)).append
        ((linkedBytes isElectra)[13]!.toBitVec)).append ((linkedBytes isElectra)[12]!.toBitVec)) =
        0x001dd737#32 := by cases isElectra <;> decide
    have hb16 : (((linkedBytes isElectra)[13]!.toBitVec).append ((linkedBytes isElectra)[12]!.toBitVec)) =
        0xd737#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0xd737#16 = false := by decide
    simp only [Nat.reduceAdd] at hr16 hr32
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc, hr32, hb32] at hf
    simpa using hf
  let next5 := setNextPC m5 (s5.pc + 4#64)
  have hVN5 : RegistersAgree next5 s5 := hV5.regs.next _
  have hExec5 : (executeSupported inst5).run next5 =
      .ok (.Retire_Success ()) (writeGpr next5 14#5 0x1dd000#64) := by
    have hl := exec_LUI next5 s5 hVN5 0x001dd#20 14#5
    have hv : ((0x001dd#20 ++ 0#12 : BitVec 32).signExtend 64) = 0x1dd000#64 := by decide
    simpa [inst5, hv] using hl
  let s6 : CPU := writeRegCpu { s5 with pc := s5.pc + 4#64 } 14#5 0x1dd000#64
  let m6 := setPC (writeGpr next5 14#5 0x1dd000#64) (s5.pc + 4#64)
  have hTarget5 : (writeGpr next5 14#5 0x1dd000#64).regs.get? .nextPC = some (s5.pc + 4#64) :=
    (lookup_writeGpr_nextPC next5 14#5 _).trans (lookup_setNextPC m5 _)
  have hStep5 : stepScalar.run m5 = .ok (some inst5) m6 :=
    run_stepScalar_base m5 m6 0x001dd737#32 inst5 hF5 (dec5 m5 hB5)
      (run_retireScalar m5 _ s5 hV5.regs 4 inst5 (s5.pc + 4#64) hExec5 hTarget5)
  have hB6 : ScalarBoard m6 := hB5.of_system
    (((SystemRegistersAgree.setNextPC m5 _).trans (SystemRegistersAgree.writeGpr next5 14#5 _)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV6 : StateAgrees e.canRead m6 s6 := by
    refine ⟨?_, ?_⟩
    · rw [show s6 = writeRegCpu { s5 with pc := s5.pc + 4#64 } 14#5 _ from rfl, cpuPut_advance_comm]
      exact (hVN5.writeGpr 14#5 _).setPC (s5.pc + 4#64)
    · have hS6M : s6.mem = s5.mem := by simp [s6, writeRegCpu]
      rw [hS6M]; exact hV5.ram.of_mem_eq (by simp [m6, setPC, writeGpr_mem, next5, setNextPC])
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 16 := by
    have hpc' : s6.pc = s5.pc + 4#64 := by simp [s6, writeRegCpu]
    rw [hpc', hPc5, BitVec.add_assoc]; rfl
  have hS6M : s6.mem = s5.mem := by simp [s6, writeRegCpu]
  have hCode6 : ∀ i < 34, s6.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS6M]; exact hCode5 i hi
  -- Step 6 (off 16): addi a4, a4, -0x29b -> 0xd6570713#32
  have hF6 : (fetch ()).run m6 = .ok (.F_Base 0xd6570713#32) m6 := by
    have hf := fetchAt_ok e m6 s6 16 (by decide) (by decide) hB6 hV6.regs hV6.ram hPc6
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr32 := read32Mem_code s6 e.base 16 isElectra (by decide) hCode6
    have hr16 := read16Mem_code s6 e.base 16 isElectra (by decide) hCode6
    have hb32 : (((((linkedBytes isElectra)[19]!.toBitVec).append ((linkedBytes isElectra)[18]!.toBitVec)).append
        ((linkedBytes isElectra)[17]!.toBitVec)).append ((linkedBytes isElectra)[16]!.toBitVec)) =
        0xd6570713#32 := by cases isElectra <;> decide
    have hb16 : (((linkedBytes isElectra)[17]!.toBitVec).append ((linkedBytes isElectra)[16]!.toBitVec)) =
        0x0713#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x0713#16 = false := by decide
    simp only [Nat.reduceAdd] at hr16 hr32
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc, hr32, hb32] at hf
    simpa using hf
  let next6 := setNextPC m6 (s6.pc + 4#64)
  have hVN6 : RegistersAgree next6 s6 := hV6.regs.next _
  have hA4_6 : s6.reg 14#5 = 0x1dd000#64 :=
    reg_writeRegCpu_self { s5 with pc := s5.pc + 4#64 } (r := 14#5) (by decide) _
  have hExec6 : (executeSupported inst6).run next6 =
      .ok (.Retire_Success ()) (writeGpr next6 14#5 0x1dcd65#64) := by
    have hi := exec_ITYPE next6 s6 hVN6 0xd65#12 14#5 14#5 .ADDI
    have hAdd6 : (0x1dd000#64 : BitVec 64) + (0xd65#12 : BitVec 12).signExtend 64 = 0x1dcd65#64 := by decide
    have hv : s6.reg 14#5 + (0xd65#12 : BitVec 12).signExtend 64 = 0x1dcd65#64 := by
      rw [hA4_6]; exact hAdd6
    change (executeSupported (.Make_instruction_I (.ITYPE (0xd65#12, .Regidx 14#5, .Regidx 14#5, .ADDI)))).run next6 = _
    dsimp only at hi; rw [hv] at hi; exact hi
  let s7 : CPU := writeRegCpu { s6 with pc := s6.pc + 4#64 } 14#5 0x1dcd65#64
  let m7 := setPC (writeGpr next6 14#5 0x1dcd65#64) (s6.pc + 4#64)
  have hTarget6 : (writeGpr next6 14#5 0x1dcd65#64).regs.get? .nextPC = some (s6.pc + 4#64) :=
    (lookup_writeGpr_nextPC next6 14#5 _).trans (lookup_setNextPC m6 _)
  have hStep6 : stepScalar.run m6 = .ok (some inst6) m7 :=
    run_stepScalar_base m6 m7 0xd6570713#32 inst6 hF6 (dec6 m6 hB6)
      (run_retireScalar m6 _ s6 hV6.regs 4 inst6 (s6.pc + 4#64) hExec6 hTarget6)
  have hB7 : ScalarBoard m7 := hB6.of_system
    (((SystemRegistersAgree.setNextPC m6 _).trans (SystemRegistersAgree.writeGpr next6 14#5 _)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV7 : StateAgrees e.canRead m7 s7 := by
    refine ⟨?_, ?_⟩
    · rw [show s7 = writeRegCpu { s6 with pc := s6.pc + 4#64 } 14#5 _ from rfl, cpuPut_advance_comm]
      exact (hVN6.writeGpr 14#5 _).setPC (s6.pc + 4#64)
    · have hS7M : s7.mem = s6.mem := by simp [s7, writeRegCpu]
      rw [hS7M]; exact hV6.ram.of_mem_eq (by simp [m7, setPC, writeGpr_mem, next6, setNextPC])
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 20 := by
    have hpc' : s7.pc = s6.pc + 4#64 := by simp [s7, writeRegCpu]
    rw [hpc', hPc6, BitVec.add_assoc]; rfl
  have hS7M : s7.mem = s6.mem := by simp [s7, writeRegCpu]
  have hCode7 : ∀ i < 34, s7.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS7M]; exact hCode6 i hi
  -- Step 7 (off 20): c.slli a4, 14 -> 0x073a#16
  have hF7 : (fetch ()).run m7 = .ok (.F_RVC 0x073a#16) m7 := by
    have hf := fetchAt_ok e m7 s7 20 (by decide) (by decide) hB7 hV7.regs hV7.ram hPc7
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr16 := read16Mem_code s7 e.base 20 isElectra (by decide) hCode7
    have hb16 : (((linkedBytes isElectra)[21]!.toBitVec).append ((linkedBytes isElectra)[20]!.toBitVec)) =
        0x073a#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x073a#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next7 := setNextPC m7 (s7.pc + 2#64)
  have hVN7 : RegistersAgree next7 s7 := hV7.regs.next _
  have hA4_7 : s7.reg 14#5 = 0x1dcd65#64 :=
    reg_writeRegCpu_self { s6 with pc := s6.pc + 4#64 } (r := 14#5) (by decide) _
  have hExp7 : (executeSupported inst7).run next7 =
      .ok (.ExecuteAs (.Make_instruction_S (.SHIFTIOP (14#6, .Regidx 14#5, .Regidx 14#5, .SLLI)))) next7 := rfl
  have hExec7 : (executeSupported (.Make_instruction_S (.SHIFTIOP (14#6, .Regidx 14#5, .Regidx 14#5, .SLLI)))).run next7 =
      .ok (.Retire_Success ()) (writeGpr next7 14#5 32000000000#64) := by
    have hs := exec_SHIFTIOP next7 s7 hVN7 14#6 14#5 14#5 .SLLI
    have hSh7 : (0x1dcd65#64 : BitVec 64) <<< (14#6 : BitVec 6).toNat = 32000000000#64 := by decide
    have hv : s7.reg 14#5 <<< (14#6 : BitVec 6).toNat = 32000000000#64 := by
      rw [hA4_7]; exact hSh7
    dsimp only at hs; rw [hv] at hs; exact hs
  let s8 : CPU := writeRegCpu { s7 with pc := s7.pc + 2#64 } 14#5 32000000000#64
  let m8 := setPC (writeGpr next7 14#5 32000000000#64) (s7.pc + 2#64)
  have hTarget7 : (writeGpr next7 14#5 32000000000#64).regs.get? .nextPC = some (s7.pc + 2#64) :=
    (lookup_writeGpr_nextPC next7 14#5 _).trans (lookup_setNextPC m7 _)
  have hStep7 : stepScalar.run m7 = .ok (some inst7) m8 :=
    run_stepScalar_rvc m7 m8 0x073a#16 inst7 hF7 hB7.compressed (dec7 m7 hB7)
      (run_retireScalar_expanded m7 _ s7 hV7.regs 2 inst7 _ (s7.pc + 2#64) hExp7 hExec7 hTarget7)
  have hB8 : ScalarBoard m8 := hB7.of_system
    (((SystemRegistersAgree.setNextPC m7 _).trans (SystemRegistersAgree.writeGpr next7 14#5 _)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV8 : StateAgrees e.canRead m8 s8 := by
    refine ⟨?_, ?_⟩
    · rw [show s8 = writeRegCpu { s7 with pc := s7.pc + 2#64 } 14#5 _ from rfl, cpuPut_advance_comm]
      exact (hVN7.writeGpr 14#5 _).setPC (s7.pc + 2#64)
    · have hS8M : s8.mem = s7.mem := by simp [s8, writeRegCpu]
      rw [hS8M]; exact hV7.ram.of_mem_eq (by simp [m8, setPC, writeGpr_mem, next7, setNextPC])
  have hPc8 : s8.pc = e.base + BitVec.ofNat 64 22 := by
    have hpc' : s8.pc = s7.pc + 2#64 := by simp [s8, writeRegCpu]
    rw [hpc', hPc7, BitVec.add_assoc]; rfl
  have hS8M : s8.mem = s7.mem := by simp [s8, writeRegCpu]
  have hCode8 : ∀ i < 34, s8.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS8M]; exact hCode7 i hi
  -- Propagate registers to s8
  have hReg_keep_5to8 : ∀ r, r ≠ 14#5 → s8.reg r = s5.reg r := by
    intro r hr
    have h8 : s8.reg r = s7.reg r := reg_writeRegCpu_other { s7 with pc := s7.pc + 2#64 } hr _
    have h7 : s7.reg r = s6.reg r := reg_writeRegCpu_other { s6 with pc := s6.pc + 4#64 } hr _
    have h6 : s6.reg r = s5.reg r := reg_writeRegCpu_other { s5 with pc := s5.pc + 4#64 } hr _
    exact (h8.trans h7).trans h6
  have hA1_8 : s8.reg 11#5 = addr a.out := (hReg_keep_5to8 11#5 (by decide)).trans hA1_5
  have hA3_8 : s8.reg 13#5 = read64Mem m (addr (a.validator + 80)) :=
    (hReg_keep_5to8 13#5 (by decide)).trans hA3_5
  have hA4_8 : s8.reg 14#5 = 32000000000#64 :=
    reg_writeRegCpu_self { s7 with pc := s7.pc + 2#64 } (r := 14#5) (by decide) _
  have hA5_8 : s8.reg 15#5 = 0#64 := (hReg_keep_5to8 15#5 (by decide)).trans hA5_5
  have hR1_8 : s8.reg 1#5 = e.cpu.reg 1#5 := (hReg_keep_5to8 1#5 (by decide)).trans hR1_5
  have hR2_8 : s8.reg 2#5 = e.cpu.reg 2#5 := (hReg_keep_5to8 2#5 (by decide)).trans hR2_5
  have hPres8 : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    exact (hReg_keep_5to8 (BitVec.ofNat 5 r) (lp64dPreserved_ne_branch hr).2.2.1).trans (hPres5 r hr)
  have hMem8 : ∀ p, s8.mem p = m p := fun p => by rw [hS8M, hS7M, hS6M]; exact hMem5 p
  -- Step 8 (off 22): bltu/bne a3, a4, 6
  have hF8 : (fetch ()).run m8 =
      .ok (.F_Base (if isElectra then 0x00e6e363#32 else 0x00e69363#32)) m8 := by
    have hf := fetchAt_ok e m8 s8 22 (by decide) (by decide) hB8 hV8.regs hV8.ram hPc8
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35
      (fun _ => by decide)
      (fun _ => by decide)
    have hr32 := read32Mem_code s8 e.base 22 isElectra (by decide) hCode8
    have hr16 := read16Mem_code s8 e.base 22 isElectra (by decide) hCode8
    have hb32 : (((((linkedBytes isElectra)[25]!.toBitVec).append ((linkedBytes isElectra)[24]!.toBitVec)).append
        ((linkedBytes isElectra)[23]!.toBitVec)).append ((linkedBytes isElectra)[22]!.toBitVec)) =
        (if isElectra then 0x00e6e363#32 else 0x00e69363#32) := by cases isElectra <;> decide
    have hb16 : (((linkedBytes isElectra)[23]!.toBitVec).append ((linkedBytes isElectra)[22]!.toBitVec)) =
        (if isElectra then 0xe363#16 else 0x9363#16) := by cases isElectra <;> decide
    simp only [Nat.reduceAdd] at hr16 hr32
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hr32, hb32] at hf
    cases hEl : isElectra
    · simp only [hEl, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      rw [show isRVC 0x9363#16 = false from by decide] at hf
      simpa using hf
    · simp only [hEl, ↓reduceIte] at hf ⊢
      rw [show isRVC 0xe363#16 = false from by decide] at hf
      simpa using hf
  have hImm8 : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  have hTgt8Pc : s8.pc + (6#13 : BitVec 13).signExtend 64 = e.base + BitVec.ofNat 64 28 := by
    rw [hImm8, hPc8, BitVec.add_assoc]; rfl
  have hFall8Pc : s8.pc + 4#64 = e.base + BitVec.ofNat 64 26 := by
    rw [hPc8, BitVec.add_assoc]; rfl
  have hAl8 : Sail.BitVec.access (s8.pc + (6#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_eq_zero_of_even
    have h28 : (BitVec.ofNat 64 28).toNat = 28 := rfl
    have hNo := hWinCode.noWrap
    rw [hTgt8Pc, BitVec.toNat_add, h28, Nat.mod_eq_of_lt (a := e.base.toNat + 28) (b := 2 ^ 64) (by omega)]
    omega
  have hBalToNat : (s8.reg 13#5).toNat = u64At m (a.validator + 80) := by
    rw [hA3_8]; exact read64Mem_toNat_eq m (a.validator + 80)
  have hThreshToNat : (32000000000#64 : BitVec 64).toNat = 32000000000 := by decide
  have hEligEq : eligibleBool m a =
      (if 5 ≤ a.fork.number then decide (32000000000 ≤ u64At m (a.validator + 80))
       else decide (u64At m (a.validator + 80) = 32000000000)) := by
    rw [eligibleBool_eq, hEligTrue]; simp
  let next8 := setNextPC m8 (s8.pc + 4#64)
  have hBN8 : ScalarBoard next8 := hB8.of_system (SystemRegistersAgree.setNextPC m8 _)
  have hVN8 : RegistersAgree next8 s8 := hV8.regs.next _
  by_cases hBranch : if isElectra then (s8.reg 13#5).toNat < (s8.reg 14#5).toNat else s8.reg 13#5 ≠ s8.reg 14#5
  · -- Branch taken (`0x16 -> 0x1c`), `eligibleBool m a = false`
    have hEligFalse : eligibleBool m a = false := by
      rw [hEligEq]
      cases hEl : isElectra <;> simp only [hEl, Bool.false_eq_true, ↓reduceIte] at hBranch hForkEq
      · have hNot5 : ¬(5 ≤ a.fork.number) := by
          intro h5; rw [decide_eq_true h5] at hForkEq; cases hForkEq
        simp only [hNot5, ↓reduceIte, decide_eq_false_iff_not]
        intro heq; apply hBranch
        apply BitVec.eq_of_toNat_eq
        rw [hBalToNat, hA4_8, hThreshToNat, heq]
      · have hGe5 : 5 ≤ a.fork.number := by
          by_cases h5 : 5 ≤ a.fork.number; exact h5; rw [decide_eq_false h5] at hForkEq; cases hForkEq
        simp only [hGe5, ↓reduceIte, decide_eq_false_iff_not]
        rw [hBalToNat, hA4_8, hThreshToNat] at hBranch
        omega
    let m9t := setPC (setNextPC next8 (e.base + 28#64)) (e.base + 28#64)
    let s9t : CPU := { s8 with pc := e.base + 28#64 }
    have hExec8t : (executeSupported (inst8 isElectra)).run next8 =
        .ok (.Retire_Success ()) (setNextPC next8 (e.base + 28#64)) := by
      cases hEl : isElectra <;> rw [hEl] at hBranch
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
        have hb := exec_BNE next8 s8 hVN8 hBN8.bare 6#13 14#5 13#5 hAl8
        dsimp only [inst8]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hBranch), hTgt8Pc] at hb
        exact hb
      · simp only [↓reduceIte] at hBranch
        have hb := exec_BLTU next8 s8 hVN8 hBN8.bare 6#13 14#5 13#5 hAl8
        dsimp only [inst8]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hBranch), hTgt8Pc] at hb
        exact hb
    have hTarget8t : (setNextPC next8 (e.base + 28#64)).regs.get? .nextPC = some (e.base + 28#64) :=
      lookup_setNextPC next8 _
    have hStep8t : stepScalar.run m8 = .ok (some (inst8 isElectra)) m9t :=
      run_stepScalar_base m8 m9t (if isElectra then 0x00e6e363#32 else 0x00e69363#32)
        (inst8 isElectra) hF8 (dec8 isElectra m8 hB8)
        (run_retireScalar m8 _ s8 hV8.regs 4 (inst8 isElectra) (e.base + 28#64) hExec8t hTarget8t)
    have hB9t : ScalarBoard m9t := hB8.of_system
      (((SystemRegistersAgree.setNextPC m8 _).trans (SystemRegistersAgree.setNextPC next8 _)).trans
        (SystemRegistersAgree.setPC _ _))
    have hV9t : StateAgrees e.canRead m9t s9t :=
      ⟨(hVN8.next _).setPC _, hV8.ram.of_mem_eq (by simp [m9t, setPC, setNextPC, next8])⟩
    obtain ⟨evsTail, ms, f, hWalkTail, hEvsTail, hX10, hRet, hUnch, hOut⟩ :=
      exec_tail e m a hEnt isElectra htext hImgRead hCanReadWin hWinCode hBaseAlign hPad34 hPad35 hAdm
        m9t s9t hB9t hV9t rfl hA1_8 (by rw [hEligFalse]; exact hA5_8) hR1_8 hR2_8 hPres8 hMem8 hCode8
    have hS6sp : s6.reg 2#5 = e.cpu.reg 2#5 :=
      (reg_writeRegCpu_other { s5 with pc := s5.pc + 4#64 } (by decide) _).trans hR2_5
    have hS7sp : s7.reg 2#5 = e.cpu.reg 2#5 :=
      (reg_writeRegCpu_other { s6 with pc := s6.pc + 4#64 } (by decide) _).trans hS6sp
    have hCpu6 : s7 = cpuStep s6 inst6 := by
      rw [cpuStep_inst6, hA4_6, (by decide : (0x1dd000#64 : Addr) + (0xd65#12 : BitVec 12).signExtend 64 = 0x1dcd65#64)]
    have hCpu7 : s8 = cpuStep s7 inst7 := by
      rw [cpuStep_inst7, hA4_7, (by decide : (0x1dcd65#64 : Addr) <<< 14 = 32000000000#64)]
    have hPc8T : s8.pc + 6#64 = e.base + 28#64 := by rw [← hImm8, hTgt8Pc]
    have hCpu8t : s9t = cpuStep s8 (inst8 isElectra) := by
      cases hEl : isElectra <;> rw [hEl] at hBranch
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
        rw [cpuStep_inst8_false, ite_eq_left_of_eq_true _ _ (eq_true hBranch), hPc8T]
      · simp only [↓reduceIte] at hBranch
        rw [cpuStep_inst8_true, ite_eq_left_of_eq_true _ _ (eq_true hBranch), hPc8T]
    have hWalk : SailWalk e.canRead m5 s5 ms f
        (⟨s5.pc, s5.reg 2#5, [], none⟩ ::
         ⟨s6.pc, s6.reg 2#5, [], none⟩ ::
         ⟨s7.pc, s7.reg 2#5, [], none⟩ ::
         ⟨s8.pc, s8.reg 2#5, [], none⟩ :: evsTail) :=
      .step (by simp [inst5, inst12]) hStep5 rfl hV6
        (.step (by simp [inst6, inst12]) hStep6 hCpu6 hV7
          (.step (by simp [inst7, inst12]) hStep7 hCpu7 hV8
            (.step (by cases isElectra <;> simp [inst8, inst12]) hStep8t hCpu8t hV9t hWalkTail)))
    have hBalFalse : ¬(if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                        else u64At m (a.validator + 80) = 32000000000) := by
      have hhe := hEligFalse
      rw [hEligEq] at hhe
      by_cases hfk : 5 ≤ a.fork.number
      · simp only [hfk, ↓reduceIte, decide_eq_false_iff_not] at hhe
        simpa [hfk] using hhe
      · simp only [hfk, ↓reduceIte, decide_eq_false_iff_not] at hhe
        simpa [hfk] using hhe
    refine ⟨_, ms, f, hWalk, Or.inl (by simp [hEvsTail]), by simp [hEvsTail, hBalFalse],
      hX10, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [hEvsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hR2_5, hS6sp, hS7sp, hR2_8]
    · intro ev hev acc hacc p hp
      simp only [hEvsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hacc
      · cases hacc
      · cases hacc
      · cases hacc
      · simp only [List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact ⟨rfl, by show Within a.out 8 _; simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj⟩
      · cases hacc
      · cases hacc
    · simp [hEvsTail]
    · simp [hEvsTail]
    · simp [hEvsTail]
  · -- Branch not taken (`0x16 -> 0x1a -> 0x1c`), `eligibleBool m a = true`
    have hEligTrueBal : eligibleBool m a = true := by
      rw [hEligEq]
      cases hEl : isElectra <;> simp only [hEl, Bool.false_eq_true, ↓reduceIte] at hBranch hForkEq
      · have hNot5 : ¬(5 ≤ a.fork.number) := by
          intro h5; rw [decide_eq_true h5] at hForkEq; cases hForkEq
        have heq := Classical.not_not.mp hBranch
        have ht : u64At m (a.validator + 80) = 32000000000 := by
          rw [← hBalToNat, heq, hA4_8, hThreshToNat]
        simp [hNot5, ht]
      · have hGe5 : 5 ≤ a.fork.number := by
          by_cases h5 : 5 ≤ a.fork.number; exact h5; rw [decide_eq_false h5] at hForkEq; cases hForkEq
        have hle : 32000000000 ≤ u64At m (a.validator + 80) := by
          rw [← hBalToNat]; rw [hA4_8, hThreshToNat] at hBranch; omega
        simp [hGe5, hle]
    let m9 := setPC next8 (e.base + 26#64)
    let s9 : CPU := { s8 with pc := e.base + 26#64 }
    have hExec8nt : (executeSupported (inst8 isElectra)).run next8 = .ok (.Retire_Success ()) next8 := by
      cases hEl : isElectra <;> rw [hEl] at hBranch
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
        have hb := exec_BNE next8 s8 hVN8 hBN8.bare 6#13 14#5 13#5 hAl8
        dsimp only [inst8]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hBranch)] at hb
        exact hb
      · simp only [↓reduceIte] at hBranch
        have hb := exec_BLTU next8 s8 hVN8 hBN8.bare 6#13 14#5 13#5 hAl8
        dsimp only [inst8]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hBranch)] at hb
        exact hb
    have hTarget8nt : next8.regs.get? .nextPC = some (e.base + 26#64) := by
      rw [← hFall8Pc]; exact lookup_setNextPC m8 _
    have hStep8nt : stepScalar.run m8 = .ok (some (inst8 isElectra)) m9 :=
      run_stepScalar_base m8 m9 (if isElectra then 0x00e6e363#32 else 0x00e69363#32)
        (inst8 isElectra) hF8 (dec8 isElectra m8 hB8)
        (run_retireScalar m8 _ s8 hV8.regs 4 (inst8 isElectra) (e.base + 26#64) hExec8nt hTarget8nt)
    have hB9 : ScalarBoard m9 := hB8.of_system
      ((SystemRegistersAgree.setNextPC m8 _).trans (SystemRegistersAgree.setPC _ _))
    have hV9 : StateAgrees e.canRead m9 s9 :=
      ⟨hVN8.setPC _, hV8.ram.of_mem_eq (by simp [m9, setPC, next8, setNextPC])⟩
    have hCode9 : ∀ i < 34, s9.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec :=
      fun i hi => hCode8 i hi
    -- Step 9 (off 26): c.li a5, 1 -> 0x4785#16
    have hF9 : (fetch ()).run m9 = .ok (.F_RVC 0x4785#16) m9 := by
      have hf := fetchAt_ok e m9 s9 26 (by decide) (by decide) hB9 hV9.regs hV9.ram rfl
        htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun h => absurd h (by decide)) (fun _ => by decide)
      have hr16 := read16Mem_code s9 e.base 26 isElectra (by decide) hCode9
      have hb16 : (((linkedBytes isElectra)[27]!.toBitVec).append ((linkedBytes isElectra)[26]!.toBitVec)) =
          0x4785#16 := by cases isElectra <;> decide
      have hrvc : isRVC 0x4785#16 = true := by decide
      simp only [Nat.reduceAdd] at hr16
      dsimp only [instructionBits] at hf
      rw [hr16, hb16, hrvc] at hf
      simpa using hf
    let next9 := setNextPC m9 (s9.pc + 2#64)
    have hVN9 : RegistersAgree next9 s9 := hV9.regs.next _
    have hExp9 : (executeSupported inst9).run next9 =
        .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))) next9 := rfl
    have hExec9 : (executeSupported (.Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))).run next9 =
        .ok (.Retire_Success ()) (writeGpr next9 15#5 1#64) := by
      have hi := exec_ITYPE next9 s9 hVN9 1#12 0#5 15#5 .ADDI
      have hs0 : s9.reg 0#5 + (1#12 : BitVec 12).signExtend 64 = 1#64 := by simp [CPU.reg]
      dsimp only at hi; rw [hs0] at hi; exact hi
    let s10 : CPU := writeRegCpu { s9 with pc := s9.pc + 2#64 } 15#5 1#64
    let m10 := setPC (writeGpr next9 15#5 1#64) (s9.pc + 2#64)
    have hTarget9 : (writeGpr next9 15#5 1#64).regs.get? .nextPC = some (s9.pc + 2#64) :=
      (lookup_writeGpr_nextPC next9 15#5 1#64).trans (lookup_setNextPC m9 _)
    have hStep9 : stepScalar.run m9 = .ok (some inst9) m10 :=
      run_stepScalar_rvc m9 m10 0x4785#16 inst9 hF9 hB9.compressed (dec9 m9 hB9)
        (run_retireScalar_expanded m9 _ s9 hV9.regs 2 inst9 _ (s9.pc + 2#64) hExp9 hExec9 hTarget9)
    have hB10 : ScalarBoard m10 := hB9.of_system
      (((SystemRegistersAgree.setNextPC m9 _).trans (SystemRegistersAgree.writeGpr next9 15#5 1#64)).trans
        (SystemRegistersAgree.setPC _ _))
    have hV10 : StateAgrees e.canRead m10 s10 := by
      refine ⟨?_, ?_⟩
      · rw [show s10 = writeRegCpu { s9 with pc := s9.pc + 2#64 } 15#5 1#64 from rfl, cpuPut_advance_comm]
        exact (hVN9.writeGpr 15#5 1#64).setPC (s9.pc + 2#64)
      · have hS10M : s10.mem = s9.mem := by simp [s10, writeRegCpu]
        rw [hS10M]; exact hV9.ram.of_mem_eq (by simp [m10, setPC, writeGpr_mem, next9, setNextPC])
    have hPc10 : s10.pc = e.base + BitVec.ofNat 64 28 := by
      have hpc' : s10.pc = s9.pc + 2#64 := by simp [s10, writeRegCpu]
      rw [hpc']; show (e.base + 26#64) + 2#64 = _; rw [BitVec.add_assoc]; rfl
    have hA1_10 : s10.reg 11#5 = addr a.out :=
      (reg_writeRegCpu_other { s9 with pc := s9.pc + 2#64 } (by decide) _).trans hA1_8
    have hA5_10 : s10.reg 15#5 = (if eligibleBool m a then 1#64 else 0#64) := by
      rw [hEligTrueBal]
      exact reg_writeRegCpu_self { s9 with pc := s9.pc + 2#64 } (r := 15#5) (by decide) _
    have hR1_10 : s10.reg 1#5 = e.cpu.reg 1#5 :=
      (reg_writeRegCpu_other { s9 with pc := s9.pc + 2#64 } (by decide) _).trans hR1_8
    have hR2_10 : s10.reg 2#5 = e.cpu.reg 2#5 :=
      (reg_writeRegCpu_other { s9 with pc := s9.pc + 2#64 } (by decide) _).trans hR2_8
    have hPres10 : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      exact (reg_writeRegCpu_other { s9 with pc := s9.pc + 2#64 }
        (lp64dPreserved_ne_branch hr).2.2.2.1 _).trans (hPres8 r hr)
    have hS10M : s10.mem = s9.mem := by simp [s10, writeRegCpu]
    have hMem10 : ∀ p, s10.mem p = m p := fun p => by rw [hS10M]; exact hMem8 p
    have hCode10 : ∀ i < 34, s10.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec :=
      fun i hi => by rw [hS10M]; exact hCode9 i hi
    obtain ⟨evsTail, ms, f, hWalkTail, hEvsTail, hX10, hRet, hUnch, hOut⟩ :=
      exec_tail e m a hEnt isElectra htext hImgRead hCanReadWin hWinCode hBaseAlign hPad34 hPad35 hAdm
        m10 s10 hB10 hV10 hPc10 hA1_10 hA5_10 hR1_10 hR2_10 hPres10 hMem10 hCode10
    have hS6sp : s6.reg 2#5 = e.cpu.reg 2#5 :=
      (reg_writeRegCpu_other { s5 with pc := s5.pc + 4#64 } (by decide) _).trans hR2_5
    have hS7sp : s7.reg 2#5 = e.cpu.reg 2#5 :=
      (reg_writeRegCpu_other { s6 with pc := s6.pc + 4#64 } (by decide) _).trans hS6sp
    have hCpu6 : s7 = cpuStep s6 inst6 := by
      rw [cpuStep_inst6, hA4_6, (by decide : (0x1dd000#64 : Addr) + (0xd65#12 : BitVec 12).signExtend 64 = 0x1dcd65#64)]
    have hCpu7 : s8 = cpuStep s7 inst7 := by
      rw [cpuStep_inst7, hA4_7, (by decide : (0x1dcd65#64 : Addr) <<< 14 = 32000000000#64)]
    have hCpu8nt : s9 = cpuStep s8 (inst8 isElectra) := by
      cases hEl : isElectra <;> rw [hEl] at hBranch
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
        rw [cpuStep_inst8_false, ite_eq_right_of_eq_false _ _ (eq_false hBranch)]
        exact congrArg (fun p => { s8 with pc := p }) hFall8Pc.symm
      · simp only [↓reduceIte] at hBranch
        rw [cpuStep_inst8_true, ite_eq_right_of_eq_false _ _ (eq_false hBranch)]
        exact congrArg (fun p => { s8 with pc := p }) hFall8Pc.symm
    have hWalk : SailWalk e.canRead m5 s5 ms f
        (⟨s5.pc, s5.reg 2#5, [], none⟩ ::
         ⟨s6.pc, s6.reg 2#5, [], none⟩ ::
         ⟨s7.pc, s7.reg 2#5, [], none⟩ ::
         ⟨s8.pc, s8.reg 2#5, [], none⟩ ::
         ⟨s9.pc, s9.reg 2#5, [], none⟩ :: evsTail) :=
      .step (by simp [inst5, inst12]) hStep5 rfl hV6
        (.step (by simp [inst6, inst12]) hStep6 hCpu6 hV7
          (.step (by simp [inst7, inst12]) hStep7 hCpu7 hV8
            (.step (by cases isElectra <;> simp [inst8, inst12]) hStep8nt hCpu8nt hV9
              (.step (by simp [inst9, inst12]) hStep9 rfl hV10 hWalkTail))))
    have hBalTrue : (if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                     else u64At m (a.validator + 80) = 32000000000) := by
      have hhe := hEligTrueBal
      rw [hEligEq] at hhe
      by_cases hfk : 5 ≤ a.fork.number <;> simp_all
    have hS9sp : s9.reg 2#5 = e.cpu.reg 2#5 := hR2_8
    refine ⟨_, ms, f, hWalk, Or.inr (by simp [hEvsTail]), by simp [hEvsTail, hBalTrue],
      hX10, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [hEvsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hR2_5, hS6sp, hS7sp, hR2_8, hS9sp]
    · intro ev hev acc hacc p hp
      simp only [hEvsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hacc
      · cases hacc
      · cases hacc
      · cases hacc
      · cases hacc
      · simp only [List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact ⟨rfl, by show Within a.out 8 _; simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj⟩
      · cases hacc
      · cases hacc
    · simp [hEvsTail]
    · simp [hEvsTail]
    · simp [hEvsTail]

/-! ## Full Prefix (`0x00 -> 0x0c` or `0x1c`) and Execution Summary -/

set_option maxHeartbeats 800000 in
private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (_hFix : fixEnv e) (hVM : VariantMatch e a.preset a.fork)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs ms f, SailWalk e.canRead e.sail e.cpu ms f evs ∧
      (evs.length = 8 ∨ evs.length = 12 ∨ evs.length = 13) ∧
      (project e f evs).steps =
        (if u64At m (a.validator + 96) ≠ 2 ^ 64 - 1 then 8
         else if (if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                  else u64At m (a.validator + 80) = 32000000000) then 13 else 12) ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      HoldsU64 f.mem a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      (project e f evs).reads =
        (DataAccess.addresses ⟨false, addr a.validator + 96#64, 8⟩ ++
         DataAccess.addresses ⟨false, addr a.validator + 80#64, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).calls = [] := by
  rcases hVM with ⟨v, hv, _, hfk, hIm⟩
  let isElectra : Bool := decide (v.imageIdx ≠ 0)
  have hForkEq : isElectra = decide (5 ≤ a.fork.number) := by
    have hiff := variant_imageIdx_eq hv hfk
    apply Bool.eq_iff_iff.mpr
    dsimp only [isElectra]
    simpa [decide_eq_true_eq] using hiff
  rcases hIm with ⟨htext, hEntryOff, hBoard, hView, hPlacedEq, hImgReadEq, hCanReadWin, _⟩
  have hImgRead : ∀ p, image e p → e.canRead p 1 = true := by
    rw [← hImgReadEq]; exact hAdm.imageRead
  have hPlaced : RAMWindow e.base 36 ∧ e.base.toNat % 4 = 0 ∧
      (∀ i < 34, e.cpu.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec) ∧
      e.canRead (e.base + 34#64) 1 = true ∧ e.canRead (e.base + 35#64) 1 = true := by
    rw [← hPlacedEq]; exact hAdm.placed
  rcases hPlaced with ⟨hWinCode, hBaseAlign, hCode0, hPad34, hPad35⟩
  have hEntCopy := hEnt
  rcases hEntCopy with ⟨hVAlign, hVFits, _, hOFits, _⟩
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    have := hAdm.pc; rw [hEntryOff] at this; simp [this]
  have hA0 : e.cpu.reg 10#5 = addr a.validator := by
    have h0 := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, addr] using h0
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    have h1 := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h1
  have hEligRead : ∀ j < 8, spec.readable m a (addr (a.validator + 96) + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.validator 128 (addr (a.validator + 96) + BitVec.ofNat 64 j)
    simpa using addr_within_sub hVFits (off := 96) (k := 8) (by omega) hj
  have hBalRead : ∀ j < 8, spec.readable m a (addr (a.validator + 80) + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.validator 128 (addr (a.validator + 80) + BitVec.ofNat 64 j)
    simpa using addr_within_sub hVFits (off := 80) (k := 8) (by omega) hj
  have hWinElig : RAMWindow (addr (a.validator + 96)) 8 :=
    ramWindow8_of (by unfold Fits at hVFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin (fun j hj => hAdm.readPerm _ (hEligRead j hj))
  have hWinBal : RAMWindow (addr (a.validator + 80)) 8 :=
    ramWindow8_of (by unfold Fits at hVFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin (fun j hj => hAdm.readPerm _ (hBalRead j hj))
  have hAlElig : (addr (a.validator + 96)).toNat % 8 = 0 := by
    unfold Fits at hVFits
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 96 < 2 ^ 64)]
    omega
  have hAlBal : (addr (a.validator + 80)).toNat % 8 = 0 := by
    unfold Fits at hVFits
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 80 < 2 ^ 64)]
    omega
  have hSpanElig : canReadSpan e.canRead (addr (a.validator + 96)) 8 = true :=
    canReadSpan_of 8 (fun j hj => hAdm.readPerm _ (hEligRead j hj))
  have hSpanBal : canReadSpan e.canRead (addr (a.validator + 80)) 8 = true :=
    canReadSpan_of 8 (fun j hj => hAdm.readPerm _ (hBalRead j hj))
  have hB0' : ScalarBoard e.sail := by rw [← hBoard]; exact hAdm.board
  have hV0 : StateAgrees e.canRead e.sail e.cpu := by rw [← hView]; exact hAdm.view
  -- Step 0 (off 0): c.ld a2, 96(a0) -> 0x7130#16
  have hF0 : (fetch ()).run e.sail = .ok (.F_RVC 0x7130#16) e.sail := by
    have hf := fetchAt_ok e e.sail e.cpu 0 (by decide) (by decide) hB0' hV0.regs hV0.ram hPc0
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr16 := read16Mem_code e.cpu e.base 0 isElectra (by decide) hCode0
    have hb16 : (((linkedBytes isElectra)[1]!.toBitVec).append ((linkedBytes isElectra)[0]!.toBitVec)) =
        0x7130#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x7130#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next0 := setNextPC e.sail (e.cpu.pc + 2#64)
  have hBN0 : ScalarBoard next0 := hB0'.of_system (SystemRegistersAgree.setNextPC e.sail _)
  have hVN0 : RegistersAgree next0 e.cpu := hV0.regs.next _
  have hRN0 : RAMAgrees e.canRead e.cpu.mem next0 := hV0.ram.of_mem_eq rfl
  have ha0 : e.cpu.reg 10#5 + (96#12 : BitVec 12).signExtend 64 = addr (a.validator + 96) := by
    rw [hA0]; show addr a.validator + 96#64 = addr (a.validator + 96); exact addr_add_nat a.validator 96
  let eligVal : BitVec 64 := read64Mem e.cpu.mem (addr (a.validator + 96))
  have hExp0 : (executeSupported inst0).run next0 =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (96#12, .Regidx 10#5, .Regidx 12#5, false, 8)))) next0 := rfl
  have hExec0 : (executeSupported (.Make_instruction_L (.LOAD (96#12, .Regidx 10#5, .Regidx 12#5, false, 8)))).run next0 =
      .ok (.Retire_Success ()) (writeGpr next0 12#5 eligVal) := by
    have hl := execute_LOAD8_RAM next0 e.cpu 10#5 12#5 96#12 hBN0.bare hVN0 hRN0
      (by rw [ha0]; exact scalarDataRAM8_of_aligned next0 _ hBN0.security hAlElig)
      (by rw [ha0]; exact hBN0.physical hWinElig (is_aligned_paddr_8 _ hAlElig) (Or.inl rfl))
      (by rw [ha0]; exact (hBN0.ordinary hWinElig).1)
      (by rw [ha0]; exact hSpanElig)
    rw [ha0] at hl
    simpa [executeSupported, executeScalar, eligVal] using hl
  let s1 : CPU := writeRegCpu { e.cpu with pc := e.cpu.pc + 2#64 } 12#5 eligVal
  let m1 := setPC (writeGpr next0 12#5 eligVal) (e.cpu.pc + 2#64)
  have hTarget0 : (writeGpr next0 12#5 eligVal).regs.get? .nextPC = some (e.cpu.pc + 2#64) :=
    (lookup_writeGpr_nextPC next0 12#5 _).trans (lookup_setNextPC e.sail _)
  have hStep0 : stepScalar.run e.sail = .ok (some inst0) m1 :=
    run_stepScalar_rvc e.sail m1 0x7130#16 inst0 hF0 hB0'.compressed (dec0 e.sail hB0')
      (run_retireScalar_expanded e.sail _ e.cpu hV0.regs 2 inst0 _ (e.cpu.pc + 2#64) hExp0 hExec0 hTarget0)
  have hB1 : ScalarBoard m1 := hB0'.of_system
    (((SystemRegistersAgree.setNextPC e.sail _).trans (SystemRegistersAgree.writeGpr next0 12#5 _)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV1 : StateAgrees e.canRead m1 s1 := by
    refine ⟨?_, ?_⟩
    · rw [show s1 = writeRegCpu { e.cpu with pc := e.cpu.pc + 2#64 } 12#5 _ from rfl, cpuPut_advance_comm]
      exact (hVN0.writeGpr 12#5 _).setPC (e.cpu.pc + 2#64)
    · have hS1M : s1.mem = e.cpu.mem := by simp [s1, writeRegCpu]
      rw [hS1M]; exact hV0.ram.of_mem_eq (by simp [m1, setPC, writeGpr_mem, next0, setNextPC])
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    have hpc' : s1.pc = e.cpu.pc + 2#64 := by simp [s1, writeRegCpu]
    rw [hpc', hPc0, BitVec.add_assoc]; rfl
  have hS1M : s1.mem = e.cpu.mem := by simp [s1, writeRegCpu]
  have hCode1 : ∀ i < 34, s1.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS1M]; exact hCode0 i hi
  -- Step 1 (off 2): c.ld a3, 80(a0) -> 0x6934#16
  have hF1 : (fetch ()).run m1 = .ok (.F_RVC 0x6934#16) m1 := by
    have hf := fetchAt_ok e m1 s1 2 (by decide) (by decide) hB1 hV1.regs hV1.ram hPc1
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun h => absurd h (by decide)) (fun _ => by decide)
    have hr16 := read16Mem_code s1 e.base 2 isElectra (by decide) hCode1
    have hb16 : (((linkedBytes isElectra)[3]!.toBitVec).append ((linkedBytes isElectra)[2]!.toBitVec)) =
        0x6934#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x6934#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next1 := setNextPC m1 (s1.pc + 2#64)
  have hBN1 : ScalarBoard next1 := hB1.of_system (SystemRegistersAgree.setNextPC m1 _)
  have hVN1 : RegistersAgree next1 s1 := hV1.regs.next _
  have hRN1 : RAMAgrees e.canRead s1.mem next1 := hV1.ram.of_mem_eq rfl
  have hA0_1 : s1.reg 10#5 = addr a.validator :=
    (reg_writeRegCpu_other { e.cpu with pc := e.cpu.pc + 2#64 } (by decide) _).trans hA0
  have ha1 : s1.reg 10#5 + (80#12 : BitVec 12).signExtend 64 = addr (a.validator + 80) := by
    rw [hA0_1]; show addr a.validator + 80#64 = addr (a.validator + 80); exact addr_add_nat a.validator 80
  let balVal : BitVec 64 := read64Mem m (addr (a.validator + 80))
  have hBalEq1 : read64Mem s1.mem (addr (a.validator + 80)) = balVal := by
    simp only [read64Mem, hS1M, hAdm.memory, balVal]
  have hExp1 : (executeSupported inst1).run next1 =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 13#5, false, 8)))) next1 := rfl
  have hExec1 : (executeSupported (.Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 13#5, false, 8)))).run next1 =
      .ok (.Retire_Success ()) (writeGpr next1 13#5 balVal) := by
    have hl := execute_LOAD8_RAM next1 s1 10#5 13#5 80#12 hBN1.bare hVN1 hRN1
      (by rw [ha1]; exact scalarDataRAM8_of_aligned next1 _ hBN1.security hAlBal)
      (by rw [ha1]; exact hBN1.physical hWinBal (is_aligned_paddr_8 _ hAlBal) (Or.inl rfl))
      (by rw [ha1]; exact (hBN1.ordinary hWinBal).1)
      (by rw [ha1]; exact hSpanBal)
    rw [ha1] at hl
    simpa [executeSupported, executeScalar, hBalEq1] using hl
  let s2 : CPU := writeRegCpu { s1 with pc := s1.pc + 2#64 } 13#5 balVal
  let m2 := setPC (writeGpr next1 13#5 balVal) (s1.pc + 2#64)
  have hTarget1 : (writeGpr next1 13#5 balVal).regs.get? .nextPC = some (s1.pc + 2#64) :=
    (lookup_writeGpr_nextPC next1 13#5 _).trans (lookup_setNextPC m1 _)
  have hStep1 : stepScalar.run m1 = .ok (some inst1) m2 :=
    run_stepScalar_rvc m1 m2 0x6934#16 inst1 hF1 hB1.compressed (dec1 m1 hB1)
      (run_retireScalar_expanded m1 _ s1 hV1.regs 2 inst1 _ (s1.pc + 2#64) hExp1 hExec1 hTarget1)
  have hB2 : ScalarBoard m2 := hB1.of_system
    (((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.writeGpr next1 13#5 _)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV2 : StateAgrees e.canRead m2 s2 := by
    refine ⟨?_, ?_⟩
    · rw [show s2 = writeRegCpu { s1 with pc := s1.pc + 2#64 } 13#5 _ from rfl, cpuPut_advance_comm]
      exact (hVN1.writeGpr 13#5 _).setPC (s1.pc + 2#64)
    · have hS2M : s2.mem = s1.mem := by simp [s2, writeRegCpu]
      rw [hS2M]; exact hV1.ram.of_mem_eq (by simp [m2, setPC, writeGpr_mem, next1, setNextPC])
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    have hpc' : s2.pc = s1.pc + 2#64 := by simp [s2, writeRegCpu]
    rw [hpc', hPc1, BitVec.add_assoc]; rfl
  have hS2M : s2.mem = s1.mem := by simp [s2, writeRegCpu]
  have hCode2 : ∀ i < 34, s2.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS2M]; exact hCode1 i hi
  -- Step 2 (off 4): c.li a5, 0 -> 0x4781#16
  have hF2 : (fetch ()).run m2 = .ok (.F_RVC 0x4781#16) m2 := by
    have hf := fetchAt_ok e m2 s2 4 (by decide) (by decide) hB2 hV2.regs hV2.ram hPc2
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr16 := read16Mem_code s2 e.base 4 isElectra (by decide) hCode2
    have hb16 : (((linkedBytes isElectra)[5]!.toBitVec).append ((linkedBytes isElectra)[4]!.toBitVec)) =
        0x4781#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x4781#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next2 := setNextPC m2 (s2.pc + 2#64)
  have hVN2 : RegistersAgree next2 s2 := hV2.regs.next _
  have hExp2 : (executeSupported inst2).run next2 =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))) next2 := rfl
  have hExec2 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))).run next2 =
      .ok (.Retire_Success ()) (writeGpr next2 15#5 0#64) := by
    have hi := exec_ITYPE next2 s2 hVN2 0#12 0#5 15#5 .ADDI
    have hs0 : s2.reg 0#5 = 0#64 := by simp [CPU.reg]
    simpa [hs0] using hi
  let s3 : CPU := writeRegCpu { s2 with pc := s2.pc + 2#64 } 15#5 0#64
  let m3 := setPC (writeGpr next2 15#5 0#64) (s2.pc + 2#64)
  have hTarget2 : (writeGpr next2 15#5 0#64).regs.get? .nextPC = some (s2.pc + 2#64) :=
    (lookup_writeGpr_nextPC next2 15#5 0#64).trans (lookup_setNextPC m2 _)
  have hStep2 : stepScalar.run m2 = .ok (some inst2) m3 :=
    run_stepScalar_rvc m2 m3 0x4781#16 inst2 hF2 hB2.compressed (dec2 m2 hB2)
      (run_retireScalar_expanded m2 _ s2 hV2.regs 2 inst2 _ (s2.pc + 2#64) hExp2 hExec2 hTarget2)
  have hB3 : ScalarBoard m3 := hB2.of_system
    (((SystemRegistersAgree.setNextPC m2 _).trans (SystemRegistersAgree.writeGpr next2 15#5 0#64)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV3 : StateAgrees e.canRead m3 s3 := by
    refine ⟨?_, ?_⟩
    · rw [show s3 = writeRegCpu { s2 with pc := s2.pc + 2#64 } 15#5 0#64 from rfl, cpuPut_advance_comm]
      exact (hVN2.writeGpr 15#5 0#64).setPC (s2.pc + 2#64)
    · have hS3M : s3.mem = s2.mem := by simp [s3, writeRegCpu]
      rw [hS3M]; exact hV2.ram.of_mem_eq (by simp [m3, setPC, writeGpr_mem, next2, setNextPC])
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    have hpc' : s3.pc = s2.pc + 2#64 := by simp [s3, writeRegCpu]
    rw [hpc', hPc2, BitVec.add_assoc]; rfl
  have hS3M : s3.mem = s2.mem := by simp [s3, writeRegCpu]
  have hCode3 : ∀ i < 34, s3.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS3M]; exact hCode2 i hi
  -- Step 3 (off 6): c.li a6, -1 -> 0x587d#16
  have hF3 : (fetch ()).run m3 = .ok (.F_RVC 0x587d#16) m3 := by
    have hf := fetchAt_ok e m3 s3 6 (by decide) (by decide) hB3 hV3.regs hV3.ram hPc3
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun h => absurd h (by decide)) (fun _ => by decide)
    have hr16 := read16Mem_code s3 e.base 6 isElectra (by decide) hCode3
    have hb16 : (((linkedBytes isElectra)[7]!.toBitVec).append ((linkedBytes isElectra)[6]!.toBitVec)) =
        0x587d#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x587d#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next3 := setNextPC m3 (s3.pc + 2#64)
  have hVN3 : RegistersAgree next3 s3 := hV3.regs.next _
  have hExp3 : (executeSupported inst3).run next3 =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 0#5, .Regidx 16#5, .ADDI)))) next3 := rfl
  have hExec3 : (executeSupported (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 0#5, .Regidx 16#5, .ADDI)))).run next3 =
      .ok (.Retire_Success ()) (writeGpr next3 16#5 0xffffffffffffffff#64) := by
    have hi := exec_ITYPE next3 s3 hVN3 0xfff#12 0#5 16#5 .ADDI
    have hs0 : s3.reg 0#5 = 0#64 := by simp [CPU.reg]
    have hf : (0#64 : Addr) + (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 := by decide
    dsimp only at hi; rw [hs0, hf] at hi; exact hi
  let s4 : CPU := writeRegCpu { s3 with pc := s3.pc + 2#64 } 16#5 0xffffffffffffffff#64
  let m4 := setPC (writeGpr next3 16#5 0xffffffffffffffff#64) (s3.pc + 2#64)
  have hTarget3 : (writeGpr next3 16#5 0xffffffffffffffff#64).regs.get? .nextPC = some (s3.pc + 2#64) :=
    (lookup_writeGpr_nextPC next3 16#5 _).trans (lookup_setNextPC m3 _)
  have hStep3 : stepScalar.run m3 = .ok (some inst3) m4 :=
    run_stepScalar_rvc m3 m4 0x587d#16 inst3 hF3 hB3.compressed (dec3 m3 hB3)
      (run_retireScalar_expanded m3 _ s3 hV3.regs 2 inst3 _ (s3.pc + 2#64) hExp3 hExec3 hTarget3)
  have hB4 : ScalarBoard m4 := hB3.of_system
    (((SystemRegistersAgree.setNextPC m3 _).trans (SystemRegistersAgree.writeGpr next3 16#5 _)).trans
      (SystemRegistersAgree.setPC _ _))
  have hV4 : StateAgrees e.canRead m4 s4 := by
    refine ⟨?_, ?_⟩
    · rw [show s4 = writeRegCpu { s3 with pc := s3.pc + 2#64 } 16#5 _ from rfl, cpuPut_advance_comm]
      exact (hVN3.writeGpr 16#5 _).setPC (s3.pc + 2#64)
    · have hS4M : s4.mem = s3.mem := by simp [s4, writeRegCpu]
      rw [hS4M]; exact hV3.ram.of_mem_eq (by simp [m4, setPC, writeGpr_mem, next3, setNextPC])
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    have hpc' : s4.pc = s3.pc + 2#64 := by simp [s4, writeRegCpu]
    rw [hpc', hPc3, BitVec.add_assoc]; rfl
  have hS4M : s4.mem = s3.mem := by simp [s4, writeRegCpu]
  have hCode4 : ∀ i < 34, s4.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec := by
    intro i hi; rw [hS4M]; exact hCode3 i hi
  -- Track registers at s4
  have hA1_4 : s4.reg 11#5 = addr a.out := by
    have h4 : s4.reg 11#5 = s3.reg 11#5 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } (by decide) _
    have h3 : s3.reg 11#5 = s2.reg 11#5 := reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } (by decide) _
    have h2 : s2.reg 11#5 = s1.reg 11#5 := reg_writeRegCpu_other { s1 with pc := s1.pc + 2#64 } (by decide) _
    have h1 : s1.reg 11#5 = e.cpu.reg 11#5 := reg_writeRegCpu_other { e.cpu with pc := e.cpu.pc + 2#64 } (by decide) _
    exact (((h4.trans h3).trans h2).trans h1).trans hA1
  have hA2_4 : s4.reg 12#5 = eligVal := by
    have h4 : s4.reg 12#5 = s3.reg 12#5 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } (by decide) _
    have h3 : s3.reg 12#5 = s2.reg 12#5 := reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } (by decide) _
    have h2 : s2.reg 12#5 = s1.reg 12#5 := reg_writeRegCpu_other { s1 with pc := s1.pc + 2#64 } (by decide) _
    have h1 : s1.reg 12#5 = eligVal := reg_writeRegCpu_self { e.cpu with pc := e.cpu.pc + 2#64 } (r := 12#5) (by decide) _
    exact ((h4.trans h3).trans h2).trans h1
  have hA3_4 : s4.reg 13#5 = balVal := by
    have h4 : s4.reg 13#5 = s3.reg 13#5 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } (by decide) _
    have h3 : s3.reg 13#5 = s2.reg 13#5 := reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } (by decide) _
    have h2 : s2.reg 13#5 = balVal := reg_writeRegCpu_self { s1 with pc := s1.pc + 2#64 } (r := 13#5) (by decide) _
    exact (h4.trans h3).trans h2
  have hA5_4 : s4.reg 15#5 = 0#64 := by
    have h4 : s4.reg 15#5 = s3.reg 15#5 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } (by decide) _
    have h3 : s3.reg 15#5 = 0#64 := reg_writeRegCpu_self { s2 with pc := s2.pc + 2#64 } (r := 15#5) (by decide) _
    exact h4.trans h3
  have hA6_4 : s4.reg 16#5 = 0xffffffffffffffff#64 :=
    reg_writeRegCpu_self { s3 with pc := s3.pc + 2#64 } (r := 16#5) (by decide) _
  have hR1_4 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    have h4 : s4.reg 1#5 = s3.reg 1#5 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } (by decide) _
    have h3 : s3.reg 1#5 = s2.reg 1#5 := reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } (by decide) _
    have h2 : s2.reg 1#5 = s1.reg 1#5 := reg_writeRegCpu_other { s1 with pc := s1.pc + 2#64 } (by decide) _
    have h1 : s1.reg 1#5 = e.cpu.reg 1#5 := reg_writeRegCpu_other { e.cpu with pc := e.cpu.pc + 2#64 } (by decide) _
    exact ((h4.trans h3).trans h2).trans h1
  have hR2_4 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    have h4 : s4.reg 2#5 = s3.reg 2#5 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } (by decide) _
    have h3 : s3.reg 2#5 = s2.reg 2#5 := reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } (by decide) _
    have h2 : s2.reg 2#5 = s1.reg 2#5 := reg_writeRegCpu_other { s1 with pc := s1.pc + 2#64 } (by decide) _
    have h1 : s1.reg 2#5 = e.cpu.reg 2#5 := reg_writeRegCpu_other { e.cpu with pc := e.cpu.pc + 2#64 } (by decide) _
    exact ((h4.trans h3).trans h2).trans h1
  have hPres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64dPreserved_ne_branch hr
    have h4 := reg_writeRegCpu_other { s3 with pc := s3.pc + 2#64 } hne.2.2.2.2 0xffffffffffffffff#64
    have h3 := reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } hne.2.2.2.1 0#64
    have h2 := reg_writeRegCpu_other { s1 with pc := s1.pc + 2#64 } hne.2.1 balVal
    have h1 := reg_writeRegCpu_other { e.cpu with pc := e.cpu.pc + 2#64 } hne.1 eligVal
    exact ((h4.trans h3).trans h2).trans h1
  have hMem4 : ∀ p, s4.mem p = m p := fun p => by rw [hS4M, hS3M, hS2M, hS1M, hAdm.memory]
  have hS1sp : s1.reg 2#5 = e.cpu.reg 2#5 :=
    reg_writeRegCpu_other { e.cpu with pc := e.cpu.pc + 2#64 } (by decide) _
  have hS2sp : s2.reg 2#5 = e.cpu.reg 2#5 :=
    (reg_writeRegCpu_other { s1 with pc := s1.pc + 2#64 } (by decide) _).trans hS1sp
  have hS3sp : s3.reg 2#5 = e.cpu.reg 2#5 :=
    (reg_writeRegCpu_other { s2 with pc := s2.pc + 2#64 } (by decide) _).trans hS2sp
  -- Step 4 (off 8): bne a2, a6, 20 -> 0x01061a63#32
  have hF4 : (fetch ()).run m4 = .ok (.F_Base 0x01061a63#32) m4 := by
    have hf := fetchAt_ok e m4 s4 8 (by decide) (by decide) hB4 hV4.regs hV4.ram hPc4
      htext hBaseAlign hWinCode hImgRead hPad34 hPad35 (fun _ => by decide) (fun _ => by decide)
    have hr32 := read32Mem_code s4 e.base 8 isElectra (by decide) hCode4
    have hr16 := read16Mem_code s4 e.base 8 isElectra (by decide) hCode4
    have hb32 : (((((linkedBytes isElectra)[11]!.toBitVec).append ((linkedBytes isElectra)[10]!.toBitVec)).append
        ((linkedBytes isElectra)[9]!.toBitVec)).append ((linkedBytes isElectra)[8]!.toBitVec)) =
        0x01061a63#32 := by cases isElectra <;> decide
    have hb16 : (((linkedBytes isElectra)[9]!.toBitVec).append ((linkedBytes isElectra)[8]!.toBitVec)) =
        0x1a63#16 := by cases isElectra <;> decide
    have hrvc : isRVC 0x1a63#16 = false := by decide
    simp only [Nat.reduceAdd] at hr16 hr32
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc, hr32, hb32] at hf
    simpa using hf
  have hImm4 : (20#13 : BitVec 13).signExtend 64 = 20#64 := by decide
  have hTgt4Pc : s4.pc + (20#13 : BitVec 13).signExtend 64 = e.base + BitVec.ofNat 64 28 := by
    rw [hImm4, hPc4, BitVec.add_assoc]; rfl
  have hFall4Pc : s4.pc + 4#64 = e.base + BitVec.ofNat 64 12 := by
    rw [hPc4, BitVec.add_assoc]; rfl
  have hAl4 : Sail.BitVec.access (s4.pc + (20#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_eq_zero_of_even
    have h28 : (BitVec.ofNat 64 28).toNat = 28 := rfl
    have hNo := hWinCode.noWrap
    rw [hTgt4Pc, BitVec.toNat_add, h28, Nat.mod_eq_of_lt (a := e.base.toNat + 28) (b := 2 ^ 64) (by omega)]
    omega
  have hEligEqM : eligVal = read64Mem m (addr (a.validator + 96)) := by
    simp only [eligVal, read64Mem, hAdm.memory]
  have hEligToNat : (s4.reg 12#5).toNat = u64At m (a.validator + 96) := by
    rw [hA2_4, hEligEqM]; exact read64Mem_toNat_eq m (a.validator + 96)
  have hFFToNat : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  let next4 := setNextPC m4 (s4.pc + 4#64)
  have hBN4 : ScalarBoard next4 := hB4.of_system (SystemRegistersAgree.setNextPC m4 _)
  have hVN4 : RegistersAgree next4 s4 := hV4.regs.next _
  by_cases hEligNe : s4.reg 12#5 ≠ s4.reg 16#5
  · -- Early exit: `elig ≠ FAR_FUTURE_EPOCH` (`0x08 -> 0x1c`), 8 steps total
    have hEligNatNe : u64At m (a.validator + 96) ≠ 2 ^ 64 - 1 := by
      intro heq; apply hEligNe; apply BitVec.eq_of_toNat_eq
      rw [hEligToNat, hA6_4, hFFToNat, heq]
    have hEligBoolFalse : eligibleBool m a = false := by
      rw [eligibleBool_eq]; simp [hEligNatNe]
    have hExec4t : (executeSupported inst4).run next4 =
        .ok (.Retire_Success ()) (setNextPC next4 (e.base + 28#64)) := by
      have hb := exec_BNE next4 s4 hVN4 hBN4.bare 20#13 16#5 12#5 hAl4
      dsimp only [inst4]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hEligNe), hTgt4Pc] at hb
      exact hb
    let m5t := setPC (setNextPC next4 (e.base + 28#64)) (e.base + 28#64)
    let s5t : CPU := { s4 with pc := e.base + 28#64 }
    have hTarget4t : (setNextPC next4 (e.base + 28#64)).regs.get? .nextPC = some (e.base + 28#64) :=
      lookup_setNextPC next4 _
    have hStep4t : stepScalar.run m4 = .ok (some inst4) m5t :=
      run_stepScalar_base m4 m5t 0x01061a63#32 inst4 hF4 (dec4 m4 hB4)
        (run_retireScalar m4 _ s4 hV4.regs 4 inst4 (e.base + 28#64) hExec4t hTarget4t)
    have hB5t : ScalarBoard m5t := hB4.of_system
      (((SystemRegistersAgree.setNextPC m4 _).trans (SystemRegistersAgree.setNextPC next4 _)).trans
        (SystemRegistersAgree.setPC _ _))
    have hV5t : StateAgrees e.canRead m5t s5t := ⟨(hVN4.next _).setPC _, hV4.ram.of_mem_eq (by simp [m5t, setPC, setNextPC, next4])⟩
    obtain ⟨evsTail, ms, f, hWalkTail, hEvsTail, hX10, hRet, hUnch, hOut⟩ :=
      exec_tail e m a hEnt isElectra htext hImgRead hCanReadWin hWinCode hBaseAlign hPad34 hPad35 hAdm
        m5t s5t hB5t hV5t rfl hA1_4 (by rw [hEligBoolFalse]; exact hA5_4) hR1_4 hR2_4 hPres4 hMem4 hCode4
    let evs :=
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu inst0, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩ :: evsTail
    have hCpu0 : s1 = cpuStep e.cpu inst0 := by
      rw [cpuStep_inst0, show e.cpu.reg 10#5 + 96#64 = addr (a.validator + 96) by rw [hA0, addr_add_nat]]
    have hBalS1 : read64Mem s1.mem (addr (a.validator + 80)) = balVal := by
      simp only [balVal, read64Mem, hS1M, hAdm.memory]
    have hCpu1 : s2 = cpuStep s1 inst1 := by
      rw [cpuStep_inst1, show s1.reg 10#5 + 80#64 = addr (a.validator + 80) by rw [hA0_1, addr_add_nat], hBalS1]
    have hPc4T : s4.pc + 20#64 = e.base + 28#64 := by rw [← hImm4, hTgt4Pc]
    have hCpu4t : s5t = cpuStep s4 inst4 := by
      rw [cpuStep_inst4, ite_eq_left_of_eq_true _ _ (eq_true hEligNe), hPc4T]
    have hWalk : SailWalk e.canRead e.sail e.cpu ms f evs :=
      .step (by simp [inst0, inst12]) hStep0 hCpu0 hV1
        (.step (by simp [inst1, inst12]) hStep1 hCpu1 hV2
          (.step (by simp [inst2, inst12]) hStep2 rfl hV3
            (.step (by simp [inst3, inst12]) hStep3 rfl hV4
              (.step (by simp [inst4, inst12]) hStep4t hCpu4t hV5t hWalkTail))))
    have hLen : evs.length = 8 := by simp [evs, hEvsTail]
    refine ⟨evs, ms, f, hWalk, Or.inl hLen, by simp only [project, hLen, hEligNatNe, ne_eq, not_false_eq_true, ↓reduceIte],
      hX10, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [evs, hEvsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hS1sp, hS2sp, hS3sp, hR2_4]
    · intro ev hev acc hacc p hp
      simp only [evs, hEvsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [dataAccessesAt, inst0, hA0, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by rw [addr_add_nat]; simpa [addr_add_nat] using hEligRead j hj)
      · simp only [dataAccessesAt, inst1, hA0_1, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by rw [addr_add_nat]; simpa [addr_add_nat] using hBalRead j hj)
      · simp [dataAccessesAt, inst2] at hacc
      · simp [dataAccessesAt, inst3] at hacc
      · simp [dataAccessesAt, inst4] at hacc
      · simp only [List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by show Within a.out 8 _; simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj)
      · simp at hacc
      · simp at hacc
    · simp [project, dataBytes, evs, hEvsTail, dataAccessesAt, inst0, inst1, inst2, inst3, inst4,
        hA0, hA0_1]
    · simp [project, dataBytes, evs, hEvsTail, dataAccessesAt, inst0, inst1, inst2, inst3, inst4,
        hA0, hA0_1]
    · simp [project, calls, evs, hEvsTail]
  · -- Fall through (`0x08 -> 0x0c`): `elig = FAR_FUTURE_EPOCH`
    have hEligEqNat : u64At m (a.validator + 96) = 2 ^ 64 - 1 := by
      have heq := Classical.not_not.mp hEligNe
      rw [← hEligToNat, heq, hA6_4, hFFToNat]
    have hExec4nt : (executeSupported inst4).run next4 = .ok (.Retire_Success ()) next4 := by
      have hb := exec_BNE next4 s4 hVN4 hBN4.bare 20#13 16#5 12#5 hAl4
      dsimp only [inst4]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hEligNe)] at hb
      exact hb
    let m5 := setPC next4 (e.base + 12#64)
    let s5 : CPU := { s4 with pc := e.base + 12#64 }
    have hTarget4nt : next4.regs.get? .nextPC = some (e.base + 12#64) := by
      rw [← hFall4Pc]; exact lookup_setNextPC m4 _
    have hStep4nt : stepScalar.run m4 = .ok (some inst4) m5 :=
      run_stepScalar_base m4 m5 0x01061a63#32 inst4 hF4 (dec4 m4 hB4)
        (run_retireScalar m4 _ s4 hV4.regs 4 inst4 (e.base + 12#64) hExec4nt hTarget4nt)
    have hB5 : ScalarBoard m5 := hB4.of_system
      ((SystemRegistersAgree.setNextPC m4 _).trans (SystemRegistersAgree.setPC _ _))
    have hV5 : StateAgrees e.canRead m5 s5 := ⟨hVN4.setPC _, hV4.ram.of_mem_eq (by simp [m5, setPC, next4, setNextPC])⟩
    have hCode5 : ∀ i < 34, s5.mem (e.base + BitVec.ofNat 64 i) = (linkedBytes isElectra)[i]!.toBitVec :=
      fun i hi => hCode4 i hi
    obtain ⟨evsTail, ms, f, hWalkTail, hEvsLen, hTailLenEq, hX10, hRet, hUnch, hOut,
        hTailSp, hTailAcc, hTailRds, hTailWrs, hTailCalls⟩ :=
      exec_bal_check e m a hEnt isElectra hForkEq htext hImgRead hCanReadWin hWinCode hBaseAlign hPad34 hPad35 hAdm
        m5 s5 hB5 hV5 rfl hA1_4 hA3_4 hA5_4 hEligEqNat hR1_4 hR2_4 hPres4 hMem4 hCode5
    let evs :=
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu inst0, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩ :: evsTail
    have hCpu0 : s1 = cpuStep e.cpu inst0 := by
      rw [cpuStep_inst0, show e.cpu.reg 10#5 + 96#64 = addr (a.validator + 96) by rw [hA0, addr_add_nat]]
    have hBalS1 : read64Mem s1.mem (addr (a.validator + 80)) = balVal := by
      simp only [balVal, read64Mem, hS1M, hAdm.memory]
    have hCpu1 : s2 = cpuStep s1 inst1 := by
      rw [cpuStep_inst1, show s1.reg 10#5 + 80#64 = addr (a.validator + 80) by rw [hA0_1, addr_add_nat], hBalS1]
    have hCpu4nt : s5 = cpuStep s4 inst4 := by
      rw [cpuStep_inst4, ite_eq_right_of_eq_false _ _ (eq_false hEligNe)]
      exact congrArg (fun p => { s4 with pc := p }) hFall4Pc.symm
    have hWalk : SailWalk e.canRead e.sail e.cpu ms f evs :=
      .step (by simp [inst0, inst12]) hStep0 hCpu0 hV1
        (.step (by simp [inst1, inst12]) hStep1 hCpu1 hV2
          (.step (by simp [inst2, inst12]) hStep2 rfl hV3
            (.step (by simp [inst3, inst12]) hStep3 rfl hV4
              (.step (by simp [inst4, inst12]) hStep4nt hCpu4nt hV5 hWalkTail))))
    have hLen : evs.length = 12 ∨ evs.length = 13 := by
      rcases hEvsLen with h7 | h8
      · exact Or.inl (by simp [evs, h7])
      · exact Or.inr (by simp [evs, h8])
    have hSteps : (project e f evs).steps =
        (if u64At m (a.validator + 96) ≠ 2 ^ 64 - 1 then 8
         else if (if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                  else u64At m (a.validator + 80) = 32000000000) then 13 else 12) := by
      simp only [project, evs, List.length_cons, hTailLenEq, hEligEqNat, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hC : (if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80) else u64At m (a.validator + 80) = 32000000000) <;> simp [hC]
    refine ⟨evs, ms, f, hWalk, Or.inr hLen, hSteps, hX10, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hevTail
      · simp
      · simp [hS1sp]
      · simp [hS2sp]
      · simp [hS3sp]
      · simp [hR2_4]
      · rw [hTailSp ev hevTail]; simp
    · intro ev hev acc hacc p hp
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hevTail
      · simp only [dataAccessesAt, inst0, hA0, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by rw [addr_add_nat]; simpa [addr_add_nat] using hEligRead j hj)
      · simp only [dataAccessesAt, inst1, hA0_1, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by rw [addr_add_nat]; simpa [addr_add_nat] using hBalRead j hj)
      · simp [dataAccessesAt, inst2] at hacc
      · simp [dataAccessesAt, inst3] at hacc
      · simp [dataAccessesAt, inst4] at hacc
      · have hW := hTailAcc ev hevTail acc hacc p hp
        rw [hW.1]; exact Or.inr hW.2
    · simp only [project, dataBytes, evs, List.flatMap_cons, List.filter_append, List.flatMap_append]
      rw [hTailRds]
      simp [dataAccessesAt, inst0, inst1, inst2, inst3, inst4, hA0, hA0_1]
    · simp only [project, dataBytes, evs, List.flatMap_cons, List.filter_append, List.flatMap_append]
      rw [hTailWrs]
      simp [dataAccessesAt, inst0, inst1, inst2, inst3, inst4]
    · simp only [project, calls, evs, List.filterMap_cons]
      exact hTailCalls

/-! ## Exported Specification Proofs -/

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 13

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨⟨hFix, hAdm⟩, hVM⟩
  obtain ⟨evs, ms, f, hWalk, hLen, _, hX10, hRet, hUnch, hOut, hStk, hAcc, _, _, hCalls⟩ :=
    exec_summary e m a hEnt hFix hVM hAdm
  obtain ⟨_, _, hFixIm⟩ := hFix
  have hExecEq := hFixIm.2.2.2.2.2.2.2
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, hExecEq.symm ▸ hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  rw [hExecEq] at hWalk'
  obtain ⟨hm_eq, hf_eq, hevs_eq⟩ := SailWalk.unique hWalk hWalk'
  rw [← hf_eq, ← hevs_eq] at hProj'
  subst hProj'
  have hRet' : Returned e f' := by
    rcases f' with ⟨ms', fc'⟩
    dsimp only at hm_eq hf_eq
    rw [← hm_eq, ← hf_eq]
    exact hRet
  refine ⟨⟨⟨hX10, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet'⟩
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2; cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hW
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = false := by
      have := hAccMem.2; cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hR
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hR; exact Or.inl hR
  · intro p hnw _ _
    exact hUnch p hnw
  · intro hnz
    exact absurd hX10 hnz
  · intro _; rfl
  · intro c hc
    change c ∈ (project e f evs).calls at hc
    rw [hCalls] at hc
    cases hc
  · show stackUse e evs ≤ 0
    unfold stackUse
    have hFold : ∀ (l : List Event) (acc : Nat),
        acc ≤ 0 → (∀ ev ∈ l, (e.cpu.reg 2#5 - ev.sp).toNat = 0) →
        (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max acc ≤ 0 := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons hd tl ih =>
        intro acc ha hl
        apply ih
        · dsimp only; rw [hl hd (by simp)]; omega
        · intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)
    exact hFold _ 0 (by decide) hStk
  · show evs.length ≤ 13
    rcases hLen with h8 | h12 | h13 <;> omega

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨⟨hFix₁, hAdm₁⟩, hVM₁⟩ ⟨⟨hFix₂, hAdm₂⟩, hVM₂⟩
    hSame hAgree ⟨ev₁, hW₁, hP₁⟩ ⟨ev₂, hW₂, hP₂⟩
  change Env at e₁ e₂
  obtain ⟨evs₁, ms₁, fn₁, hw₁, _, hSteps₁, _, _, _, _, _, _, hrds₁, hwrs₁, hcls₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hFix₁ hVM₁ hAdm₁
  obtain ⟨evs₂, ms₂, fn₂, hw₂, _, hSteps₂, _, _, _, _, _, _, hrds₂, hwrs₂, hcls₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hFix₂ hVM₂ hAdm₂
  change Final at f₁ f₂
  obtain ⟨_, _, hFixIm₁⟩ := hFix₁
  obtain ⟨_, _, hFixIm₂⟩ := hFix₂
  have hExecEq₁ := hFixIm₁.2.2.2.2.2.2.2
  have hExecEq₂ := hFixIm₂.2.2.2.2.2.2.2
  rw [hExecEq₁] at hW₁
  rw [hExecEq₂] at hW₂
  obtain ⟨hm₁, hf₁, hevs₁⟩ := SailWalk.unique hw₁ hW₁
  obtain ⟨hm₂, hf₂, hevs₂⟩ := SailWalk.unique hw₂ hW₂
  rw [← hf₁, ← hevs₁] at hP₁
  rw [← hf₂, ← hevs₂] at hP₂
  subst hP₁; subst hP₂
  obtain ⟨hBase, hText, _, hBound, _, _, hSp, _⟩ := hSame
  have hFilterEq : (l : List Lantern.Reference.Address) →
      l.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      l.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro l
    apply List.filter_congr
    intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hiff : stack e₁ p ↔ stack e₂ p := by simp only [stack, hSp, hBound]
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      have hiff : image e₁ p ↔ image e₂ p := by simp [image, hBase, hText]
      cases h1 : decide (image e₁ p) <;> cases h2 : decide (image e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hs, hi]
  have hEligEq : u64At m₁ (a.validator + 96) = u64At m₂ (a.validator + 96) :=
    readLE_congr fun j hj => by
      apply congrArg (fun b => (⟨b⟩ : UInt8))
      exact hAgree (addr (a.validator + 96 + j))
        (by rw [← addr_add_nat]; exact addr_within_sub hEnt₁.2.1 (off := 96) (k := 8) (by omega) hj)
        id
  have hBalEq : u64At m₁ (a.validator + 80) = u64At m₂ (a.validator + 80) :=
    readLE_congr fun j hj => by
      apply congrArg (fun b => (⟨b⟩ : UInt8))
      exact hAgree (addr (a.validator + 80 + j))
        (by rw [← addr_add_nat]; exact addr_within_sub hEnt₁.2.1 (off := 80) (k := 8) (by omega) hj)
        id
  rw [hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂]
  refine ⟨hFilterEq _, hFilterEq _, rfl, rfl, ?_⟩
  show (project e₁ fn₁ evs₁).steps = (project e₂ fn₂ evs₂).steps
  exact hSteps₁.trans (by rw [hEligEq, hBalEq]; exact hSteps₂.symm)

/-! ## Non-Vacuity Witness (`phase0`, `mainnet`) -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x90000000#64
private def wRa : Addr := 0x80002000#64
private def wArgs : Args := ⟨.mainnet, .phase0, 0x80100000, 0x80200000⟩

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) ((linkedBytes false)[n]!.toBitVec)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 34) 0x80001022 2) 0x80100000 128) 0x80200000 8

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat && p.toNat < 0x80001024) ||
     (0x80100000 ≤ p.toNat && p.toNat < 0x80100080) ||
     (0x80200000 ≤ p.toNat && p.toNat < 0x80200008))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80200000 ≤ p.toNat && p.toNat < 0x80200008)

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001022 then (linkedBytes false)[p.toNat - 0x80001000]!.toBitVec
  else 0#8

private def wRegFn (r : Reg) : Addr :=
  if r = 0#5 then 0#64
  else if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.validator
  else if r = 11#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU :=
  { pc := wBase
    regs := wRegFn
    mem := wRefMem }

private def initGprs (m : SailMachine) (f : Reg → Addr) : SailMachine :=
  (List.range 32).foldl (fun acc i => writeGpr acc (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m

private def wSail : SailMachine :=
  setPC (initGprs { scalarBoardState with mem := wInitMem } wRegFn) wBase

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 34
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := ScalarBoard wSail
    placed := RAMWindow wBase 36 ∧ wBase.toNat % 4 = 0 ∧
      (∀ i < 34, wCPU.mem (wBase + BitVec.ofNat 64 i) = (linkedBytes false)[i]!.toBitVec) ∧
      wCanRead (wBase + 34#64) 1 = true ∧ wCanRead (wBase + 35#64) 1 = true
    imageRead := ∀ p, Lantern.Reference.Within wBase.toNat 34 p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some ((linkedBytes false)[k - base]!.toBitVec) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hVal) | hOut
  · by_cases hlt : p.toNat < 0x80001022
    · have hRef : wRefMem p = (linkedBytes false)[p.toNat - 0x80001000]!.toBitVec := by
        dsimp only [wRefMem]
        split
        · rfl
        · omega
      rw [hRef]
      have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34 := ⟨hCode.1, by omega⟩
      have hpad : ¬(0x80001022 ≤ p.toNat ∧ p.toNat < 0x80001022 + 2) := by omega
      have h1 : ¬(0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + 128) := by omega
      have h2 : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8) := by omega
      simp only [hc.1, hc.2, hpad, h1, h2, and_self, ↓reduceIte]
    · have hRef : wRefMem p = 0#8 := by
        dsimp only [wRefMem]
        split
        · omega
        · rfl
      rw [hRef]
      have hpad : 0x80001022 ≤ p.toNat ∧ p.toNat < 0x80001022 + 2 := ⟨by omega, by omega⟩
      have h1 : ¬(0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + 128) := by omega
      have h2 : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8) := by omega
      simp only [hpad.1, hpad.2, h1, h2, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      dsimp only [wRefMem]
      split
      · omega
      · rfl
    rw [hRef]
    have h1 : 0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + 128 := ⟨hVal.1, by omega⟩
    have h2 : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8) := by omega
    simp only [h1.1, h1.2, h2, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      dsimp only [wRefMem]
      split
      · omega
      · rfl
    rw [hRef]
    have h2 : 0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8 := ⟨hOut.1, by omega⟩
    simp only [h2.1, h2.2, and_self, ↓reduceIte]

private def wGprIndex : Register → Reg
  | .x1 => 1#5 | .x2 => 2#5 | .x3 => 3#5 | .x4 => 4#5 | .x5 => 5#5 | .x6 => 6#5 | .x7 => 7#5
  | .x8 => 8#5 | .x9 => 9#5 | .x10 => 10#5 | .x11 => 11#5 | .x12 => 12#5 | .x13 => 13#5
  | .x14 => 14#5 | .x15 => 15#5 | .x16 => 16#5 | .x17 => 17#5 | .x18 => 18#5 | .x19 => 19#5
  | .x20 => 20#5 | .x21 => 21#5 | .x22 => 22#5 | .x23 => 23#5 | .x24 => 24#5 | .x25 => 25#5
  | .x26 => 26#5 | .x27 => 27#5 | .x28 => 28#5 | .x29 => 29#5 | .x30 => 30#5 | .x31 => 31#5
  | _ => 0#5

private theorem wGpr_index (r : Reg) : wGprIndex (gpr r).val = r := by
  have h : ∀ n : Nat, n < 32 → wGprIndex (gpr (BitVec.ofNat 5 n)).val = BitVec.ofNat 5 n := by
    intro n hn
    match n with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => decide
    | _ + 32 => omega
  simpa using h r.toNat r.isLt

private theorem wGpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  have h1 := congrArg wGprIndex h
  simpa [wGpr_index] using h1

private theorem wGpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  intro h
  have h0 : wGprIndex (gpr r).val = 0#5 := by rw [h]; rfl
  rw [wGpr_index] at h0
  subst h0; exact absurd h (by decide)

private theorem systemRegs_foldl_writeGpr (l : List Nat) (m : SailMachine) (f : Reg → Addr) :
    SystemRegistersAgree m
      (l.foldl (fun acc i => writeGpr acc (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m) := by
  induction l generalizing m with
  | nil => exact fun _ _ => rfl
  | cons hd tl ih =>
    exact (SystemRegistersAgree.writeGpr m (BitVec.ofNat 5 hd) (f (BitVec.ofNat 5 hd))).trans
      (ih (writeGpr m (BitVec.ofNat 5 hd) (f (BitVec.ofNat 5 hd))))

private theorem mem_foldl_writeGpr (l : List Nat) (m : SailMachine) (f : Reg → Addr) :
    (l.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m).mem = m.mem := by
  induction l generalizing m with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldl_cons]
    rw [ih, writeGpr_mem]

private theorem readGpr_writeGpr (m : SailMachine) (d r : Reg) (v : Addr) :
    readGpr (writeGpr m d v) r =
      if r = 0 then some 0 else if r = d then some v else readGpr m r := by
  by_cases hz : r = 0
  · subst hz; simp only [readGpr, ↓reduceIte]
  by_cases hd : d = 0
  · subst hd; simp only [writeGpr, hz, ↓reduceIte]
  by_cases hr : r = d
  · subst hr; simp only [readGpr, writeGpr, hz, ↓reduceIte, Std.ExtDHashMap.get?_insert_self,
      Option.map_some, cast_cast, cast_eq]
  · simp only [hz, ↓reduceIte, hr, writeGpr, hd, readGpr]
    have hkey : (gpr d).val ≠ (gpr r).val := fun h => hr (wGpr_injective h).symm
    rw [Std.ExtDHashMap.get?_insert]; simp [hkey]

private theorem readGpr_foldl_writeGpr (l : List Nat) (m : SailMachine) (f : Reg → Addr)
    (r : Reg) (hr : r ≠ 0) (hin : r.toNat ∈ l) (hlt : ∀ x ∈ l, x < 32) :
    readGpr (l.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m) r =
      some (f r) := by
  induction l generalizing m with
  | nil => cases hin
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    by_cases hmem : r.toNat ∈ tl
    · exact ih (writeGpr m (BitVec.ofNat 5 hd) (f (BitVec.ofNat 5 hd))) hmem
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    · have heq : r.toNat = hd := (List.mem_cons.mp hin).resolve_right hmem
      have hrd : r = BitVec.ofNat 5 hd := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← heq]; exact r.isLt), heq]
      have hPres : ∀ l' : List Nat, r.toNat ∉ l' → (∀ x ∈ l', x < 32) → ∀ m',
          readGpr (l'.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m') r =
            readGpr m' r := by
        intro l' hl' hlt' m'
        induction l' generalizing m' with
        | nil => rfl
        | cons hd' tl' ih' =>
          simp only [List.foldl_cons]
          rw [ih' (fun hm => hl' (List.mem_cons_of_mem _ hm))
            (fun x hx => hlt' x (List.mem_cons_of_mem _ hx))]
          have hneNat : r.toNat ≠ hd' := fun h => hl' (h ▸ List.mem_cons_self)
          have hltHd' : hd' < 32 := hlt' hd' List.mem_cons_self
          have hne : r ≠ BitVec.ofNat 5 hd' := fun h => by
            apply hneNat; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltHd']
          simp only [readGpr_writeGpr, hr, hne, ↓reduceIte]
      rw [hPres tl hmem (fun x hx => hlt x (List.mem_cons_of_mem _ hx)),
        readGpr_writeGpr]
      simp only [hr, ↓reduceIte]
      split
      · rw [← hrd]
      · contradiction

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS0 : ScalarBoard { scalarBoardState with mem := wInitMem } :=
    ⟨scalarBoardState_board.misa, scalarBoardState_board.privilege, scalarBoardState_board.status,
     scalarBoardState_board.security, scalarBoardState_board.pmpConfig,
     scalarBoardState_board.pmpAddresses, scalarBoardState_board.htif, scalarBoardState_board.pma⟩
  have hBoardW : ScalarBoard wSail :=
    hBoardS0.of_system
      ((systemRegs_foldl_writeGpr (List.range 32) { scalarBoardState with mem := wInitMem } wRegFn).trans
        (SystemRegistersAgree.setPC _ _))
  have hRegsW : RegistersAgree wSail wCPU := by
    constructor
    · exact Std.ExtDHashMap.get?_insert_self
    · intro r
      by_cases hz : r = 0
      · subst hz; simp [readGpr, CPU.reg]
      · have hnePC : Register.PC ≠ (gpr r).val := Ne.symm (wGpr_ne_pc r)
        have hReadPC : readGpr wSail r =
            readGpr (initGprs { scalarBoardState with mem := wInitMem } wRegFn) r := by
          change readGpr (setPC (initGprs { scalarBoardState with mem := wInitMem } wRegFn) wBase) r = _
          dsimp only [readGpr, setPC]
          simp only [hz, ↓reduceIte, Std.ExtDHashMap.get?_insert]
          split
          · rename_i h; exact absurd (eq_of_beq h) hnePC
          · rfl
        rw [hReadPC, initGprs, readGpr_foldl_writeGpr _ _ _ r hz
          (List.mem_range.mpr r.isLt) (fun _ hx => List.mem_range.mp hx)]
        have hz' : r ≠ 0#5 := hz
        simp [CPU.reg, wCPU, hz']
  have hRamW : RAMAgrees wCanRead wRefMem wSail := by
    intro p hp
    have hMemEq : wSail.mem = wInitMem := by
      simp only [wSail, setPC, initGprs, mem_foldl_writeGpr]
    rw [hMemEq]
    exact wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : RAMWindow wBase 36 ∧ wBase.toNat % 4 = 0 ∧
      (∀ i < 34, wCPU.mem (wBase + BitVec.ofNat 64 i) = (linkedBytes false)[i]!.toBitVec) ∧
      wCanRead (wBase + 34#64) 1 = true ∧ wCanRead (wBase + 35#64) 1 = true := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_, by decide, by decide⟩
    have hSub : (wBase + BitVec.ofNat 64 i - wBase).toNat = i := by
      have hCancel : wBase + BitVec.ofNat 64 i - wBase = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        simp [wBase, BitVec.toNat_add, BitVec.toNat_sub]
        omega
      rw [hCancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001022 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ p, Lantern.Reference.Within wBase.toNat 34 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hp.1, by omega⟩)
  have hHasImW : HasImage wEnv ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, by simp [wEnv], by simp [wEnv, image], fun p hp => by
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with (h | h) | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  have hFixW : fixEnv wEnv := ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], hHasImW⟩
  have hVMW : VariantMatch wEnv wArgs.preset wArgs.fork :=
    ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], rfl, rfl, hHasImW⟩
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  · refine ⟨by decide, by unfold Fits; simp [wArgs], by decide, by unfold Fits; simp [wArgs],
      Or.inr (by simp [wArgs])⟩
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, wArgs]
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp hImg
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      unfold image Within at hImg
      have hwb : wBase.toNat = 0x80001000 := by decide
      simp only [wEnv] at hImg
      rw [hwb] at hImg
      omega
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      change readable wRefMem wArgs p at hp
      unfold readable Within at hp
      simp only [wArgs] at hp
      exact Or.inl (Or.inr hp)
    · intro p hp
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      refine ⟨?_, ?_⟩
      · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr hp
      · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact hp

end Witness

end Lantern.RISCV64.lantern_is_eligible_for_activation_queue
end
