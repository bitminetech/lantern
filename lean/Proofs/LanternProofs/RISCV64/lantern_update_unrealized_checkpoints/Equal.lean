import LanternReference.UpdateUnrealizedCheckpoints
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_update_unrealized_checkpointsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_unrealized_checkpoints` (`fork` object, 114 bytes, 1 image, 16 variants,
presets `mainnet`/`minimal`, forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`)
over `LeanRV64D` (`stepScalar`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_update_unrealized_checkpoints

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_update_unrealized_checkpoints
open Lantern.Reference
open Lantern.Reference.UpdateUnrealizedCheckpoints
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.UpdateUnrealizedCheckpoints.spec
abbrev argsList := Lantern.Reference.UpdateUnrealizedCheckpoints.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 29

/-! ## Code Image, Relocations & Decoding -/

/-- Fetch-aligned text span (`0x70` = 112 is 4B-aligned; 2 trailing padding bytes for Sail fetch). -/
def fetchTextBytes : Nat := 116

/-- Linked byte at `i`, resolving:
    - `+0x0c` (`R_RISCV_BRANCH` to `.local+0x38`): `0x0308f663` (`bgeu a7, a6, +44`)
    - `+0x44` (`R_RISCV_BRANCH` to `.local+0x70`): `0x0308f663` (`bgeu a7, a6, +44`). -/
def linkedByte (i : Nat) : BitVec 8 :=
  if i = 0x0d then 0xf6#8
  else if i = 0x0f then 0x03#8
  else if i = 0x45 then 0xf6#8
  else if i = 0x47 then 0x03#8
  else BitVec.ofNat 8 bytes0[i]!.toNat

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

section
set_option maxRecDepth 100000
private theorem bytes0_size : bytes0.size = 114 := by decide

private theorem lw_00 : lWord 0x00 = 0x06850693#32 := by decide
private theorem lw_04 : lWord 0x04 = 0x0005b803#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x0006b883#32 := by decide
private theorem lw_0c : lWord 0x0c = 0x0308f663#32 := by decide
private theorem lw_10 : lWord 0x10 = 0x0005b803#32 := by decide
private theorem lw_14 : lWord 0x14 = 0x0085b883#32 := by decide
private theorem lw_18 : lWord 0x18 = 0x0106b023#32 := by decide
private theorem lw_1c : lWord 0x1c = 0x0116b423#32 := by decide
private theorem lw_20 : lWord 0x20 = 0x0105b803#32 := by decide
private theorem lw_24 : lWord 0x24 = 0x0185b883#32 := by decide
private theorem lw_28 : lWord 0x28 = 0x0106b823#32 := by decide
private theorem lw_2c : lWord 0x2c = 0x0116bc23#32 := by decide
private theorem lw_30 : lWord 0x30 = 0x0205b803#32 := by decide
private theorem lw_34 : lWord 0x34 = 0x0306b023#32 := by decide
private theorem lw_38 : lWord 0x38 = 0x09050693#32 := by decide
private theorem lw_3c : lWord 0x3c = 0x00063803#32 := by decide
private theorem lw_40 : lWord 0x40 = 0x0006b883#32 := by decide
private theorem lw_44 : lWord 0x44 = 0x0308f663#32 := by decide
private theorem lw_48 : lWord 0x48 = 0x00063803#32 := by decide
private theorem lw_4c : lWord 0x4c = 0x00863883#32 := by decide
private theorem lw_50 : lWord 0x50 = 0x0106b023#32 := by decide
private theorem lw_54 : lWord 0x54 = 0x0116b423#32 := by decide
private theorem lw_58 : lWord 0x58 = 0x01063803#32 := by decide
private theorem lw_5c : lWord 0x5c = 0x01863883#32 := by decide
private theorem lw_60 : lWord 0x60 = 0x0106b823#32 := by decide
private theorem lw_64 : lWord 0x64 = 0x0116bc23#32 := by decide
private theorem lw_68 : lWord 0x68 = 0x02063803#32 := by decide
private theorem lw_6c : lWord 0x6c = 0x0306b023#32 := by decide
private theorem lh_70 : lHalf 0x70 = 0x8082#16 := by decide
private theorem rvc_00 : isRVC (lHalf 0) = false := by decide
private theorem rvc_38 : isRVC (lHalf 56) = false := by decide
end

/-! ## Decoded Instructions -/

private abbrev iAddJ : instruction := .Make_instruction_I (.ITYPE (0x68#12, .Regidx 10#5, .Regidx 13#5, .ADDI))
private abbrev iAddF : instruction := .Make_instruction_I (.ITYPE (0x90#12, .Regidx 10#5, .Regidx 13#5, .ADDI))
private abbrev iLdSrc0 (src : Reg) : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx src, .Regidx 16#5, false, 8))
private abbrev iLdDst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 13#5, .Regidx 17#5, false, 8))
private abbrev iBgeu : instruction := .Make_instruction_B (.BTYPE (44#13, .Regidx 16#5, .Regidx 17#5, .BGEU))
private abbrev iLdSrc8 (src : Reg) : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx src, .Regidx 17#5, false, 8))
private abbrev iSd0 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 13#5, 8))
private abbrev iSd8 : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 13#5, 8))
private abbrev iLdSrc16 (src : Reg) : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx src, .Regidx 16#5, false, 8))
private abbrev iLdSrc24 (src : Reg) : instruction := .Make_instruction_L (.LOAD (24#12, .Regidx src, .Regidx 17#5, false, 8))
private abbrev iSd16 : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 13#5, 8))
private abbrev iSd24 : instruction := .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 13#5, 8))
private abbrev iLdSrc32 (src : Reg) : instruction := .Make_instruction_L (.LOAD (32#12, .Regidx src, .Regidx 16#5, false, 8))
private abbrev iSd32 : instruction := .Make_instruction_S (.STORE (32#12, .Regidx 16#5, .Regidx 13#5, 8))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addJ (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06850693#32).run m = .ok iAddJ m := by
  unfold ext_decode encdec_backwards iAddJ
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addF (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09050693#32).run m = .ok iAddF m := by
  unfold ext_decode encdec_backwards iAddF
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a1_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0005b803#32).run m = .ok (iLdSrc0 11#5) m := by
  unfold ext_decode encdec_backwards iLdSrc0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a2_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00063803#32).run m = .ok (iLdSrc0 12#5) m := by
  unfold ext_decode encdec_backwards iLdSrc0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_dst0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0006b883#32).run m = .ok iLdDst0 m := by
  unfold ext_decode encdec_backwards iLdDst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0308f663#32).run m = .ok iBgeu m := by
  unfold ext_decode encdec_backwards iBgeu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a1_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0085b883#32).run m = .ok (iLdSrc8 11#5) m := by
  unfold ext_decode encdec_backwards iLdSrc8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a2_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00863883#32).run m = .ok (iLdSrc8 12#5) m := by
  unfold ext_decode encdec_backwards iLdSrc8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106b023#32).run m = .ok iSd0 m := by
  unfold ext_decode encdec_backwards iSd0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0116b423#32).run m = .ok iSd8 m := by
  unfold ext_decode encdec_backwards iSd8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a1_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0105b803#32).run m = .ok (iLdSrc16 11#5) m := by
  unfold ext_decode encdec_backwards iLdSrc16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a2_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01063803#32).run m = .ok (iLdSrc16 12#5) m := by
  unfold ext_decode encdec_backwards iLdSrc16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a1_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0185b883#32).run m = .ok (iLdSrc24 11#5) m := by
  unfold ext_decode encdec_backwards iLdSrc24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a2_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01863883#32).run m = .ok (iLdSrc24 12#5) m := by
  unfold ext_decode encdec_backwards iLdSrc24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106b823#32).run m = .ok iSd16 m := by
  unfold ext_decode encdec_backwards iSd16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0116bc23#32).run m = .ok iSd24 m := by
  unfold ext_decode encdec_backwards iSd24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a1_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0205b803#32).run m = .ok (iLdSrc32 11#5) m := by
  unfold ext_decode encdec_backwards iLdSrc32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a2_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02063803#32).run m = .ok (iLdSrc32 12#5) m := by
  unfold ext_decode encdec_backwards iLdSrc32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0306b023#32).run m = .ok iSd32 m := by
  unfold ext_decode encdec_backwards iSd32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m b.bare]

/-! ## Contract Machine Setup -/

def CodePlaced (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base fetchTextBytes ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, _, false, 8)) =>
      [⟨false, s.reg rs1 + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx rs1, 8)) =>
      [⟨true, s.reg rs1 + imm.signExtend 64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_addi (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64) := rfl

private theorem cpuStep_load8 (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) := rfl

private theorem cpuStep_store8 (s : CPU) (imm : BitVec 12) (rs2 rs1 : Reg) :
    cpuStep s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) =
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) } := rfl

private theorem cpuStep_bgeu (s : CPU) (imm : BitVec 13) (rs2 rs1 : Reg) :
    cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU))) =
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

private inductive SailSeg (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil (m : SailMachine) (s : CPU) : SailSeg canRead m s m s []
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      instRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailSeg canRead m1 s1 m' s' evs →
      SailSeg canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailSeg.append {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (a : SailSeg canRead m0 s0 m1 s1 evs1)
    (b : SailSeg canRead m1 s1 m2 s2 evs2) :
    SailSeg canRead m0 s0 m2 s2 (evs1 ++ evs2) := by
  induction a with
  | nil => exact b
  | step hr hs hcpu hst _ ih => exact .step hr hs hcpu hst (ih b)

private theorem SailSeg.toWalk {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (a : SailSeg canRead m0 s0 m1 s1 evs1)
    (b : SailWalk canRead m1 s1 m2 s2 evs2) :
    SailWalk canRead m0 s0 m2 s2 (evs1 ++ evs2) := by
  induction a with
  | nil => exact b
  | step hr hs hcpu hst _ ih => exact .step hr hs hcpu hst (ih b)

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Address, Arithmetic, and Memory Helpers -/

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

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

private theorem code_readValue_2 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]; rfl

private theorem code_readValue_4 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]; rfl

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem code_canReadSpan {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hwin : RAMWindow base fetchTextBytes)
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have hoj : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoj, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base fetchTextBytes) (hoff : off < fetchTextBytes) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem extractLsb'_read64Mem (m : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    (read64Mem m (addr a)).extractLsb' (8 * j) 8 = m (addr (a + j)) := by
  have h1 : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k _ =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hb : ∀ k, (m (addr (a + k))).toNat < 256 := fun k => (m _).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (2 ^ (8 * j) : Nat) = 256 ^ j by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul],
      read64Mem_eq_u64At m a hfit]
  simp only [u64At, readLE, byteAt, UInt8.toNat,
    show a + (1 + 1) = a + 2 from rfl,
    show a + (1 + (1 + 1)) = a + 3 from rfl,
    show a + (1 + (1 + (1 + 1))) = a + 4 from rfl,
    show a + (1 + (1 + (1 + (1 + 1)))) = a + 5 from rfl,
    show a + (1 + (1 + (1 + (1 + (1 + 1))))) = a + 6 from rfl,
    show a + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) = a + 7 from rfl]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
     have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
     simp only [Nat.add_zero] at b0 ⊢
     simp only [Nat.pow_zero, Nat.pow_succ, Nat.div_one]
     omega)

private theorem codePlaced_store64Mem {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) (dst : Nat) (hfit : Fits dst 8) (v : BitVec 64)
    (hno : ∀ i < bytes0.size, ¬Within dst 8 (base + BitVec.ofNat 64 i)) :
    CodePlaced base (store64Mem mem (addr dst) v) := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  rw [store64Mem_outside mem dst v hfit _ (hno i hi), hpl.2.2 i hi]

private theorem u64At_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (b₁ b₂ : Nat)
    (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  have go : ∀ n o₁ o₂, (∀ j < n, m₁ (addr (o₁ + j)) = m₂ (addr (o₂ + j))) →
      readLE m₁ o₁ n = readLE m₂ o₂ n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro o₁ o₂ hb
      have h0 : byteAt m₁ o₁ = byteAt m₂ o₂ := by
        simp only [byteAt]; exact congrArg UInt8.ofBitVec (by simpa using hb 0 (by omega))
      have hrest := ih (o₁ + 1) (o₂ + 1) (fun j hj => by
        rw [show o₁ + 1 + j = o₁ + (j + 1) by omega, show o₂ + 1 + j = o₂ + (j + 1) by omega]
        exact hb (j + 1) (by omega))
      simp only [readLE, h0, hrest]
  exact go 8 b₁ b₂ h

private theorem holdsCheckpoint_of_mem_eq {m₁ m₂ : Lantern.Reference.Memory} {dst : Nat}
    {cp : EthLib.Consensus.Checkpoint} (h : HoldsCheckpoint m₁ dst cp)
    (heq : ∀ i < 40, m₂ (addr (dst + i)) = m₁ (addr (dst + i))) :
    HoldsCheckpoint m₂ dst cp := by
  refine ⟨?_, fun i => ?_⟩
  · have hu := u64At_eq_of_bytes m₂ m₁ dst dst (fun j hj => heq j (by omega))
    simpa [CHECKPOINT_EPOCH] using hu.trans h.1
  · have hb := h.2 i
    simp only [CHECKPOINT_ROOT, byteAt] at hb ⊢
    have hi8 : m₂ (addr (dst + 8 + i.val)) = m₁ (addr (dst + 8 + i.val)) := by
      rw [Nat.add_assoc]; exact heq (8 + i.val) (by omega)
    rw [hi8]; exact hb

private theorem dataBytes_append (e : Env) (w : Bool) (l₁ l₂ : List Event) :
    dataBytes e w (l₁ ++ l₂) = dataBytes e w l₁ ++ dataBytes e w l₂ := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (l₁ l₂ : List Event) :
    calls e (l₁ ++ l₂) = calls e l₁ ++ calls e l₂ := by
  simp [calls, List.filterMap_append]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hsp' : (e₁.cpu.reg 2).toNat = (e₂.cpu.reg 2).toNat := congrArg BitVec.toNat hsp
  have hs : stack e₁ p ↔ stack e₂ p := by simp only [stack, hbound, hsp']
  have hi : image e₁ p ↔ image e₂ p := by simp only [image, hbase, htext]
  simp only [pubFilter, decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private def raiseReads (srcAddr dstAddr : Nat) (copy : Bool) : List Lantern.Reference.Address :=
  (List.range 8).map (fun j => addr (srcAddr + j)) ++
  (List.range 8).map (fun j => addr (dstAddr + j)) ++
  if copy then
    (List.range 8).map (fun j => addr (srcAddr + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 8 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 16 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 24 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 32 + j))
  else []

private def raiseWrites (dstAddr : Nat) (copy : Bool) : List Lantern.Reference.Address :=
  if copy then
    (List.range 8).map (fun j => addr (dstAddr + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 8 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 16 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 24 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 32 + j))
  else []

private theorem raiseReads_mem {p : Lantern.Reference.Address} {srcAddr dstAddr : Nat} {copy : Bool}
    (hp : p ∈ raiseReads srcAddr dstAddr copy)
    (hSF : Fits srcAddr 40) (hDF : Fits dstAddr 40) :
    Within srcAddr 40 p ∨ Within dstAddr 40 p := by
  unfold raiseReads at hp
  by_cases hc : copy
  · simp only [hc, ite_true, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · left; rw [← addr_add_nat srcAddr j (by unfold Fits at hSF; omega)]; simpa using addr_within_sub hSF (off := 0) (by omega) hj
    · right; rw [← addr_add_nat dstAddr j (by unfold Fits at hDF; omega)]; simpa using addr_within_sub hDF (off := 0) (by omega) hj
    · left; rw [← addr_add_nat srcAddr j (by unfold Fits at hSF; omega)]; simpa using addr_within_sub hSF (off := 0) (by omega) hj
    · left; rw [← addr_add_nat (srcAddr + 8) j (by unfold Fits at hSF; omega)]; exact addr_within_sub hSF (off := 8) (by omega) hj
    · left; rw [← addr_add_nat (srcAddr + 16) j (by unfold Fits at hSF; omega)]; exact addr_within_sub hSF (off := 16) (by omega) hj
    · left; rw [← addr_add_nat (srcAddr + 24) j (by unfold Fits at hSF; omega)]; exact addr_within_sub hSF (off := 24) (by omega) hj
    · left; rw [← addr_add_nat (srcAddr + 32) j (by unfold Fits at hSF; omega)]; exact addr_within_sub hSF (off := 32) (by omega) hj
  · simp only [hc, Bool.false_eq_true, ite_false, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · left; rw [← addr_add_nat srcAddr j (by unfold Fits at hSF; omega)]; simpa using addr_within_sub hSF (off := 0) (by omega) hj
    · right; rw [← addr_add_nat dstAddr j (by unfold Fits at hDF; omega)]; simpa using addr_within_sub hDF (off := 0) (by omega) hj

private theorem raiseWrites_mem {p : Lantern.Reference.Address} {dstAddr : Nat} {copy : Bool}
    (hp : p ∈ raiseWrites dstAddr copy) (hDF : Fits dstAddr 40) :
    Within dstAddr 40 p := by
  unfold raiseWrites at hp
  by_cases hc : copy
  · simp only [hc, ite_true, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · rw [← addr_add_nat dstAddr j (by unfold Fits at hDF; omega)]; simpa using addr_within_sub hDF (off := 0) (by omega) hj
    · rw [← addr_add_nat (dstAddr + 8) j (by unfold Fits at hDF; omega)]; exact addr_within_sub hDF (off := 8) (by omega) hj
    · rw [← addr_add_nat (dstAddr + 16) j (by unfold Fits at hDF; omega)]; exact addr_within_sub hDF (off := 16) (by omega) hj
    · rw [← addr_add_nat (dstAddr + 24) j (by unfold Fits at hDF; omega)]; exact addr_within_sub hDF (off := 24) (by omega) hj
    · rw [← addr_add_nat (dstAddr + 32) j (by unfold Fits at hDF; omega)]; exact addr_within_sub hDF (off := 32) (by omega) hj
  · simp [hc] at hp

private theorem dataBytes_single (e : Env) (ev : Event) (w : Bool) (a : Nat) (n : Nat)
    (hfit : Fits a n) (hev : ev.accesses = [⟨w, addr a, n⟩]) :
    dataBytes e w [ev] = ((List.range n).map (fun j => addr (a + j))).filter (pubFilter e) := by
  have ha : DataAccess.addresses ⟨w, addr a, n⟩ = (List.range n).map (fun j => addr (a + j)) := by
    simp only [DataAccess.addresses]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact addr_add_nat a j (by unfold Fits at hfit; omega)
  simp [dataBytes, hev, ha]
  rfl

private theorem u64At_eq_of_mem_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  u64At_eq_of_bytes m₁ m₂ a a h

/-! ## Generic Instruction Step Lemmas -/

private theorem step_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) (heven : off % 2 = 0)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (imm : BitVec 12) (rs1 rd : Reg) (w : BitVec 32)
    (hlw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (hdec : ∀ m' (_b' : ScalarBoard m'),
      (ext_decode w).run m' = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m') :
    let inst : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hft : off + 4 ≤ fetchTextBytes := by
    have hb := bytes0_size; dsimp only [fetchTextBytes]; omega
  have hft_off : off < fetchTextBytes := by omega
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hlw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hrvc
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 heven hpl.1 hft_off
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft
  let inst : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm.signExtend 64)) := by
    simpa [inst] using exec_ITYPE next s (hagree.regs.next pc') imm rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 inst rd (s.reg rs1 + imm.signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnrvc inst (hdec m hboard) hret, hb', hag'⟩

private theorem step_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) (heven : off % 2 = 0)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (imm : BitVec 12) (rs1 rd : Reg) (w : BitVec 32)
    (hlw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (hdec : ∀ m' (_b' : ScalarBoard m'),
      (ext_decode w).run m' = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) m')
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg rs1 + imm.signExtend 64) 8 = true) :
    let inst : instruction := .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hft : off + 4 ≤ fetchTextBytes := by
    have hb := bytes0_size; dsimp only [fetchTextBytes]; omega
  have hft_off : off < fetchTextBytes := by omega
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hlw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hrvc
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 heven hpl.1 hft_off
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft
  let inst : instruction := .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))) :=
    execute_LOAD8_RAM next s rs1 rd imm
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin hal hspan
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 inst rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnrvc inst (hdec m hboard) hret, hb', hag'⟩

private theorem step_store8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) (heven : off % 2 = 0)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (imm : BitVec 12) (src rs1 : Reg) (w : BitVec 32)
    (hlw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (hdec : ∀ m' (_b' : ScalarBoard m'),
      (ext_decode w).run m' = .ok (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx rs1, 8))) m')
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst : instruction := .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx rs1, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hft : off + 4 ≤ fetchTextBytes := by
    have hb := bytes0_size; dsimp only [fetchTextBytes]; omega
  have hft_off : off < fetchTextBytes := by omega
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hlw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hrvc
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 heven hpl.1 hft_off
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft
  let inst : instruction := .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx rs1, 8))
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src rs1 imm hwin hal
  change StateAgrees canRead m' (cpuStep s inst) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnrvc inst (hdec m hboard) hret, hb', hag'⟩

private theorem step_bgeu44 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) (heven : off % 2 = 0)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hlw : lWord off = 0x0308f663#32) (hrvc : isRVC (lHalf off) = false) :
    ∃ m', stepScalar.run m = .ok (some iBgeu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeu) := by
  have hft : off + 4 ≤ fetchTextBytes := by
    have hb := bytes0_size; dsimp only [fetchTextBytes]; omega
  have hft_off : off < fetchTextBytes := by omega
  have hread4 : readValue s.mem s.pc 4 = 0x0308f663#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hlw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hrvc
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 heven hpl.1 hft_off
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (44#13 : BitVec 13).signExtend 64 = 44#64 := by decide
  have himm2 : ((44#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBgeu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 16#5).toNat ≤ (s.reg 17#5).toNat) = true then setNextPC next (s.pc + 44#64) else next) := by
    have he := run_BTYPE_BGEU next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 17#5 16#5 44#13 himm2 hmod2
    rw [himm_eq] at he
    by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 17#5).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBgeu (decide ((s.reg 16#5).toNat ≤ (s.reg 17#5).toNat)) (s.pc + 44#64) hexec
  have hstep := stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0308f663#32 hread4 hnrvc iBgeu (dec_bgeu m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 16#5).toNat ≤ (s.reg 17#5).toNat) = true then s.pc + 44#64 else pc' } =
      cpuStep s iBgeu := by
    dsimp only [cpuStep, iLdSrc0, iLdDst0, iBgeu, iLdSrc8, iSd0, iSd8, iLdSrc16, iLdSrc24, iSd16, iSd24, iLdSrc32, iSd32, iAddJ, iAddF, iRet, pc', himm_eq]
    by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 17#5).toNat <;> simp [hc, himm_eq]
  rw [hcpu] at hag'
  exact ⟨m', hstep, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 112)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by rw [bytes0_size]; decide)).trans lh_70
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by dsimp only [fetchTextBytes]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by dsimp only [fetchTextBytes]; omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by dsimp only [fetchTextBytes]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by dsimp only [fetchTextBytes]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by dsimp only [fetchTextBytes]; omega)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported iRet).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag'⟩

/-! ## Reusable 40-Byte Checkpoint Raise Block -/

private structure RaiseCode (off0 : Nat) (srcReg : Reg) where
  w0 : BitVec 32
  w1 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32
  w10 : BitVec 32
  w11 : BitVec 32
  w12 : BitVec 32
  hoff : off0 + 52 ≤ bytes0.size
  heven : off0 % 2 = 0
  hlw0 : lWord (off0 + 0) = w0
  hrvc0 : isRVC (lHalf (off0 + 0)) = false
  hdec0 : ∀ m (_b : ScalarBoard m), (ext_decode w0).run m = .ok (iLdSrc0 srcReg) m
  hlw1 : lWord (off0 + 4) = w1
  hrvc1 : isRVC (lHalf (off0 + 4)) = false
  hdec1 : ∀ m (_b : ScalarBoard m), (ext_decode w1).run m = .ok iLdDst0 m
  hlw2 : lWord (off0 + 8) = 0x0308f663#32
  hrvc2 : isRVC (lHalf (off0 + 8)) = false
  hlw3 : lWord (off0 + 12) = w3
  hrvc3 : isRVC (lHalf (off0 + 12)) = false
  hdec3 : ∀ m (_b : ScalarBoard m), (ext_decode w3).run m = .ok (iLdSrc0 srcReg) m
  hlw4 : lWord (off0 + 16) = w4
  hrvc4 : isRVC (lHalf (off0 + 16)) = false
  hdec4 : ∀ m (_b : ScalarBoard m), (ext_decode w4).run m = .ok (iLdSrc8 srcReg) m
  hlw5 : lWord (off0 + 20) = w5
  hrvc5 : isRVC (lHalf (off0 + 20)) = false
  hdec5 : ∀ m (_b : ScalarBoard m), (ext_decode w5).run m = .ok iSd0 m
  hlw6 : lWord (off0 + 24) = w6
  hrvc6 : isRVC (lHalf (off0 + 24)) = false
  hdec6 : ∀ m (_b : ScalarBoard m), (ext_decode w6).run m = .ok iSd8 m
  hlw7 : lWord (off0 + 28) = w7
  hrvc7 : isRVC (lHalf (off0 + 28)) = false
  hdec7 : ∀ m (_b : ScalarBoard m), (ext_decode w7).run m = .ok (iLdSrc16 srcReg) m
  hlw8 : lWord (off0 + 32) = w8
  hrvc8 : isRVC (lHalf (off0 + 32)) = false
  hdec8 : ∀ m (_b : ScalarBoard m), (ext_decode w8).run m = .ok (iLdSrc24 srcReg) m
  hlw9 : lWord (off0 + 36) = w9
  hrvc9 : isRVC (lHalf (off0 + 36)) = false
  hdec9 : ∀ m (_b : ScalarBoard m), (ext_decode w9).run m = .ok iSd16 m
  hlw10 : lWord (off0 + 40) = w10
  hrvc10 : isRVC (lHalf (off0 + 40)) = false
  hdec10 : ∀ m (_b : ScalarBoard m), (ext_decode w10).run m = .ok iSd24 m
  hlw11 : lWord (off0 + 44) = w11
  hrvc11 : isRVC (lHalf (off0 + 44)) = false
  hdec11 : ∀ m (_b : ScalarBoard m), (ext_decode w11).run m = .ok (iLdSrc32 srcReg) m
  hlw12 : lWord (off0 + 48) = w12
  hrvc12 : isRVC (lHalf (off0 + 48)) = false
  hdec12 : ∀ m (_b : ScalarBoard m), (ext_decode w12).run m = .ok iSd32 m

private theorem raise_exec {canRead : Addr → Nat → Bool}
    (e : Env) (m0 : SailMachine) (s : CPU)
    (off0 : Nat) (srcReg : Reg) (srcAddr dstAddr : Nat) (mInit : Lantern.Reference.Memory)
    (rc : RaiseCode off0 srcReg)
    (hb0 : ScalarBoard m0) (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hag0 : StateAgrees canRead m0 s)
    (hpl0 : CodePlaced e.base s.mem)
    (him : ∀ q, Within e.base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = e.base + BitVec.ofNat 64 off0)
    (ha13 : s.reg 13#5 = addr dstAddr)
    (hsrc : s.reg srcReg = addr srcAddr)
    (hSrcNe : srcReg ≠ 0#5 ∧ srcReg ≠ 13#5 ∧ srcReg ≠ 16#5 ∧ srcReg ≠ 17#5)
    (hSrcFit : Fits srcAddr 40) (hDstFit : Fits dstAddr 40)
    (hSrcAl : srcAddr % 8 = 0) (hDstAl : dstAddr % 8 = 0)
    (hApart : Apart dstAddr 40 srcAddr 40)
    (hMemSrc : ∀ i < 40, s.mem (addr (srcAddr + i)) = mInit (addr (srcAddr + i)))
    (hMemDst : ∀ i < 8, s.mem (addr (dstAddr + i)) = mInit (addr (dstAddr + i)))
    (hCanReadSrc : ∀ p, Within srcAddr 40 p → canRead p 1 = true)
    (hCanReadDst : ∀ p, Within dstAddr 40 p → canRead p 1 = true)
    (hNoImgDst : ∀ i < bytes0.size, ¬Within dstAddr 40 (e.base + BitVec.ofNat 64 i)) :
    ∃ mEnd sEnd evs,
      SailSeg canRead m0 s mEnd sEnd evs ∧
      evs.length = (if u64At mInit dstAddr < u64At mInit srcAddr then 13 else 3) ∧
      ScalarBoard mEnd ∧ StateAgrees canRead mEnd sEnd ∧
      CodePlaced e.base sEnd.mem ∧
      sEnd.pc = e.base + BitVec.ofNat 64 (off0 + 52) ∧
      (∀ k : Reg, k ≠ 16#5 → k ≠ 17#5 → sEnd.reg k = s.reg k) ∧
      (∀ p, ¬Within dstAddr 40 p → sEnd.mem p = s.mem p) ∧
      (if u64At mInit dstAddr < u64At mInit srcAddr then
         HoldsCheckpoint sEnd.mem dstAddr (checkpointAt mInit srcAddr)
       else sEnd.mem = s.mem) ∧
      dataBytes e false evs =
        (raiseReads srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) ∧
      dataBytes e true evs =
        (raiseWrites dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = s.reg 2#5) := by
  have hb_sz := bytes0_size
  have hrc_hoff := rc.hoff
  have hSrcF8 : Fits srcAddr 8 := by unfold Fits at hSrcFit ⊢; omega
  have hDstF8 : Fits dstAddr 8 := by unfold Fits at hDstFit ⊢; omega
  have hSF8 : Fits (srcAddr + 8) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSF16 : Fits (srcAddr + 16) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSF24 : Fits (srcAddr + 24) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSF32 : Fits (srcAddr + 32) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hDF8 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDF16 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDF24 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDF32 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega

  have hSrcChunk : ∀ off, off + 8 ≤ 40 → off % 8 = 0 → Fits (srcAddr + off) 8 →
      RAMWindow (addr (srcAddr + off)) 8 ∧
      (addr (srcAddr + off)).toNat % 8 = 0 ∧
      canReadSpan canRead (addr (srcAddr + off)) 8 = true := by
    intro off hoff hoff8 hfit
    have hall : ∀ j < 8, canRead (addr (srcAddr + off) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
      rw [addr_add_nat (srcAddr + off) j (by unfold Fits at hfit; omega),
          show srcAddr + off + j = srcAddr + (off + j) by omega]
      have hsub := addr_within_sub hSrcFit (off := off) (by omega) hj
      rw [addr_add_nat (srcAddr + off) j (by unfold Fits at hfit; omega), show srcAddr + off + j = srcAddr + (off + j) by omega] at hsub
      exact hCanReadSrc _ hsub
    have hwin := ramWindow_8_of_pointwise hram (srcAddr + off) hfit hall
    have hal : (addr (srcAddr + off)).toNat % 8 = 0 := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : srcAddr + off < 2 ^ 64)]
      omega
    exact ⟨hwin, hal, canReadSpan_of_all _ 8 hall⟩

  have hDstChunk : ∀ off, off + 8 ≤ 40 → off % 8 = 0 → Fits (dstAddr + off) 8 →
      RAMWindow (addr (dstAddr + off)) 8 ∧
      (addr (dstAddr + off)).toNat % 8 = 0 ∧
      canReadSpan canRead (addr (dstAddr + off)) 8 = true := by
    intro off hoff hoff8 hfit
    have hall : ∀ j < 8, canRead (addr (dstAddr + off) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
      rw [addr_add_nat (dstAddr + off) j (by unfold Fits at hfit; omega),
          show dstAddr + off + j = dstAddr + (off + j) by omega]
      have hsub := addr_within_sub hDstFit (off := off) (by omega) hj
      rw [addr_add_nat (dstAddr + off) j (by unfold Fits at hfit; omega), show dstAddr + off + j = dstAddr + (off + j) by omega] at hsub
      exact hCanReadDst _ hsub
    have hwin := ramWindow_8_of_pointwise hram (dstAddr + off) hfit hall
    have hal : (addr (dstAddr + off)).toNat % 8 = 0 := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : dstAddr + off < 2 ^ 64)]
      omega
    exact ⟨hwin, hal, canReadSpan_of_all _ 8 hall⟩

  have hSrcC0 := hSrcChunk 0 (by omega) (by omega) hSrcF8
  have hSrcC8 := hSrcChunk 8 (by omega) (by omega) hSF8
  have hSrcC16 := hSrcChunk 16 (by omega) (by omega) hSF16
  have hSrcC24 := hSrcChunk 24 (by omega) (by omega) hSF24
  have hSrcC32 := hSrcChunk 32 (by omega) (by omega) hSF32
  have hDstC0 := hDstChunk 0 (by omega) (by omega) hDstF8
  have hDstC8 := hDstChunk 8 (by omega) (by omega) hDF8
  have hDstC16 := hDstChunk 16 (by omega) (by omega) hDF16
  have hDstC24 := hDstChunk 24 (by omega) (by omega) hDF24
  have hDstC32 := hDstChunk 32 (by omega) (by omega) hDF32

  have h0_sext : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have h8_sext : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  have h16_sext : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have h24_sext : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  have h32_sext : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl

  have hAddSrc8 : addr srcAddr + 8#64 = addr (srcAddr + 8) :=
    addr_add_nat srcAddr 8 (by unfold Fits at hSrcFit; omega)
  have hAddSrc16 : addr srcAddr + 16#64 = addr (srcAddr + 16) :=
    addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
  have hAddSrc24 : addr srcAddr + 24#64 = addr (srcAddr + 24) :=
    addr_add_nat srcAddr 24 (by unfold Fits at hSrcFit; omega)
  have hAddSrc32 : addr srcAddr + 32#64 = addr (srcAddr + 32) :=
    addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
  have hAddDst8 : addr dstAddr + 8#64 = addr (dstAddr + 8) :=
    addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
  have hAddDst16 : addr dstAddr + 16#64 = addr (dstAddr + 16) :=
    addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
  have hAddDst24 : addr dstAddr + 24#64 = addr (dstAddr + 24) :=
    addr_add_nat dstAddr 24 (by unfold Fits at hDstFit; omega)
  have hAddDst32 : addr dstAddr + 32#64 = addr (dstAddr + 32) :=
    addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)

  -- Step 0: ld a6, 0(srcReg)
  have hsrc0_eq : s.reg srcReg + (0#12 : BitVec 12).signExtend 64 = addr srcAddr := by
    rw [hsrc, h0_sext, BitVec.add_zero]
  obtain ⟨m1, hst0, hb1, hag1⟩ := step_load8 m0 s e.base hb0 hag0 hpl0 him
    (off0 + 0) (by omega) rc.heven (by simpa using hpc) 0#12 srcReg 16#5 rc.w0
    rc.hlw0 rc.hrvc0 rc.hdec0 (hsrc0_eq ▸ hSrcC0.1) (hsrc0_eq ▸ hSrcC0.2.1) (hsrc0_eq ▸ hSrcC0.2.2)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s (iLdSrc0 srcReg) := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (off0 + 4) := by
    rw [hs1_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show off0 + 4 = off0 + 4 by rfl]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def, cpuStep_load8]; rfl
  have hs1_a16 : s1.reg 16#5 = read64Mem s.mem (addr srcAddr) := by
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsrc0_eq]
  have hs1_a13 : s1.reg 13#5 = addr dstAddr := by
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha13]
  have hs1_src : s1.reg srcReg = addr srcAddr := by
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.1, cpuAdvance_reg, hsrc]
  have hs1_sp : s1.reg 2#5 = s.reg 2#5 := by
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_reg : ∀ k : Reg, k ≠ 16#5 → s1.reg k = s.reg k := by
    intro k hk
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret])
    by_cases hk0 : k = 0#5
    · subst hk0; simp [CPU.reg]
    · rw [cpuPut_reg_ne _ hk0 hk, cpuAdvance_reg]

  -- Step 1: ld a7, 0(a3)
  have hdst0_eq : s1.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr dstAddr := by
    rw [hs1_a13, h0_sext, BitVec.add_zero]
  obtain ⟨m2, hst1, hb2, hag2⟩ := step_load8 m1 s1 e.base hb1 (hs1_def ▸ hag1) (hs1_mem ▸ hpl0) him
    (off0 + 4) (by omega) (by have := rc.heven; omega) hs1_pc 0#12 13#5 17#5 rc.w1
    rc.hlw1 rc.hrvc1 rc.hdec1 (hdst0_eq ▸ hDstC0.1) (hdst0_eq ▸ hDstC0.2.1) (hdst0_eq ▸ hDstC0.2.2)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iLdDst0 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (off0 + 8) := by
    rw [hs2_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show off0 + 4 + 4 = off0 + 8 by omega]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def, cpuStep_load8]; exact hs1_mem
  have hs2_a16 : s2.reg 16#5 = read64Mem s.mem (addr srcAddr) := by
    rw [hs2_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_a16]
  have hs2_a17 : s2.reg 17#5 = read64Mem s.mem (addr dstAddr) := by
    rw [hs2_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hdst0_eq, hs1_mem]
  have hs2_a13 : s2.reg 13#5 = addr dstAddr := by
    rw [hs2_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_a13]
  have hs2_src : s2.reg srcReg = addr srcAddr := by
    rw [hs2_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.2, cpuAdvance_reg, hs1_src]
  have hs2_sp : s2.reg 2#5 = s.reg 2#5 := by
    rw [hs2_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_reg : ∀ k : Reg, k ≠ 16#5 → k ≠ 17#5 → s2.reg k = s.reg k := by
    intro k hk16 hk17
    rw [hs2_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret])
    by_cases hk0 : k = 0#5
    · subst hk0; simp [CPU.reg]
    · rw [cpuPut_reg_ne _ hk0 hk17, cpuAdvance_reg, hs1_reg k hk16]

  -- Epoch comparison equality
  have h16_nat : (s2.reg 16#5).toNat = u64At mInit srcAddr := by
    rw [hs2_a16, read64Mem_eq_u64At s.mem srcAddr hSrcF8]
    exact u64At_eq_of_mem_eq (fun j hj => hMemSrc j (by omega))
  have h17_nat : (s2.reg 17#5).toNat = u64At mInit dstAddr := by
    rw [hs2_a17, read64Mem_eq_u64At s.mem dstAddr hDstF8]
    exact u64At_eq_of_mem_eq (fun j hj => hMemDst j hj)

  -- Step 2: bgeu a7, a6, +44
  obtain ⟨m3, hst2, hb3, hag3⟩ := step_bgeu44 m2 s2 e.base hb2 (hs2_def ▸ hag2) (hs2_mem ▸ hpl0) him
    (off0 + 8) (by omega) (by have := rc.heven; omega) hs2_pc rc.hlw2 rc.hrvc2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iBgeu := ⟨_, rfl⟩
  have hs3_mem : s3.mem = s.mem := by rw [hs3_def, cpuStep_bgeu]; exact hs2_mem
  have hs3_a13 : s3.reg 13#5 = addr dstAddr := by rw [hs3_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); exact hs2_a13
  have hs3_src : s3.reg srcReg = addr srcAddr := by rw [hs3_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); exact hs2_src
  have hs3_sp : s3.reg 2#5 = s.reg 2#5 := by rw [hs3_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); exact hs2_sp
  have hs3_reg : ∀ k : Reg, k ≠ 16#5 → k ≠ 17#5 → s3.reg k = s.reg k := by
    intro k hk16 hk17; rw [hs3_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); exact hs2_reg k hk16 hk17

  -- Events 0, 1, 2
  let ev0 : Event := ⟨s.pc, s.reg 2#5, dataAccessesAt s (iLdSrc0 srcReg), none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdDst0, none⟩
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBgeu, none⟩
  have hDB0_r : dataBytes e false [ev0] =
      ((List.range 8).map (fun j => addr (srcAddr + j))).filter (pubFilter e) :=
    dataBytes_single e ev0 false srcAddr 8 hSrcF8 (by simp [ev0, dataAccessesAt, hsrc])
  have hDB0_w : dataBytes e true [ev0] = [] := by simp [ev0, dataBytes, dataAccessesAt]
  have hDB1_r : dataBytes e false [ev1] =
      ((List.range 8).map (fun j => addr (dstAddr + j))).filter (pubFilter e) :=
    dataBytes_single e ev1 false dstAddr 8 hDstF8 (by simp [ev1, dataAccessesAt, hs1_a13])
  have hDB1_w : dataBytes e true [ev1] = [] := by simp [ev1, dataBytes, dataAccessesAt]
  have hDB2_r : dataBytes e false [ev2] = [] := by simp [ev2, dataBytes, dataAccessesAt]
  have hDB2_w : dataBytes e true [ev2] = [] := by simp [ev2, dataBytes, dataAccessesAt]

  by_cases hlt : u64At mInit dstAddr < u64At mInit srcAddr
  · -- Branch NOT taken: copy 40 bytes in 10 instructions (steps 3..12)
    have hnotle : ¬((s2.reg 16#5).toNat ≤ (s2.reg 17#5).toNat) := by rw [h16_nat, h17_nat]; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (off0 + 12) := by
      rw [hs3_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret])
      rw [ite_eq_right hnotle, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add,
          show off0 + 8 + 4 = off0 + 12 by omega]

    -- Step 3: ld a6, 0(srcReg)
    have hsrc3_0 : s3.reg srcReg + (0#12 : BitVec 12).signExtend 64 = addr srcAddr := by
      rw [hs3_src, h0_sext, BitVec.add_zero]
    obtain ⟨m4, hst3, hb4, hag4⟩ := step_load8 m3 s3 e.base hb3 (hs3_def ▸ hag3) (hs3_mem ▸ hpl0) him
      (off0 + 12) (by omega) (by have := rc.heven; omega) hs3_pc 0#12 srcReg 16#5 rc.w3
      rc.hlw3 rc.hrvc3 rc.hdec3 (hsrc3_0 ▸ hSrcC0.1) (hsrc3_0 ▸ hSrcC0.2.1) (hsrc3_0 ▸ hSrcC0.2.2)
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iLdSrc0 srcReg) := ⟨_, rfl⟩
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (off0 + 16) := by
      rw [hs4_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 12 + 4 = off0 + 16 by omega]
    have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; rw [cpuStep_load8]; exact hs3_mem
    have hs4_a16 : s4.reg 16#5 = read64Mem s.mem (addr srcAddr) := by
      rw [hs4_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsrc3_0, hs3_mem]
    have hs4_a13 : s4.reg 13#5 = addr dstAddr := by
      rw [hs4_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_a13]
    have hs4_src : s4.reg srcReg = addr srcAddr := by
      rw [hs4_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.1, cpuAdvance_reg, hs3_src]
    have hs4_sp : s4.reg 2#5 = s.reg 2#5 := by
      rw [hs4_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_sp]

    -- Step 4: ld a7, 8(srcReg)
    have hsrc4_8 : s4.reg srcReg + (8#12 : BitVec 12).signExtend 64 = addr (srcAddr + 8) := by
      rw [hs4_src, h8_sext, hAddSrc8]
    obtain ⟨m5, hst4, hb5, hag5⟩ := step_load8 m4 s4 e.base hb4 (hs4_def ▸ hag4) (hs4_mem ▸ hpl0) him
      (off0 + 16) (by omega) (by have := rc.heven; omega) hs4_pc 8#12 srcReg 17#5 rc.w4
      rc.hlw4 rc.hrvc4 rc.hdec4 (hsrc4_8 ▸ hSrcC8.1) (hsrc4_8 ▸ hSrcC8.2.1) (hsrc4_8 ▸ hSrcC8.2.2)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 (iLdSrc8 srcReg) := ⟨_, rfl⟩
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (off0 + 20) := by
      rw [hs5_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 16 + 4 = off0 + 20 by omega]
    have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; rw [cpuStep_load8]; exact hs4_mem
    have hs5_a16 : s5.reg 16#5 = read64Mem s.mem (addr srcAddr) := by
      rw [hs5_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_a16]
    have hs5_a17 : s5.reg 17#5 = read64Mem s.mem (addr (srcAddr + 8)) := by
      rw [hs5_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsrc4_8, hs4_mem]
    have hs5_a13 : s5.reg 13#5 = addr dstAddr := by
      rw [hs5_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_a13]
    have hs5_src : s5.reg srcReg = addr srcAddr := by
      rw [hs5_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.2, cpuAdvance_reg, hs4_src]
    have hs5_sp : s5.reg 2#5 = s.reg 2#5 := by
      rw [hs5_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]

    -- Step 5: sd a6, 0(a3)
    have hdst5_0 : s5.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr dstAddr := by
      rw [hs5_a13, h0_sext, BitVec.add_zero]
    obtain ⟨m6, hst5, hb6, hag6⟩ := step_store8 m5 s5 e.base hb5 (hs5_def ▸ hag5) (hs5_mem ▸ hpl0) him
      (off0 + 20) (by omega) (by have := rc.heven; omega) hs5_pc 0#12 16#5 13#5 rc.w5
      rc.hlw5 rc.hrvc5 rc.hdec5 (hdst5_0 ▸ hDstC0.1) (hdst5_0 ▸ hDstC0.2.1)
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iSd0 := ⟨_, rfl⟩
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (off0 + 24) := by
      rw [hs6_def, cpuStep_store8, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 20 + 4 = off0 + 24 by omega]
    let mem1 := store64Mem s.mem (addr dstAddr) (read64Mem s.mem (addr srcAddr))
    have hs6_mem : s6.mem = mem1 := by
      rw [hs6_def]; rw [cpuStep_store8]; dsimp only [mem1]; rw [hs5_mem, hdst5_0, hs5_a16]
    have hs6_a17 : s6.reg 17#5 = read64Mem s.mem (addr (srcAddr + 8)) := by rw [hs6_def]; rw [cpuStep_store8]; change (cpuAdvance s5 4).reg 17#5 = _; rw [cpuAdvance_reg]; exact hs5_a17
    have hs6_a13 : s6.reg 13#5 = addr dstAddr := by rw [hs6_def]; rw [cpuStep_store8]; change (cpuAdvance s5 4).reg 13#5 = _; rw [cpuAdvance_reg]; exact hs5_a13
    have hs6_src : s6.reg srcReg = addr srcAddr := by rw [hs6_def]; rw [cpuStep_store8]; change (cpuAdvance s5 4).reg srcReg = _; rw [cpuAdvance_reg]; exact hs5_src
    have hs6_sp : s6.reg 2#5 = s.reg 2#5 := by rw [hs6_def]; rw [cpuStep_store8]; change (cpuAdvance s5 4).reg 2#5 = _; rw [cpuAdvance_reg]; exact hs5_sp
    have hpl6 : CodePlaced e.base mem1 :=
      codePlaced_store64Mem hpl0 dstAddr hDstF8 _ (fun i hi hw =>
        hNoImgDst i hi (by unfold Within at hw ⊢; omega))

    -- Step 6: sd a7, 8(a3)
    have hdst6_8 : s6.reg 13#5 + (8#12 : BitVec 12).signExtend 64 = addr (dstAddr + 8) := by
      rw [hs6_a13, h8_sext, hAddDst8]
    obtain ⟨m7, hst6, hb7, hag7⟩ := step_store8 m6 s6 e.base hb6 (hs6_def ▸ hag6) (hs6_mem ▸ hpl6) him
      (off0 + 24) (by omega) (by have := rc.heven; omega) hs6_pc 8#12 17#5 13#5 rc.w6
      rc.hlw6 rc.hrvc6 rc.hdec6 (hdst6_8 ▸ hDstC8.1) (hdst6_8 ▸ hDstC8.2.1)
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 iSd8 := ⟨_, rfl⟩
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (off0 + 28) := by
      rw [hs7_def, cpuStep_store8, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 24 + 4 = off0 + 28 by omega]
    let mem2 := store64Mem mem1 (addr (dstAddr + 8)) (read64Mem s.mem (addr (srcAddr + 8)))
    have hs7_mem : s7.mem = mem2 := by
      rw [hs7_def]; rw [cpuStep_store8]; dsimp only [mem2]; rw [hs6_mem, hdst6_8, hs6_a17]
    have hs7_a13 : s7.reg 13#5 = addr dstAddr := by rw [hs7_def]; rw [cpuStep_store8]; change (cpuAdvance s6 4).reg 13#5 = _; rw [cpuAdvance_reg]; exact hs6_a13
    have hs7_src : s7.reg srcReg = addr srcAddr := by rw [hs7_def]; rw [cpuStep_store8]; change (cpuAdvance s6 4).reg srcReg = _; rw [cpuAdvance_reg]; exact hs6_src
    have hs7_sp : s7.reg 2#5 = s.reg 2#5 := by rw [hs7_def]; rw [cpuStep_store8]; change (cpuAdvance s6 4).reg 2#5 = _; rw [cpuAdvance_reg]; exact hs6_sp
    have hpl7 : CodePlaced e.base mem2 :=
      codePlaced_store64Mem hpl6 (dstAddr + 8) hDF8 _ (fun i hi hw =>
        hNoImgDst i hi (by unfold Within at hw ⊢; omega))

    have hmem2_src : ∀ k, srcAddr ≤ k → k < srcAddr + 40 → mem2 (addr k) = s.mem (addr k) := by
      intro k hk1 hk2
      have hnot8 : ¬Within (dstAddr + 8) 8 (addr k) := by
        unfold Within
        have hlt : k < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hApart with h | h <;> omega
      have hnot0 : ¬Within dstAddr 8 (addr k) := by
        unfold Within
        have hlt : k < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hApart with h | h <;> omega
      dsimp only [mem2, mem1]
      rw [store64Mem_outside _ (dstAddr + 8) _ hDF8 _ hnot8, store64Mem_outside _ dstAddr _ hDstF8 _ hnot0]
    have hread_mem2 : ∀ off, off + 8 ≤ 40 → Fits (srcAddr + off) 8 →
        read64Mem mem2 (addr (srcAddr + off)) = read64Mem s.mem (addr (srcAddr + off)) := by
      intro off hoff hfit
      have ha : ∀ k < 8, addr (srcAddr + off) + BitVec.ofNat 64 k = addr (srcAddr + (off + k)) := fun k _ => by
        rw [addr_add_nat (srcAddr + off) k (by unfold Fits at hfit; omega),
            show srcAddr + off + k = srcAddr + (off + k) by omega]
      have hb : ∀ k < 8, mem2 (addr (srcAddr + (off + k))) = s.mem (addr (srcAddr + (off + k))) := fun k hk =>
        hmem2_src _ (by omega) (by omega)
      simp only [read64Mem]
      have h0 : mem2 (addr (srcAddr + off)) = s.mem (addr (srcAddr + off)) := hmem2_src _ (by omega) (by omega)
      rw [h0, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega), ha 4 (by omega),
          ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
          hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
          hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

    -- Step 7: ld a6, 16(srcReg)
    have hsrc7_16 : s7.reg srcReg + (16#12 : BitVec 12).signExtend 64 = addr (srcAddr + 16) := by
      rw [hs7_src, h16_sext, hAddSrc16]
    obtain ⟨m8, hst7, hb8, hag8⟩ := step_load8 m7 s7 e.base hb7 (hs7_def ▸ hag7) (hs7_mem ▸ hpl7) him
      (off0 + 28) (by omega) (by have := rc.heven; omega) hs7_pc 16#12 srcReg 16#5 rc.w7
      rc.hlw7 rc.hrvc7 rc.hdec7 (hsrc7_16 ▸ hSrcC16.1) (hsrc7_16 ▸ hSrcC16.2.1) (hsrc7_16 ▸ hSrcC16.2.2)
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 (iLdSrc16 srcReg) := ⟨_, rfl⟩
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (off0 + 32) := by
      rw [hs8_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 28 + 4 = off0 + 32 by omega]
    have hs8_mem : s8.mem = mem2 := by rw [hs8_def]; rw [cpuStep_load8]; exact hs7_mem
    have hs8_a16 : s8.reg 16#5 = read64Mem s.mem (addr (srcAddr + 16)) := by
      rw [hs8_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsrc7_16, hs7_mem]
      exact hread_mem2 16 (by omega) hSF16
    have hs8_a13 : s8.reg 13#5 = addr dstAddr := by
      rw [hs8_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_a13]
    have hs8_src : s8.reg srcReg = addr srcAddr := by
      rw [hs8_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.1, cpuAdvance_reg, hs7_src]
    have hs8_sp : s8.reg 2#5 = s.reg 2#5 := by
      rw [hs8_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]

    -- Step 8: ld a7, 24(srcReg)
    have hsrc8_24 : s8.reg srcReg + (24#12 : BitVec 12).signExtend 64 = addr (srcAddr + 24) := by
      rw [hs8_src, h24_sext, hAddSrc24]
    obtain ⟨m9, hst8, hb9, hag9⟩ := step_load8 m8 s8 e.base hb8 (hs8_def ▸ hag8) (hs8_mem ▸ hpl7) him
      (off0 + 32) (by omega) (by have := rc.heven; omega) hs8_pc 24#12 srcReg 17#5 rc.w8
      rc.hlw8 rc.hrvc8 rc.hdec8 (hsrc8_24 ▸ hSrcC24.1) (hsrc8_24 ▸ hSrcC24.2.1) (hsrc8_24 ▸ hSrcC24.2.2)
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 (iLdSrc24 srcReg) := ⟨_, rfl⟩
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (off0 + 36) := by
      rw [hs9_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 32 + 4 = off0 + 36 by omega]
    have hs9_mem : s9.mem = mem2 := by rw [hs9_def]; rw [cpuStep_load8]; exact hs8_mem
    have hs9_a16 : s9.reg 16#5 = read64Mem s.mem (addr (srcAddr + 16)) := by
      rw [hs9_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_a16]
    have hs9_a17 : s9.reg 17#5 = read64Mem s.mem (addr (srcAddr + 24)) := by
      rw [hs9_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsrc8_24, hs8_mem]
      exact hread_mem2 24 (by omega) hSF24
    have hs9_a13 : s9.reg 13#5 = addr dstAddr := by
      rw [hs9_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_a13]
    have hs9_src : s9.reg srcReg = addr srcAddr := by
      rw [hs9_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ hSrcNe.1 hSrcNe.2.2.2, cpuAdvance_reg, hs8_src]
    have hs9_sp : s9.reg 2#5 = s.reg 2#5 := by
      rw [hs9_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_sp]

    -- Step 9: sd a6, 16(a3)
    have hdst9_16 : s9.reg 13#5 + (16#12 : BitVec 12).signExtend 64 = addr (dstAddr + 16) := by
      rw [hs9_a13, h16_sext, hAddDst16]
    obtain ⟨m10, hst9, hb10, hag10⟩ := step_store8 m9 s9 e.base hb9 (hs9_def ▸ hag9) (hs9_mem ▸ hpl7) him
      (off0 + 36) (by omega) (by have := rc.heven; omega) hs9_pc 16#12 16#5 13#5 rc.w9
      rc.hlw9 rc.hrvc9 rc.hdec9 (hdst9_16 ▸ hDstC16.1) (hdst9_16 ▸ hDstC16.2.1)
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 iSd16 := ⟨_, rfl⟩
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (off0 + 40) := by
      rw [hs10_def, cpuStep_store8, cpuAdvance_pc, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 36 + 4 = off0 + 40 by omega]
    let mem3 := store64Mem mem2 (addr (dstAddr + 16)) (read64Mem s.mem (addr (srcAddr + 16)))
    have hs10_mem : s10.mem = mem3 := by
      rw [hs10_def]; rw [cpuStep_store8]; dsimp only [mem3]; rw [hs9_mem, hdst9_16, hs9_a16]
    have hs10_a17 : s10.reg 17#5 = read64Mem s.mem (addr (srcAddr + 24)) := by rw [hs10_def]; rw [cpuStep_store8]; change (cpuAdvance s9 4).reg 17#5 = _; rw [cpuAdvance_reg]; exact hs9_a17
    have hs10_a13 : s10.reg 13#5 = addr dstAddr := by rw [hs10_def]; rw [cpuStep_store8]; change (cpuAdvance s9 4).reg 13#5 = _; rw [cpuAdvance_reg]; exact hs9_a13
    have hs10_src : s10.reg srcReg = addr srcAddr := by rw [hs10_def]; rw [cpuStep_store8]; change (cpuAdvance s9 4).reg srcReg = _; rw [cpuAdvance_reg]; exact hs9_src
    have hs10_sp : s10.reg 2#5 = s.reg 2#5 := by rw [hs10_def]; rw [cpuStep_store8]; change (cpuAdvance s9 4).reg 2#5 = _; rw [cpuAdvance_reg]; exact hs9_sp
    have hpl10 : CodePlaced e.base mem3 :=
      codePlaced_store64Mem hpl7 (dstAddr + 16) hDF16 _ (fun i hi hw =>
        hNoImgDst i hi (by unfold Within at hw ⊢; omega))

    -- Step 10: sd a7, 24(a3)
    have hdst10_24 : s10.reg 13#5 + (24#12 : BitVec 12).signExtend 64 = addr (dstAddr + 24) := by
      rw [hs10_a13, h24_sext, hAddDst24]
    obtain ⟨m11, hst10, hb11, hag11⟩ := step_store8 m10 s10 e.base hb10 (hs10_def ▸ hag10) (hs10_mem ▸ hpl10) him
      (off0 + 40) (by omega) (by have := rc.heven; omega) hs10_pc 24#12 17#5 13#5 rc.w10
      rc.hlw10 rc.hrvc10 rc.hdec10 (hdst10_24 ▸ hDstC24.1) (hdst10_24 ▸ hDstC24.2.1)
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 iSd24 := ⟨_, rfl⟩
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (off0 + 44) := by
      rw [hs11_def, cpuStep_store8, cpuAdvance_pc, hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 40 + 4 = off0 + 44 by omega]
    let mem4 := store64Mem mem3 (addr (dstAddr + 24)) (read64Mem s.mem (addr (srcAddr + 24)))
    have hs11_mem : s11.mem = mem4 := by
      rw [hs11_def]; rw [cpuStep_store8]; dsimp only [mem4]; rw [hs10_mem, hdst10_24, hs10_a17]
    have hs11_a13 : s11.reg 13#5 = addr dstAddr := by rw [hs11_def]; rw [cpuStep_store8]; change (cpuAdvance s10 4).reg 13#5 = _; rw [cpuAdvance_reg]; exact hs10_a13
    have hs11_src : s11.reg srcReg = addr srcAddr := by rw [hs11_def]; rw [cpuStep_store8]; change (cpuAdvance s10 4).reg srcReg = _; rw [cpuAdvance_reg]; exact hs10_src
    have hs11_sp : s11.reg 2#5 = s.reg 2#5 := by rw [hs11_def]; rw [cpuStep_store8]; change (cpuAdvance s10 4).reg 2#5 = _; rw [cpuAdvance_reg]; exact hs10_sp
    have hpl11 : CodePlaced e.base mem4 :=
      codePlaced_store64Mem hpl10 (dstAddr + 24) hDF24 _ (fun i hi hw =>
        hNoImgDst i hi (by unfold Within at hw ⊢; omega))

    have hmem4_src : ∀ k, srcAddr ≤ k → k < srcAddr + 40 → mem4 (addr k) = s.mem (addr k) := by
      intro k hk1 hk2
      have hnot24 : ¬Within (dstAddr + 24) 8 (addr k) := by
        unfold Within
        have hlt : k < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hApart with h | h <;> omega
      have hnot16 : ¬Within (dstAddr + 16) 8 (addr k) := by
        unfold Within
        have hlt : k < 2 ^ 64 := by unfold Fits at hSrcFit; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hApart with h | h <;> omega
      dsimp only [mem4, mem3]
      rw [store64Mem_outside _ (dstAddr + 24) _ hDF24 _ hnot24,
          store64Mem_outside _ (dstAddr + 16) _ hDF16 _ hnot16,
          hmem2_src k hk1 hk2]
    have hread_mem4_32 : read64Mem mem4 (addr (srcAddr + 32)) = read64Mem s.mem (addr (srcAddr + 32)) := by
      have ha : ∀ k < 8, addr (srcAddr + 32) + BitVec.ofNat 64 k = addr (srcAddr + (32 + k)) := fun k _ => by
        rw [addr_add_nat (srcAddr + 32) k (by unfold Fits at hSF32; omega),
            show srcAddr + 32 + k = srcAddr + (32 + k) by omega]
      have hb : ∀ k < 8, mem4 (addr (srcAddr + (32 + k))) = s.mem (addr (srcAddr + (32 + k))) := fun k hk =>
        hmem4_src _ (by omega) (by omega)
      simp only [read64Mem]
      have h0 : mem4 (addr (srcAddr + 32)) = s.mem (addr (srcAddr + 32)) := hmem4_src _ (by omega) (by omega)
      rw [h0, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega), ha 4 (by omega),
          ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
          hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
          hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

    -- Step 11: ld a6, 32(srcReg)
    have hsrc11_32 : s11.reg srcReg + (32#12 : BitVec 12).signExtend 64 = addr (srcAddr + 32) := by
      rw [hs11_src, h32_sext, hAddSrc32]
    obtain ⟨m12, hst11, hb12, hag12⟩ := step_load8 m11 s11 e.base hb11 (hs11_def ▸ hag11) (hs11_mem ▸ hpl11) him
      (off0 + 44) (by omega) (by have := rc.heven; omega) hs11_pc 32#12 srcReg 16#5 rc.w11
      rc.hlw11 rc.hrvc11 rc.hdec11 (hsrc11_32 ▸ hSrcC32.1) (hsrc11_32 ▸ hSrcC32.2.1) (hsrc11_32 ▸ hSrcC32.2.2)
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 (iLdSrc32 srcReg) := ⟨_, rfl⟩
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (off0 + 48) := by
      rw [hs12_def, cpuStep_load8, cpuPut_pc, cpuAdvance_pc, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 44 + 4 = off0 + 48 by omega]
    have hs12_mem : s12.mem = mem4 := by rw [hs12_def]; rw [cpuStep_load8]; exact hs11_mem
    have hs12_a16 : s12.reg 16#5 = read64Mem s.mem (addr (srcAddr + 32)) := by
      rw [hs12_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsrc11_32, hs11_mem]
      exact hread_mem4_32
    have hs12_a13 : s12.reg 13#5 = addr dstAddr := by
      rw [hs12_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_a13]
    have hs12_sp : s12.reg 2#5 = s.reg 2#5 := by
      rw [hs12_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_sp]

    -- Step 12: sd a6, 32(a3)
    have hdst12_32 : s12.reg 13#5 + (32#12 : BitVec 12).signExtend 64 = addr (dstAddr + 32) := by
      rw [hs12_a13, h32_sext, hAddDst32]
    obtain ⟨m13, hst12, hb13, hag13⟩ := step_store8 m12 s12 e.base hb12 (hs12_def ▸ hag12) (hs12_mem ▸ hpl11) him
      (off0 + 48) (by omega) (by have := rc.heven; omega) hs12_pc 32#12 16#5 13#5 rc.w12
      rc.hlw12 rc.hrvc12 rc.hdec12 (hdst12_32 ▸ hDstC32.1) (hdst12_32 ▸ hDstC32.2.1)
    obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = cpuStep s12 iSd32 := ⟨_, rfl⟩
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (off0 + 52) := by
      rw [hs13_def, cpuStep_store8, cpuAdvance_pc, hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 48 + 4 = off0 + 52 by omega]
    let mem5 := store64Mem mem4 (addr (dstAddr + 32)) (read64Mem s.mem (addr (srcAddr + 32)))
    have hs13_mem : s13.mem = mem5 := by
      rw [hs13_def]; rw [cpuStep_store8]; dsimp only [mem5]; rw [hs12_mem, hdst12_32, hs12_a16]
    have hpl13 : CodePlaced e.base mem5 :=
      codePlaced_store64Mem hpl11 (dstAddr + 32) hDF32 _ (fun i hi hw =>
        hNoImgDst i hi (by unfold Within at hw ⊢; omega))

    have hregs13 : ∀ k : Reg, k ≠ 16#5 → k ≠ 17#5 → s13.reg k = s.reg k := by
      intro k hk16 hk17
      by_cases hk0 : k = 0#5
      · subst hk0; simp [CPU.reg]
      · rw [hs13_def]; rw [cpuStep_store8]; change (cpuAdvance s12 4).reg k = s.reg k; rw [cpuAdvance_reg]
        rw [hs12_def]; rw [cpuStep_load8, cpuPut_reg_ne _ hk0 hk16, cpuAdvance_reg]
        rw [hs11_def]; rw [cpuStep_store8]; change (cpuAdvance s10 4).reg k = s.reg k; rw [cpuAdvance_reg]
        rw [hs10_def]; rw [cpuStep_store8]; change (cpuAdvance s9 4).reg k = s.reg k; rw [cpuAdvance_reg]
        rw [hs9_def]; rw [cpuStep_load8, cpuPut_reg_ne _ hk0 hk17, cpuAdvance_reg]
        rw [hs8_def]; rw [cpuStep_load8, cpuPut_reg_ne _ hk0 hk16, cpuAdvance_reg]
        rw [hs7_def]; rw [cpuStep_store8]; change (cpuAdvance s6 4).reg k = s.reg k; rw [cpuAdvance_reg]
        rw [hs6_def]; rw [cpuStep_store8]; change (cpuAdvance s5 4).reg k = s.reg k; rw [cpuAdvance_reg]
        rw [hs5_def]; rw [cpuStep_load8, cpuPut_reg_ne _ hk0 hk17, cpuAdvance_reg]
        rw [hs4_def]; rw [cpuStep_load8, cpuPut_reg_ne _ hk0 hk16, cpuAdvance_reg]
        exact hs3_reg k hk16 hk17

    have hmem5_out : ∀ p, ¬Within dstAddr 40 p → mem5 p = s.mem p := by
      intro p hnp
      have hn32 : ¬Within (dstAddr + 32) 8 p := fun hw => hnp (by unfold Within at hw ⊢; omega)
      have hn24 : ¬Within (dstAddr + 24) 8 p := fun hw => hnp (by unfold Within at hw ⊢; omega)
      have hn16 : ¬Within (dstAddr + 16) 8 p := fun hw => hnp (by unfold Within at hw ⊢; omega)
      have hn8 : ¬Within (dstAddr + 8) 8 p := fun hw => hnp (by unfold Within at hw ⊢; omega)
      have hn0 : ¬Within dstAddr 8 p := fun hw => hnp (by unfold Within at hw ⊢; omega)
      dsimp only [mem5, mem4, mem3, mem2, mem1]
      rw [store64Mem_outside _ (dstAddr + 32) _ hDF32 _ hn32,
          store64Mem_outside _ (dstAddr + 24) _ hDF24 _ hn24,
          store64Mem_outside _ (dstAddr + 16) _ hDF16 _ hn16,
          store64Mem_outside _ (dstAddr + 8) _ hDF8 _ hn8,
          store64Mem_outside _ dstAddr _ hDstF8 _ hn0]

    have hchk13 : HoldsCheckpoint s13.mem dstAddr (checkpointAt mInit srcAddr) := by
      rw [hs13_mem]
      refine ⟨?_, fun i => ?_⟩
      · have heq0 : ∀ j < 8, mem5 (addr (dstAddr + j)) = mem1 (addr (dstAddr + j)) := fun j hj => by
          have hlt64 : dstAddr + j < 2 ^ 64 := by unfold Fits at hDstF8; omega
          have hw : ∀ off, 8 ≤ off → ¬Within (dstAddr + off) 8 (addr (dstAddr + j)) := fun off hoff hw => by
            unfold Within at hw
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
          dsimp only [mem5, mem4, mem3, mem2]
          rw [store64Mem_outside _ (dstAddr + 32) _ hDF32 _ (hw 32 (by omega)),
              store64Mem_outside _ (dstAddr + 24) _ hDF24 _ (hw 24 (by omega)),
              store64Mem_outside _ (dstAddr + 16) _ hDF16 _ (hw 16 (by omega)),
              store64Mem_outside _ (dstAddr + 8) _ hDF8 _ (hw 8 (by omega))]
        have hu := u64At_eq_of_mem_eq heq0
        simp only [CHECKPOINT_EPOCH, Nat.add_zero] at hu ⊢
        rw [hu]
        dsimp only [mem1]
        rw [u64At_store64Mem s.mem dstAddr _ hDstF8, read64Mem_eq_u64At s.mem srcAddr hSrcF8]
        have hm0 := u64At_eq_of_mem_eq (m₁ := s.mem) (m₂ := mInit) (a := srcAddr) (fun j hj => hMemSrc j (by omega))
        rw [hm0]
        simp [checkpointAt, CHECKPOINT_EPOCH, UInt64.toNat_ofNat_of_lt' (Mem.u64At_lt mInit srcAddr)]
      · rw [← (holdsCheckpoint_checkpointAt mInit srcAddr).2 i]
        simp only [CHECKPOINT_ROOT, byteAt]
        refine congrArg UInt8.ofBitVec ?_
        have hlt : dstAddr + 8 + i.val = dstAddr + (8 + i.val) := by omega
        rw [hlt]
        by_cases h1 : i.val < 8
        · have hnot : ∀ off, 16 ≤ off → ¬Within (dstAddr + off) 8 (addr (dstAddr + (8 + i.val))) := fun off hoff hw => by
            unfold Within at hw
            have hlt64 : dstAddr + (8 + i.val) < 2 ^ 64 := by unfold Fits at hDstFit; omega
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
          dsimp only [mem5, mem4, mem3, mem2]
          rw [store64Mem_outside _ (dstAddr + 32) _ hDF32 _ (hnot 32 (by omega)),
              store64Mem_outside _ (dstAddr + 24) _ hDF24 _ (hnot 24 (by omega)),
              store64Mem_outside _ (dstAddr + 16) _ hDF16 _ (hnot 16 (by omega)),
              show dstAddr + (8 + i.val) = (dstAddr + 8) + i.val by omega,
              store64Mem_byte _ (dstAddr + 8) _ hDF8 i.val h1,
              extractLsb'_read64Mem s.mem (srcAddr + 8) hSF8 i.val h1,
              show srcAddr + 8 + i.val = srcAddr + (8 + i.val) by omega,
              hMemSrc (8 + i.val) (by omega), show srcAddr + (8 + i.val) = srcAddr + 8 + i.val by omega]
        · by_cases h2 : i.val < 16
          · have hj : i.val - 8 < 8 := by omega
            have hnot : ∀ off, 24 ≤ off → ¬Within (dstAddr + off) 8 (addr (dstAddr + (8 + i.val))) := fun off hoff hw => by
              unfold Within at hw
              have hlt64 : dstAddr + (8 + i.val) < 2 ^ 64 := by unfold Fits at hDstFit; omega
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
            dsimp only [mem5, mem4, mem3]
            rw [store64Mem_outside _ (dstAddr + 32) _ hDF32 _ (hnot 32 (by omega)),
                store64Mem_outside _ (dstAddr + 24) _ hDF24 _ (hnot 24 (by omega)),
                show dstAddr + (8 + i.val) = (dstAddr + 16) + (i.val - 8) by omega,
                store64Mem_byte _ (dstAddr + 16) _ hDF16 (i.val - 8) hj,
                extractLsb'_read64Mem s.mem (srcAddr + 16) hSF16 (i.val - 8) hj,
                show srcAddr + 16 + (i.val - 8) = srcAddr + (8 + i.val) by omega,
                hMemSrc (8 + i.val) (by omega), show srcAddr + (8 + i.val) = srcAddr + 8 + i.val by omega]
          · by_cases h3 : i.val < 24
            · have hj : i.val - 16 < 8 := by omega
              have hnot : ¬Within (dstAddr + 32) 8 (addr (dstAddr + (8 + i.val))) := fun hw => by
                unfold Within at hw
                have hlt64 : dstAddr + (8 + i.val) < 2 ^ 64 := by unfold Fits at hDstFit; omega
                rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
              dsimp only [mem5, mem4]
              rw [store64Mem_outside _ (dstAddr + 32) _ hDF32 _ hnot,
                  show dstAddr + (8 + i.val) = (dstAddr + 24) + (i.val - 16) by omega,
                  store64Mem_byte _ (dstAddr + 24) _ hDF24 (i.val - 16) hj,
                  extractLsb'_read64Mem s.mem (srcAddr + 24) hSF24 (i.val - 16) hj,
                  show srcAddr + 24 + (i.val - 16) = srcAddr + (8 + i.val) by omega,
                  hMemSrc (8 + i.val) (by omega), show srcAddr + (8 + i.val) = srcAddr + 8 + i.val by omega]
            · have hj : i.val - 24 < 8 := by omega
              dsimp only [mem5]
              rw [show dstAddr + (8 + i.val) = (dstAddr + 32) + (i.val - 24) by omega,
                  store64Mem_byte _ (dstAddr + 32) _ hDF32 (i.val - 24) hj,
                  extractLsb'_read64Mem s.mem (srcAddr + 32) hSF32 (i.val - 24) hj,
                  show srcAddr + 32 + (i.val - 24) = srcAddr + (8 + i.val) by omega,
                  hMemSrc (8 + i.val) (by omega), show srcAddr + (8 + i.val) = srcAddr + 8 + i.val by omega]

    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iLdSrc0 srcReg), none⟩
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iLdSrc8 srcReg), none⟩
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iSd0, none⟩
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iSd8, none⟩
    let ev7 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iLdSrc16 srcReg), none⟩
    let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iLdSrc24 srcReg), none⟩
    let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iSd16, none⟩
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iSd24, none⟩
    let ev11 : Event := ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLdSrc32 srcReg), none⟩
    let ev12 : Event := ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 iSd32, none⟩
    let evs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12]
    have hseg : SailSeg canRead m0 s m13 s13 evs :=
      .step rfl hst0 hs1_def (hs1_def ▸ hag1)
      (.step rfl hst1 hs2_def (hs2_def ▸ hag2)
      (.step rfl hst2 hs3_def (hs3_def ▸ hag3)
      (.step rfl hst3 hs4_def (hs4_def ▸ hag4)
      (.step rfl hst4 hs5_def (hs5_def ▸ hag5)
      (.step rfl hst5 hs6_def (hs6_def ▸ hag6)
      (.step rfl hst6 hs7_def (hs7_def ▸ hag7)
      (.step rfl hst7 hs8_def (hs8_def ▸ hag8)
      (.step rfl hst8 hs9_def (hs9_def ▸ hag9)
      (.step rfl hst9 hs10_def (hs10_def ▸ hag10)
      (.step rfl hst10 hs11_def (hs11_def ▸ hag11)
      (.step rfl hst11 hs12_def (hs12_def ▸ hag12)
      (.step rfl hst12 hs13_def (hs13_def ▸ hag13)
      (.nil m13 s13)))))))))))))

    have hDB3_r := dataBytes_single e ev3 false srcAddr 8 hSrcF8 (by simp [ev3, dataAccessesAt, hs3_src])
    have hDB3_w : dataBytes e true [ev3] = [] := by simp [ev3, dataBytes, dataAccessesAt]
    have hDB4_r := dataBytes_single e ev4 false (srcAddr + 8) 8 hSF8 (by simp [ev4, dataAccessesAt, hs4_src, hAddSrc8])
    have hDB4_w : dataBytes e true [ev4] = [] := by simp [ev4, dataBytes, dataAccessesAt]
    have hDB5_r : dataBytes e false [ev5] = [] := by simp [ev5, dataBytes, dataAccessesAt]
    have hDB5_w := dataBytes_single e ev5 true dstAddr 8 hDstF8 (by simp [ev5, dataAccessesAt, hs5_a13])
    have hDB6_r : dataBytes e false [ev6] = [] := by simp [ev6, dataBytes, dataAccessesAt]
    have hDB6_w := dataBytes_single e ev6 true (dstAddr + 8) 8 hDF8 (by simp [ev6, dataAccessesAt, hs6_a13, hAddDst8])
    have hDB7_r := dataBytes_single e ev7 false (srcAddr + 16) 8 hSF16 (by simp [ev7, dataAccessesAt, hs7_src, hAddSrc16])
    have hDB7_w : dataBytes e true [ev7] = [] := by simp [ev7, dataBytes, dataAccessesAt]
    have hDB8_r := dataBytes_single e ev8 false (srcAddr + 24) 8 hSF24 (by simp [ev8, dataAccessesAt, hs8_src, hAddSrc24])
    have hDB8_w : dataBytes e true [ev8] = [] := by simp [ev8, dataBytes, dataAccessesAt]
    have hDB9_r : dataBytes e false [ev9] = [] := by simp [ev9, dataBytes, dataAccessesAt]
    have hDB9_w := dataBytes_single e ev9 true (dstAddr + 16) 8 hDF16 (by simp [ev9, dataAccessesAt, hs9_a13, hAddDst16])
    have hDB10_r : dataBytes e false [ev10] = [] := by simp [ev10, dataBytes, dataAccessesAt]
    have hDB10_w := dataBytes_single e ev10 true (dstAddr + 24) 8 hDF24 (by simp [ev10, dataAccessesAt, hs10_a13, hAddDst24])
    have hDB11_r := dataBytes_single e ev11 false (srcAddr + 32) 8 hSF32 (by simp [ev11, dataAccessesAt, hs11_src, hAddSrc32])
    have hDB11_w : dataBytes e true [ev11] = [] := by simp [ev11, dataBytes, dataAccessesAt]
    have hDB12_r : dataBytes e false [ev12] = [] := by simp [ev12, dataBytes, dataAccessesAt]
    have hDB12_w := dataBytes_single e ev12 true (dstAddr + 32) 8 hDF32 (by simp [ev12, dataAccessesAt, hs12_a13, hAddDst32])

    have hSplit13 : ∀ w (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 : Event),
        dataBytes e w [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] =
          dataBytes e w [e0] ++ dataBytes e w [e1] ++ dataBytes e w [e2] ++
          dataBytes e w [e3] ++ dataBytes e w [e4] ++ dataBytes e w [e5] ++
          dataBytes e w [e6] ++ dataBytes e w [e7] ++ dataBytes e w [e8] ++
          dataBytes e w [e9] ++ dataBytes e w [e10] ++ dataBytes e w [e11] ++
          dataBytes e w [e12] := by
      intro w e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
      simp only [dataBytes, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
        List.append_nil, List.filter_append, List.append_assoc]

    have hReads : dataBytes e false evs =
        (raiseReads srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit13, hDB0_r, hDB1_r, hDB2_r, hDB3_r, hDB4_r, hDB5_r, hDB6_r, hDB7_r,
          hDB8_r, hDB9_r, hDB10_r, hDB11_r, hDB12_r]
      simp only [hlt, decide_true, raiseReads, ite_true, List.append_nil,
        List.filter_append, List.append_assoc]
    have hWrites : dataBytes e true evs =
        (raiseWrites dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit13, hDB0_w, hDB1_w, hDB2_w, hDB3_w, hDB4_w, hDB5_w, hDB6_w, hDB7_w,
          hDB8_w, hDB9_w, hDB10_w, hDB11_w, hDB12_w]
      simp only [hlt, decide_true, raiseWrites, ite_true, List.nil_append, List.append_nil,
        List.filter_append, List.append_assoc]
    have hCalls : calls e evs = [] := by
      simp [evs, calls, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12]
    have hLow : ∀ ev ∈ evs, ev.sp = s.reg 2#5 := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hs5_sp
      · exact hs6_sp
      · exact hs7_sp
      · exact hs8_sp
      · exact hs9_sp
      · exact hs10_sp
      · exact hs11_sp
      · exact hs12_sp

    refine ⟨m13, s13, evs, hseg, by simp [evs, hlt], hb13, hs13_def ▸ hag13, hs13_mem ▸ hpl13, hs13_pc, hregs13,
      fun p hnp => by rw [hs13_mem]; exact hmem5_out p hnp,
      by simp only [hlt, ↓reduceIte]; exact hchk13, hReads, hWrites, hCalls, hLow⟩

  · -- Branch TAKEN: jump to off0 + 52 in 3 instructions
    have hle : (s2.reg 16#5).toNat ≤ (s2.reg 17#5).toNat := by rw [h16_nat, h17_nat]; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (off0 + 52) := by
      rw [hs3_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret])
      rw [ite_eq_left hle, hs2_pc, show (44#13 : BitVec 13).signExtend 64 = 44#64 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, show off0 + 8 + 44 = off0 + 52 by omega]
    let evs := [ev0, ev1, ev2]
    have hseg : SailSeg canRead m0 s m3 s3 evs :=
      .step rfl hst0 hs1_def (hs1_def ▸ hag1)
      (.step rfl hst1 hs2_def (hs2_def ▸ hag2)
      (.step rfl hst2 hs3_def (hs3_def ▸ hag3)
      (.nil m3 s3)))
    have hSplit3 : ∀ w (e0 e1 e2 : Event),
        dataBytes e w [e0, e1, e2] = dataBytes e w [e0] ++ dataBytes e w [e1] ++ dataBytes e w [e2] := by
      intro w e0 e1 e2
      simp only [dataBytes, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
        List.append_nil, List.filter_append, List.append_assoc]
    have hReads : dataBytes e false evs =
        (raiseReads srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit3, hDB0_r, hDB1_r, hDB2_r]
      simp only [hlt, decide_false, raiseReads, Bool.false_eq_true, ite_false,
        List.append_nil, List.filter_append, List.append_assoc]
    have hWrites : dataBytes e true evs =
        (raiseWrites dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr))).filter (pubFilter e) := by
      dsimp only [evs]
      rw [hSplit3, hDB0_w, hDB1_w, hDB2_w]
      simp [hlt, raiseWrites]
    have hCalls : calls e evs = [] := by simp [evs, calls, ev0, ev1, ev2]
    have hLow : ∀ ev ∈ evs, ev.sp = s.reg 2#5 := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · rfl
      · exact hs1_sp
      · exact hs2_sp
    refine ⟨m3, s3, evs, hseg, by simp [evs, hlt], hb3, hs3_def ▸ hag3, hs3_mem ▸ hpl0, hs3_pc, hs3_reg,
      fun p _ => congrFun hs3_mem p, by simp only [hlt, ↓reduceIte]; exact hs3_mem, hReads, hWrites, hCalls, hLow⟩

/-! ## Concrete Raise Code Blocks & Whole-Function Proof (`eval_fn`) -/

private def rc1 : RaiseCode 4 11#5 where
  w0 := 0x0005b803#32
  w1 := 0x0006b883#32
  w3 := 0x0005b803#32
  w4 := 0x0085b883#32
  w5 := 0x0106b023#32
  w6 := 0x0116b423#32
  w7 := 0x0105b803#32
  w8 := 0x0185b883#32
  w9 := 0x0106b823#32
  w10 := 0x0116bc23#32
  w11 := 0x0205b803#32
  w12 := 0x0306b023#32
  hoff := by decide
  heven := by decide
  hlw0 := lw_04
  hrvc0 := by decide
  hdec0 := dec_ld_a1_0
  hlw1 := lw_08
  hrvc1 := by decide
  hdec1 := dec_ld_dst0
  hlw2 := lw_0c
  hrvc2 := by decide
  hlw3 := lw_10
  hrvc3 := by decide
  hdec3 := dec_ld_a1_0
  hlw4 := lw_14
  hrvc4 := by decide
  hdec4 := dec_ld_a1_8
  hlw5 := lw_18
  hrvc5 := by decide
  hdec5 := dec_sd0
  hlw6 := lw_1c
  hrvc6 := by decide
  hdec6 := dec_sd8
  hlw7 := lw_20
  hrvc7 := by decide
  hdec7 := dec_ld_a1_16
  hlw8 := lw_24
  hrvc8 := by decide
  hdec8 := dec_ld_a1_24
  hlw9 := lw_28
  hrvc9 := by decide
  hdec9 := dec_sd16
  hlw10 := lw_2c
  hrvc10 := by decide
  hdec10 := dec_sd24
  hlw11 := lw_30
  hrvc11 := by decide
  hdec11 := dec_ld_a1_32
  hlw12 := lw_34
  hrvc12 := by decide
  hdec12 := dec_sd32

private def rc2 : RaiseCode 60 12#5 where
  w0 := 0x00063803#32
  w1 := 0x0006b883#32
  w3 := 0x00063803#32
  w4 := 0x00863883#32
  w5 := 0x0106b023#32
  w6 := 0x0116b423#32
  w7 := 0x01063803#32
  w8 := 0x01863883#32
  w9 := 0x0106b823#32
  w10 := 0x0116bc23#32
  w11 := 0x02063803#32
  w12 := 0x0306b023#32
  hoff := by decide
  heven := by decide
  hlw0 := lw_3c
  hrvc0 := by decide
  hdec0 := dec_ld_a2_0
  hlw1 := lw_40
  hrvc1 := by decide
  hdec1 := dec_ld_dst0
  hlw2 := lw_44
  hrvc2 := by decide
  hlw3 := lw_48
  hrvc3 := by decide
  hdec3 := dec_ld_a2_0
  hlw4 := lw_4c
  hrvc4 := by decide
  hdec4 := dec_ld_a2_8
  hlw5 := lw_50
  hrvc5 := by decide
  hdec5 := dec_sd0
  hlw6 := lw_54
  hrvc6 := by decide
  hdec6 := dec_sd8
  hlw7 := lw_58
  hrvc7 := by decide
  hdec7 := dec_ld_a2_16
  hlw8 := lw_5c
  hrvc8 := by decide
  hdec8 := dec_ld_a2_24
  hlw9 := lw_60
  hrvc9 := by decide
  hdec9 := dec_sd16
  hlw10 := lw_64
  hrvc10 := by decide
  hdec10 := dec_sd24
  hlw11 := lw_68
  hrvc11 := by decide
  hdec11 := dec_ld_a2_32
  hlw12 := lw_6c
  hrvc12 := by decide
  hdec12 := dec_sd32

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu evs) ∧
      Returned e f ∧
      (project e f.cpu evs).reads =
        ((raiseReads a.justified (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
          raiseReads a.finalized (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) ∧
      (project e f.cpu evs).writes =
        ((raiseWrites (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
          raiseWrites (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) ∧
      (project e f.cpu evs).calls = [] ∧
      (project e f.cpu evs).steps =
        1 + (if u64At m (a.store + 104) < u64At m a.justified then 13 else 3) +
        1 + (if u64At m (a.store + 144) < u64At m a.finalized then 13 else 3) + 1 := by
  rcases hfix with ⟨hText, hOff, hView, hBoard, hPlaced, hImgRead, hExec⟩
  rcases hent with ⟨hStoreAl, hStoreFit, hJusAl, hJusFit, hFinAl, hFinFit, hApartSJ, hApartSF⟩
  have hBoard' : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hBoard ▸ hadm.board
  have hView' : StateAgrees e.canRead e.sail e.cpu := hView ▸ hadm.view
  have hPl0 : CodePlaced e.base e.cpu.mem := hPlaced ▸ hadm.placed
  have hImgR : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true := hImgRead ▸ hadm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hOff]

  have hA10 : e.cpu.reg 10#5 = addr a.store := by
    simpa [argsList, UpdateUnrealizedCheckpoints.argsList, addr] using hadm.argRegs 0 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hA11 : e.cpu.reg 11#5 = addr a.justified := by
    simpa [argsList, UpdateUnrealizedCheckpoints.argsList, addr] using hadm.argRegs 1 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hA12 : e.cpu.reg 12#5 = addr a.finalized := by
    simpa [argsList, UpdateUnrealizedCheckpoints.argsList, addr] using hadm.argRegs 2 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])

  have hDst1Fit : Fits (a.store + 104) 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; unfold Fits; omega
  have hDst2Fit : Fits (a.store + 144) 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; unfold Fits; omega
  have hApart1 : Apart (a.store + 104) 40 a.justified 40 := by
    unfold Apart CHECKPOINT_BYTES STORE_FIXED STORE_CONFIG CONFIG_SIZE at hApartSJ; unfold Apart; omega
  have hApart2 : Apart (a.store + 144) 40 a.finalized 40 := by
    unfold Apart CHECKPOINT_BYTES STORE_FIXED STORE_CONFIG CONFIG_SIZE at hApartSF; unfold Apart; omega
  have hApart1Fin : Apart (a.store + 104) 40 a.finalized 40 := by
    unfold Apart CHECKPOINT_BYTES STORE_FIXED STORE_CONFIG CONFIG_SIZE at hApartSF; unfold Apart; omega
  have hJusFit40 : Fits a.justified 40 := by unfold Fits CHECKPOINT_BYTES at hJusFit; unfold Fits; omega
  have hFinFit40 : Fits a.finalized 40 := by unfold Fits CHECKPOINT_BYTES at hFinFit; unfold Fits; omega

  have hNoImg1 : ∀ i < bytes0.size, ¬Within (a.store + 104) 40 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hlt64 : i < 2 ^ 64 := Nat.lt_trans hi (by rw [bytes0_size]; omega)
    have hpl : e.base.toNat + bytes0.size ≤ 2 ^ 64 := by
      have := hPl0.1.noWrap; dsimp only [fetchTextBytes] at this; rw [bytes0_size]; omega
    have hsum : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)]
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (by
      dsimp only [Within] at hw
      unfold spec UpdateUnrealizedCheckpoints.spec UpdateUnrealizedCheckpoints.writable
        STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES Within
      omega)
    change Within e.base.toNat e.textBytes _
    rw [hText]; unfold Within; rw [hsum]; omega

  have hNoImg2 : ∀ i < bytes0.size, ¬Within (a.store + 144) 40 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hlt64 : i < 2 ^ 64 := Nat.lt_trans hi (by rw [bytes0_size]; omega)
    have hpl : e.base.toNat + bytes0.size ≤ 2 ^ 64 := by
      have := hPl0.1.noWrap; dsimp only [fetchTextBytes] at this; rw [bytes0_size]; omega
    have hsum : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)]
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (by
      dsimp only [Within] at hw
      unfold spec UpdateUnrealizedCheckpoints.spec UpdateUnrealizedCheckpoints.writable
        STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES Within
      omega)
    change Within e.base.toNat e.textBytes _
    rw [hText]; unfold Within; rw [hsum]; omega

  -- Step 0: addi a3, a0, 0x68
  obtain ⟨m1, hst0, hb1, hag1⟩ := step_addi e.sail e.cpu e.base hBoard'.1 hView' hPl0 hImgR
    0 (by rw [bytes0_size]; decide) (by decide) hPc0 0x68#12 10#5 13#5 0x06850693#32
    lw_00 rvc_00 dec_addJ
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu iAddJ := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_def, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuStep_addi]; rfl
  have hs1_a13 : s1.reg 13#5 = addr (a.store + 104) := by
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hA10]
    exact addr_add_nat a.store 104 (by unfold Fits at hDst1Fit; omega)
  have hs1_a11 : s1.reg 11#5 = addr a.justified := by
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA11]
  have hs1_reg : ∀ k : Reg, k ≠ 13#5 → s1.reg k = e.cpu.reg k := by
    intro k hk
    rw [hs1_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret])
    by_cases hk0 : k = 0#5
    · subst hk0; simp [CPU.reg]
    · rw [cpuPut_reg_ne _ hk0 hk, cpuAdvance_reg]
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iAddJ, none⟩

  -- First RAISE block (off0 = 4, srcReg = a1)
  obtain ⟨mA, sA, evsA, hsegA, hlenA, hbA, hagA, hPlA, hpcA, hregA, hmemOutA, hchkA,
      hreadsA, hwritesA, hcallsA, hlowA⟩ :=
    raise_exec e m1 s1 4 11#5 a.justified (a.store + 104) m rc1
      hb1 hBoard'.2 (hs1_def ▸ hag1) (hs1_mem ▸ hPl0) hImgR hs1_pc hs1_a13 hs1_a11
      ⟨by decide, by decide, by decide, by decide⟩
      hJusFit40 hDst1Fit hJusAl (by omega) hApart1
      (fun i _ => by rw [hs1_mem]; exact hadm.memory _)
      (fun i _ => by rw [hs1_mem]; exact hadm.memory _)
      (fun p hp => hadm.readPerm p (Or.inr (Or.inl hp)))
      (fun p hp => (hadm.writePerm p (by
        dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
          STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within] at hp ⊢
        omega)).1)
      hNoImg1

  -- Step at 0x38 (56): addi a3, a0, 0x90
  have hsA_a10 : sA.reg 10#5 = addr a.store := by
    rw [hregA 10#5 (by decide) (by decide), hs1_reg 10#5 (by decide), hA10]
  have hsA_a12 : sA.reg 12#5 = addr a.finalized := by
    rw [hregA 12#5 (by decide) (by decide), hs1_reg 12#5 (by decide), hA12]
  have hsA_sp : sA.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hregA 2#5 (by decide) (by decide), hs1_reg 2#5 (by decide)]
  obtain ⟨mB, hstB, hbB, hagB⟩ := step_addi mA sA e.base hbA hagA hPlA hImgR
    56 (by rw [bytes0_size]; decide) (by decide) (by simpa using hpcA) 0x90#12 10#5 13#5 0x09050693#32
    lw_38 rvc_38 dec_addF
  obtain ⟨sB, hsB_def⟩ : ∃ sB, sB = cpuStep sA iAddF := ⟨_, rfl⟩
  have hsB_pc : sB.pc = e.base + BitVec.ofNat 64 60 := by
    rw [hsB_def, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hpcA, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsB_mem : sB.mem = sA.mem := by rw [hsB_def, cpuStep_addi]; rfl
  have hsB_a13 : sB.reg 13#5 = addr (a.store + 144) := by
    rw [hsB_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_eq _ (by decide), hsA_a10]
    exact addr_add_nat a.store 144 (by unfold Fits at hDst2Fit; omega)
  have hsB_a12 : sB.reg 12#5 = addr a.finalized := by
    rw [hsB_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsA_a12]
  have hsB_sp : sB.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hsB_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret]); rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsA_sp]
  have hsB_reg : ∀ k : Reg, k ≠ 13#5 → sB.reg k = sA.reg k := by
    intro k hk
    rw [hsB_def]; (first | rw [cpuStep_load8] | rw [cpuStep_store8] | rw [cpuStep_bgeu] | rw [cpuStep_addi] | rw [cpuStep_ret])
    by_cases hk0 : k = 0#5
    · subst hk0; simp [CPU.reg]
    · rw [cpuPut_reg_ne _ hk0 hk, cpuAdvance_reg]
  let evB : Event := ⟨sA.pc, sA.reg 2#5, dataAccessesAt sA iAddF, none⟩

  -- Second RAISE block (off0 = 60, srcReg = a2)
  obtain ⟨mC, sC, evsC, hsegC, hlenC, hbC, hagC, hPlC, hpcC, hregC, hmemOutC, hchkC,
      hreadsC, hwritesC, hcallsC, hlowC⟩ :=
    raise_exec e mB sB 60 12#5 a.finalized (a.store + 144) m rc2
      hbB hBoard'.2 (hsB_def ▸ hagB) (hsB_mem ▸ hPlA) hImgR hsB_pc hsB_a13 hsB_a12
      ⟨by decide, by decide, by decide, by decide⟩
      hFinFit40 hDst2Fit hFinAl (by omega) hApart2
      (fun i _ => by
        rw [hsB_mem, hmemOutA _ (by
          unfold Within; have hlt : a.finalized + i < 2 ^ 64 := by unfold Fits at hFinFit40; omega
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rcases hApart1Fin with ha | ha <;> omega),
          hs1_mem]
        exact hadm.memory _)
      (fun i _ => by
        rw [hsB_mem, hmemOutA _ (by
          unfold Within; have hlt : a.store + 144 + i < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega),
          hs1_mem]
        exact hadm.memory _)
      (fun p hp => hadm.readPerm p (Or.inr (Or.inr hp)))
      (fun p hp => (hadm.writePerm p (by
        dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
          STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within] at hp ⊢
        omega)).1)
      hNoImg2

  -- Step at 0x70 (112): c.jr ra
  have hsC_ra : sC.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hregC 1#5 (by decide) (by decide), hsB_reg 1#5 (by decide),
        hregA 1#5 (by decide) (by decide), hs1_reg 1#5 (by decide)]
  have hsC_sp : sC.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hregC 2#5 (by decide) (by decide), hsB_sp]
  have hsC_ra_even : (sC.reg 1#5).toNat % 2 = 0 := hsC_ra ▸ hadm.raEven
  obtain ⟨mF, hstF, hbF, hagF⟩ := step_ret mC sC e.base hbC hagC hPlC hImgR
    (by simpa using hpcC) hsC_ra_even
  obtain ⟨sF, hsF_def⟩ : ∃ sF, sF = cpuStep sC iRet := ⟨_, rfl⟩
  let evF : Event := ⟨sC.pc, sC.reg 2#5, dataAccessesAt sC iRet, none⟩

  let preEvs := [ev0] ++ evsA ++ [evB] ++ evsC
  let evs := preEvs ++ [evF]
  have hpreSeg : SailSeg e.canRead e.sail e.cpu mC sC preEvs :=
    have hsB_seg : SailSeg e.canRead mA sA mB sB [evB] := .step rfl hstB hsB_def (hsB_def ▸ hagB) (.nil mB sB)
    have h0_seg : SailSeg e.canRead e.sail e.cpu m1 s1 [ev0] := .step rfl hst0 hs1_def (hs1_def ▸ hag1) (.nil m1 s1)
    ((h0_seg.append hsegA).append hsB_seg).append hsegC
  have hwalk : SailWalk e.canRead e.sail e.cpu mF sF evs :=
    hpreSeg.toWalk (.last rfl hstF hsF_def (hsF_def ▸ hagF))
  have hexecF : e.execRun e.sail e.cpu mF sF evs := hExec ▸ hwalk

  have hRet : Returned e ⟨mF, sF⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hsF_def]; rw [cpuStep_ret]; dsimp only
      rw [hsC_ra]; exact mask1_eq_of_even _ hadm.raEven
    · intro r hr
      have hne := lp64d_preserved_ne hr
      rw [hsF_def]; rw [cpuStep_ret]; change sC.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hregC _ hne.2.2.2.1 hne.2.2.2.2, hsB_reg _ hne.2.2.1,
          hregA _ hne.2.2.2.1 hne.2.2.2.2, hs1_reg _ hne.2.2.1]

  have hMemC_out : ∀ p, ¬Within (a.store + 104) 80 p → sC.mem p = e.cpu.mem p := by
    intro p hnw
    have hn1 : ¬Within (a.store + 104) 40 p := fun hw => hnw (by unfold Within at hw ⊢; omega)
    have hn2 : ¬Within (a.store + 144) 40 p := fun hw => hnw (by unfold Within at hw ⊢; omega)
    rw [hmemOutC p hn2, hsB_mem, hmemOutA p hn1, hs1_mem]

  have hDB0_r : dataBytes e false [ev0] = [] := by simp [ev0, dataBytes, dataAccessesAt]
  have hDB0_w : dataBytes e true [ev0] = [] := by simp [ev0, dataBytes, dataAccessesAt]
  have hDBB_r : dataBytes e false [evB] = [] := by simp [evB, dataBytes, dataAccessesAt]
  have hDBB_w : dataBytes e true [evB] = [] := by simp [evB, dataBytes, dataAccessesAt]
  have hDBF_r : dataBytes e false [evF] = [] := by simp [evF, dataBytes, dataAccessesAt]
  have hDBF_w : dataBytes e true [evF] = [] := by simp [evF, dataBytes, dataAccessesAt]

  have hReads : (project e sF evs).reads =
      ((raiseReads a.justified (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
        raiseReads a.finalized (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) := by
    dsimp only [project, evs, preEvs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hDB0_r, hDBB_r, hDBF_r, hreadsA, hreadsC]
    simp [List.filter_append]

  have hWrites : (project e sF evs).writes =
      ((raiseWrites (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
        raiseWrites (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized))).filter (pubFilter e)) := by
    dsimp only [project, evs, preEvs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hDB0_w, hDBB_w, hDBF_w, hwritesA, hwritesC]
    simp [List.filter_append]

  have hCalls : (project e sF evs).calls = [] := by
    dsimp only [project, evs, preEvs]
    rw [calls_append, calls_append, calls_append, calls_append, hcallsA, hcallsC]
    simp [calls, ev0, evB, evF]

  have hStack : (project e sF evs).stack ≤ spec.stackBound .riscv64 m a := by
    dsimp only [project, stackUse, spec, UpdateUnrealizedCheckpoints.spec]
    have hlow_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
      intro ev hev
      simp only [evs, preEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (((rfl | hevA) | rfl) | hevC) | rfl
      · rfl
      · rw [hlowA ev hevA, hs1_reg 2#5 (by decide)]
      · exact hsA_sp
      · rw [hlowC ev hevC, hsB_sp]
      · exact hsC_sp
    have hfold : ∀ l : List Event, (∀ ev ∈ l, ev.sp = e.cpu.reg 2#5) →
        (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        have hhd : (e.cpu.reg 2 - hd.sp).toNat = 0 := by
          rw [hl hd (List.mem_cons_self ..)]; simp
        simp only [List.map_cons, List.foldl_cons, hhd, Nat.zero_max]
        exact ih (fun ev hev => hl ev (List.mem_cons_of_mem hd hev))
    rw [hfold evs hlow_all]; omega

  have hSteps : (project e sF evs).steps =
      1 + (if u64At m (a.store + 104) < u64At m a.justified then 13 else 3) +
      1 + (if u64At m (a.store + 144) < u64At m a.finalized then 13 else 3) + 1 := by
    dsimp only [project, evs, preEvs]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenA, hlenC]

  have hStepsLe : (project e sF evs).steps ≤ stepBound m a := by
    rw [hSteps]; unfold stepBound
    by_cases h1 : u64At m (a.store + 104) < u64At m a.justified <;>
      by_cases h2 : u64At m (a.store + 144) < u64At m a.finalized <;>
      simp [h1, h2]

  have hResult : spec.result m a (project e sF evs).status (project e sF evs).after := by
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.result,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, STORE_UNREALIZED_FINALIZED_CHECKPOINT, project]
    change HoldsCheckpoint sF.mem (a.store + 104) (expectedStore m a).unrealizedJustifiedCheckpoint ∧
      HoldsCheckpoint sF.mem (a.store + 144) (expectedStore m a).unrealizedFinalizedCheckpoint
    have hSfm : sF.mem = sC.mem := by rw [hsF_def, cpuStep_ret]
    rw [hSfm]
    refine ⟨?_, ?_⟩
    · rw [expectedStore_unrealizedJustifiedCheckpoint]
      dsimp only [STORE_UNREALIZED_JUSTIFIED_CHECKPOINT]
      have hnot2 : ∀ i < 40, ¬Within (a.store + 144) 40 (addr (a.store + 104 + i)) := by
        intro i hi hw
        unfold Within at hw
        have hlt64 : a.store + 104 + i < 2 ^ 64 := by unfold Fits at hDst1Fit; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
      by_cases h1 : u64At m (a.store + 104) < u64At m a.justified
      · simp only [h1, ↓reduceIte] at hchkA ⊢
        exact holdsCheckpoint_of_mem_eq hchkA (fun i hi => by
          rw [hmemOutC _ (hnot2 i hi), hsB_mem])
      · simp only [h1, ↓reduceIte] at hchkA ⊢
        exact holdsCheckpoint_of_mem_eq (holdsCheckpoint_checkpointAt m (a.store + 104)) (fun i hi => by
          rw [hmemOutC _ (hnot2 i hi), hsB_mem, hchkA, hs1_mem]
          exact hadm.memory _)
    · rw [expectedStore_unrealizedFinalizedCheckpoint]
      dsimp only [STORE_UNREALIZED_FINALIZED_CHECKPOINT]
      by_cases h2 : u64At m (a.store + 144) < u64At m a.finalized
      · simp only [h2, ↓reduceIte] at hchkC ⊢
        exact hchkC
      · simp only [h2, ↓reduceIte] at hchkC ⊢
        exact holdsCheckpoint_of_mem_eq (holdsCheckpoint_checkpointAt m (a.store + 144)) (fun i hi => by
          have hnot1 : ¬Within (a.store + 104) 40 (addr (a.store + 144 + i)) := by
            unfold Within
            have hlt64 : a.store + 144 + i < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
          rw [hchkC, hsB_mem, hmemOutA _ hnot1, hs1_mem]
          exact hadm.memory _)

  have hWritesPerm : ∀ p ∈ (project e sF evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWrites] at hp
    simp only [List.mem_filter, List.mem_append] at hp
    left
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within]
    rcases hp.1 with hp1 | hp2
    · have := raiseWrites_mem hp1 hDst1Fit; unfold Within at this; omega
    · have := raiseWrites_mem hp2 hDst2Fit; unfold Within at this; omega

  have hReadsPerm : ∀ p ∈ (project e sF evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReads] at hp
    simp only [List.mem_filter, List.mem_append] at hp
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within]
    rcases hp.1 with hp1 | hp2
    · rcases raiseReads_mem hp1 hJusFit40 hDst1Fit with hr | hr
      · left; right; left; exact hr
      · left; left; unfold Within at hr; omega
    · rcases raiseReads_mem hp2 hFinFit40 hDst2Fit with hr | hr
      · left; right; right; exact hr
      · left; left; unfold Within at hr; omega

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → (project e sF evs).after p = m p := by
    intro p hnw _ _
    dsimp only [project]
    change sF.mem p = m p
    have hSfm : sF.mem = sC.mem := by rw [hsF_def, cpuStep_ret]
    rw [hSfm, hMemC_out p hnw]
    exact hadm.memory p

  refine ⟨⟨mF, sF⟩, evs, hexecF, ?_, hRet, hReads, hWrites, hCalls, hSteps⟩
  exact
    { result := hResult
      writes := hWritesPerm
      reads := hReadsPerm
      unchanged := hUnchanged
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCalls] at hc; cases hc
      stack := hStack
      steps := hStepsLe
      effects := rfl }

/-! ## Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hexec, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f.cpu evs, evs, hexec, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hexec', hproj⟩
  have hw1 : SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs := hfix.2.2.2.2.2.2 ▸ hexec
  have hw2 : SailWalk e.canRead e.sail e.cpu f'.sail f'.cpu evs' := hfix.2.2.2.2.2.2 ▸ hexec'
  obtain ⟨hm, hcpu, hevs⟩ := SailWalk.unique hw1 hw2
  have hf : f' = f := by cases f; cases f'; simp only at hm hcpu; subst hm; subst hcpu; rfl
  subst hf; subst hevs
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent _ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩
    hpub hnonsec hex₁ hex₂
  obtain ⟨f₁', evs₁', hex₁', _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent hfix₁ hadm₁
  obtain ⟨f₂', evs₂', hex₂', _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent hfix₂ hadm₂
  rcases hex₁ with ⟨evs₁, hwalk₁, hproj₁⟩
  rcases hex₂ with ⟨evs₂, hwalk₂, hproj₂⟩
  have hw1' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁'.sail f₁'.cpu evs₁' := hfix₁.2.2.2.2.2.2 ▸ hex₁'
  have hw1 : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := hfix₁.2.2.2.2.2.2 ▸ hwalk₁
  have hw2' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂'.sail f₂'.cpu evs₂' := hfix₂.2.2.2.2.2.2 ▸ hex₂'
  have hw2 : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := hfix₂.2.2.2.2.2.2 ▸ hwalk₂
  obtain ⟨hm1, hcpu1, hevs1⟩ := SailWalk.unique hw1' hw1
  obtain ⟨hm2, hcpu2, hevs2⟩ := SailWalk.unique hw2' hw2
  have hf1 : f₁ = f₁' := by cases f₁; cases f₁'; simp only at hm1 hcpu1; subst hm1; subst hcpu1; rfl
  have hf2 : f₂ = f₂' := by cases f₂; cases f₂'; simp only at hm2 hcpu2; subst hm2; subst hcpu2; rfl
  subst hf1; subst hf2; subst hevs1; subst hevs2
  rcases hent with ⟨_, hStoreFit, _, hJusFit, _, hFinFit, _, _⟩
  have heq_mem : ∀ (base len : Nat), (∀ j < len, spec.readable m₁ a (addr (base + j))) →
      Fits base len →
      ∀ j < len, m₁ (addr (base + j)) = m₂ (addr (base + j)) := by
    intro base len hr _ j hj
    exact hnonsec _ (hr j hj) (fun hs => by simp [spec, UpdateUnrealizedCheckpoints.spec] at hs)
  have hDst1Fit : Fits (a.store + 104) 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; unfold Fits; omega
  have hDst2Fit : Fits (a.store + 144) 40 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; unfold Fits; omega
  have huJ : u64At m₁ (a.store + 104) = u64At m₂ (a.store + 104) :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem (a.store + 104) 8 (fun j hj => by
      left; unfold Within; have hlt : a.store + 104 + j < 2 ^ 64 := by unfold Fits at hDst1Fit; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES; omega)
      (by unfold Fits at hDst1Fit ⊢; omega))
  have huF : u64At m₁ (a.store + 144) = u64At m₂ (a.store + 144) :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem (a.store + 144) 8 (fun j hj => by
      left; unfold Within; have hlt : a.store + 144 + j < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES; omega)
      (by unfold Fits at hDst2Fit ⊢; omega))
  have huJus : u64At m₁ a.justified = u64At m₂ a.justified :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem a.justified 8 (fun j hj => by
      right; left; unfold Within; have hlt : a.justified + j < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hJusFit; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold CHECKPOINT_BYTES; omega)
      (by unfold Fits CHECKPOINT_BYTES at hJusFit; unfold Fits; omega))
  have huFin : u64At m₁ a.finalized = u64At m₂ a.finalized :=
    u64At_eq_of_bytes m₁ m₂ _ _ (heq_mem a.finalized 8 (fun j hj => by
      right; right; unfold Within; have hlt : a.finalized + j < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hFinFit; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold CHECKPOINT_BYTES; omega)
      (by unfold Fits CHECKPOINT_BYTES at hFinFit; unfold Fits; omega))
  have hPF : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hreads₁, hreads₂, hPF, huJ, huJus, huF, huFin]
  · rw [hwrites₁, hwrites₂, hPF, huJ, huJus, huF, huFin]
  · rw [hcalls₁, hcalls₂]
  · rw [hsteps₁, hsteps₂, huJ, huJus, huF, huFin]

/-! ## Non-Vacuity Witness -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80010000#64
private def wRa : Addr := 0x80002000#64
private def wArgs : Args := { store := 0x80100000, justified := 0x80200000, finalized := 0x80300000 }

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size then
    linkedByte (p.toNat - 0x80001000)
  else if 0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + STORE_FIXED then
    0#8
  else if 0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 40 then
    0#8
  else if 0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 40 then
    0#8
  else
    0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base n : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
  match n with
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte n)

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat) :
    (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte (k - base)) else m.get? k := by
  induction n with
  | zero => simp only [insertCode]; rw [ite_eq_right (by omega)]
  | succ n ih =>
    simp only [insertCode]
    change (Std.ExtHashMap.insert (insertCode m base n) (base + n) (linkedByte n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte n) else (insertCode m base n).get? k) = _
    rw [ih]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have hsub : k - base = n := by omega
      simp [hk, h1, hsub]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base n : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
  match n with
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat) :
    (insertZeros m base n).get? k =
      if base ≤ k ∧ k < base + n then some 0#8 else m.get? k := by
  induction n with
  | zero => simp only [insertZeros]; rw [ite_eq_right (by omega)]
  | succ n ih =>
    simp only [insertZeros]
    change (Std.ExtHashMap.insert (insertZeros m base n) (base + n) 0#8)[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some 0#8 else (insertZeros m base n).get? k) = _
    rw [ih]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (decide (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes) ||
    decide (0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + STORE_FIXED) ||
    decide (0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 40) ||
    decide (0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 40))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && decide (0x80100000 + 104 ≤ p.toNat ∧ p.toNat < 0x80100000 + 104 + 80)

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  let m0 : Std.ExtHashMap Nat (BitVec 8) := ∅
  let m1 := insertCode m0 0x80001000 bytes0.size
  let m2 := insertZeros m1 (0x80001000 + bytes0.size) 2
  let m3 := insertZeros m2 0x80100000 STORE_FIXED
  let m4 := insertZeros m3 0x80200000 40
  insertZeros m4 0x80300000 40

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  dsimp only [wInitMem, wRefMem, fetchTextBytes] at hp ⊢
  rw [insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertCode_get]
  have hbsize : bytes0.size = 114 := bytes0_size
  have hsf : STORE_FIXED = 2224 := rfl
  rcases hp with ((hp | hp) | hp) | hp
  · have hno4 : ¬(0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 40) := by omega
    have hno3 : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 40) := by omega
    have hno2 : ¬(0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + STORE_FIXED) := by rw [hsf]; omega
    rw [ite_eq_right hno4, ite_eq_right hno3, ite_eq_right hno2]
    by_cases h114 : p.toNat < 0x80001000 + 114
    · have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size := ⟨hp.1, by omega⟩
      have hnoPad : ¬(0x80001000 + bytes0.size ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size + 2) := by omega
      rw [ite_eq_right hnoPad, ite_eq_left hc, ite_eq_left hc]
    · have hcPad : 0x80001000 + bytes0.size ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size + 2 := by omega
      have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size) := by omega
      rw [ite_eq_left hcPad, ite_eq_right hnoC]; simp only [ite_self]
  · have hno4 : ¬(0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 40) := by omega
    have hno3 : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 40) := by omega
    have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size) := by omega
    rw [ite_eq_right hno4, ite_eq_right hno3, ite_eq_left hp, ite_eq_right hnoC]; simp only [ite_self]
  · have hno4 : ¬(0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 40) := by omega
    have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size) := by omega
    rw [ite_eq_right hno4, ite_eq_left hp, ite_eq_right hnoC]; simp only [ite_self]
  · have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size) := by omega
    rw [ite_eq_left hp, ite_eq_right hnoC]; simp only [ite_self]

private def wRegFn : Reg → Addr
  | 1#5 => wRa
  | 2#5 => wSp
  | 10#5 => addr wArgs.store
  | 11#5 => addr wArgs.justified
  | 12#5 => addr wArgs.finalized
  | _ => 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wSail : SailMachine :=
  scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := bytes0.size
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := CodePlaced wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
    dsimp only [fetchTextBytes] at hq
    have hsf : STORE_FIXED = 2224 := rfl
    rcases hq with ((hq | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hbsize : bytes0.size = 114 := bytes0_size
    have hi114 : i < 114 := hbsize ▸ hi
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + bytes0.size := by omega
    rw [hBaseN, ite_eq_left hRange, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl hq))
  have hFixW : fixEnv wEnv := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [wArgs]
    · unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; simp [wArgs]
    · simp [wArgs]
    · unfold Fits CHECKPOINT_BYTES; simp [wArgs]
    · simp [wArgs]
    · unfold Fits CHECKPOINT_BYTES; simp [wArgs]
    · unfold Apart STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES; simp [wArgs]
    · unfold Apart STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES; simp [wArgs]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, hFixW, ?_⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, UpdateUnrealizedCheckpoints.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, UpdateUnrealizedCheckpoints.argsList, wArgs]
  · intro x hx
    simp only [argsList, UpdateUnrealizedCheckpoints.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within (wArgs.store + 104) 80 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hbsize : bytes0.size = 114 := bytes0_size
    dsimp only [wEnv] at hImg
    rw [hwb, hbsize] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within (wArgs.store + 104) 80 p ∨ Within wArgs.justified 40 p ∨ Within wArgs.finalized 40 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    have hsf : STORE_FIXED = 2224 := rfl
    rcases hp with hp | hp | hp
    · exact Or.inl (Or.inl (Or.inr (by rw [hsf]; omega)))
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp
  · intro p hp
    change Within (wArgs.store + 104) 80 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    have hsf : STORE_FIXED = 2224 := rfl
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inr (by rw [hsf]; omega)))
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_update_unrealized_checkpoints

end
