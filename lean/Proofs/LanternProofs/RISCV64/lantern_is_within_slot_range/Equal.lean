import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_within_slot_rangeImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.IsWithinSlotRange

/-!
Formal verification of `lantern_is_within_slot_range` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.IsWithinSlotRange.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_is_within_slot_range.{bytes0, relocations0}`, executing on the
pinned Sail model (`Lantern.Models.RISCV64.stepScalar`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_is_within_slot_range

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_within_slot_range (bytes0 relocations0 variants Variant)
open Lantern.Reference
open Lantern.Reference.IsWithinSlotRange
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsWithinSlotRange.spec
abbrev argsList := Lantern.Reference.IsWithinSlotRange.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 32

/-! ## Linked built-code image (`bytes0` + 10 `R_RISCV_BRANCH` relocations) -/

private def expectedRelocs : List Lantern.Models.Relocation := [
  ⟨0xc, ".local+0x1a", "R_RISCV_BRANCH"⟩,
  ⟨0x16, ".local+0x1c", "R_RISCV_BRANCH"⟩,
  ⟨0x24, ".local+0x2a", "R_RISCV_BRANCH"⟩,
  ⟨0x2a, ".local+0x6e", "R_RISCV_BRANCH"⟩,
  ⟨0x32, ".local+0x6a", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0x6a", "R_RISCV_BRANCH"⟩,
  ⟨0x48, ".local+0x56", "R_RISCV_BRANCH"⟩,
  ⟨0x52, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x66", "R_RISCV_BRANCH"⟩,
  ⟨0x66, ".local+0x6e", "R_RISCV_BRANCH"⟩
]

private def linkedBytes : ByteArray :=
  if relocations0 == expectedRelocs then
    let b := bytes0.data
    let b := b.set! 0x0d (0x97 : UInt8)
    let b := b.set! 0x17 (0x73 : UInt8)
    let b := b.set! 0x25 (0xf3 : UInt8)
    let b := b.set! 0x2b (0xe2 : UInt8)
    let b := b.set! 0x2d (0x04 : UInt8)
    let b := b.set! 0x33 (0xec : UInt8)
    let b := b.set! 0x35 (0x02 : UInt8)
    let b := b.set! 0x39 (0x89 : UInt8)
    let b := b.set! 0x3b (0x02 : UInt8)
    let b := b.set! 0x49 (0x97 : UInt8)
    let b := b.set! 0x53 (0x73 : UInt8)
    let b := b.set! 0x61 (0xf3 : UInt8)
    let b := b.set! 0x67 (0xe4 : UInt8)
    ByteArray.mk b
  else
    bytes0

private theorem bytes0_size : bytes0.size = 114 := by decide
private theorem linkedBytes_size : linkedBytes.size = 114 := by decide

private def linkedByte (i : Nat) : BitVec 8 :=
  (linkedBytes.data[i]!).toBitVec

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lw_00 : lWord 0x00 = 0x1a053803#32 := by decide
private theorem lw_04 : lWord 0x04 = 0x0305b8b3#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x03058733#32 := by decide
private theorem lw_0c : lWord 0x0c = 0x00089763#32 := by decide
private theorem lw_10 : lWord 0x10 = 0x01053803#32 := by decide
private theorem lh_14 : lHalf 0x14 = 0x9742#16 := by decide
private theorem lw_16 : lWord 0x16 = 0x01077363#32 := by decide
private theorem lh_1a : lHalf 0x1a = 0x577d#16 := by decide
private theorem lw_1c : lWord 0x1c = 0x28053803#32 := by decide
private theorem lw_20 : lWord 0x20 = 0x010687b3#32 := by decide
private theorem lw_24 : lWord 0x24 = 0x0107f363#32 := by decide
private theorem lh_28 : lHalf 0x28 = 0x57fd#16 := by decide
private theorem lw_2a : lWord 0x2a = 0x04e7e263#32 := by decide
private theorem lw_2e : lWord 0x2e = 0x00c582b3#32 := by decide
private theorem lw_32 : lWord 0x32 = 0x02b2ec63#32 := by decide
private theorem lh_36 : lHalf 0x36 = 0x0285#16 := by decide
private theorem lw_38 : lWord 0x38 = 0x02028963#32 := by decide
private theorem lw_3c : lWord 0x3c = 0x1a053803#32 := by decide
private theorem lw_40 : lWord 0x40 = 0x0302b8b3#32 := by decide
private theorem lw_44 : lWord 0x44 = 0x03028733#32 := by decide
private theorem lw_48 : lWord 0x48 = 0x00089763#32 := by decide
private theorem lw_4c : lWord 0x4c = 0x01053803#32 := by decide
private theorem lh_50 : lHalf 0x50 = 0x9742#16 := by decide
private theorem lw_52 : lWord 0x52 = 0x01077363#32 := by decide
private theorem lh_56 : lHalf 0x56 = 0x577d#16 := by decide
private theorem lw_58 : lWord 0x58 = 0x28053803#32 := by decide
private theorem lw_5c : lWord 0x5c = 0x010707b3#32 := by decide
private theorem lw_60 : lWord 0x60 = 0x0107f363#32 := by decide
private theorem lh_64 : lHalf 0x64 = 0x57fd#16 := by decide
private theorem lw_66 : lWord 0x66 = 0x00d7e463#32 := by decide
private theorem lh_6a : lHalf 0x6a = 0x4505#16 := by decide
private theorem lh_6c : lHalf 0x6c = 0x8082#16 := by decide
private theorem lh_6e : lHalf 0x6e = 0x4501#16 := by decide
private theorem lh_70 : lHalf 0x70 = 0x8082#16 := by decide

private theorem rvc_14 : isRVC 0x9742#16 = true := by decide
private theorem rvc_1a : isRVC 0x577d#16 = true := by decide
private theorem rvc_28 : isRVC 0x57fd#16 = true := by decide
private theorem rvc_36 : isRVC 0x0285#16 = true := by decide
private theorem rvc_6a : isRVC 0x4505#16 = true := by decide
private theorem rvc_6c : isRVC 0x8082#16 = true := by decide
private theorem rvc_6e : isRVC 0x4501#16 = true := by decide

private theorem not_rvc_00 : isRVC (lHalf 0x00) = false := by decide
private theorem not_rvc_04 : isRVC (lHalf 0x04) = false := by decide
private theorem not_rvc_08 : isRVC (lHalf 0x08) = false := by decide
private theorem not_rvc_0c : isRVC (lHalf 0x0c) = false := by decide
private theorem not_rvc_10 : isRVC (lHalf 0x10) = false := by decide
private theorem not_rvc_16 : isRVC (lHalf 0x16) = false := by decide
private theorem not_rvc_1c : isRVC (lHalf 0x1c) = false := by decide
private theorem not_rvc_20 : isRVC (lHalf 0x20) = false := by decide
private theorem not_rvc_24 : isRVC (lHalf 0x24) = false := by decide
private theorem not_rvc_2a : isRVC (lHalf 0x2a) = false := by decide
private theorem not_rvc_2e : isRVC (lHalf 0x2e) = false := by decide
private theorem not_rvc_32 : isRVC (lHalf 0x32) = false := by decide
private theorem not_rvc_38 : isRVC (lHalf 0x38) = false := by decide
private theorem not_rvc_3c : isRVC (lHalf 0x3c) = false := by decide
private theorem not_rvc_40 : isRVC (lHalf 0x40) = false := by decide
private theorem not_rvc_44 : isRVC (lHalf 0x44) = false := by decide
private theorem not_rvc_48 : isRVC (lHalf 0x48) = false := by decide
private theorem not_rvc_4c : isRVC (lHalf 0x4c) = false := by decide
private theorem not_rvc_52 : isRVC (lHalf 0x52) = false := by decide
private theorem not_rvc_58 : isRVC (lHalf 0x58) = false := by decide
private theorem not_rvc_5c : isRVC (lHalf 0x5c) = false := by decide
private theorem not_rvc_60 : isRVC (lHalf 0x60) = false := by decide
private theorem not_rvc_66 : isRVC (lHalf 0x66) = false := by decide

/-! ## Decoded Instructions -/

private abbrev i_ld_dur     : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i_mulhu_11   : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 17#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_mul_11     : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 14#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_bne        : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE))
private abbrev i_ld_gen     : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i_c_add      : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 16#5))
private abbrev i_bgeu_14    : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 14#5, .BGEU))
private abbrev i_cli_14     : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 14#5))
private abbrev i_ld_disp    : instruction := .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i_add_15_13  : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 15#5, .ADD))
private abbrev i_bgeu_15    : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 15#5, .BGEU))
private abbrev i_cli_15     : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 15#5))
private abbrev i_bltu_15_14 : instruction := .Make_instruction_B (.BTYPE (68#13, .Regidx 14#5, .Regidx 15#5, .BLTU))
private abbrev i_add_5      : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 11#5, .Regidx 5#5, .ADD))
private abbrev i_bltu_5_11  : instruction := .Make_instruction_B (.BTYPE (56#13, .Regidx 11#5, .Regidx 5#5, .BLTU))
private abbrev i_c_addi_5   : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 5#5))
private abbrev i_beq_5      : instruction := .Make_instruction_B (.BTYPE (50#13, .Regidx 0#5, .Regidx 5#5, .BEQ))
private abbrev i_mulhu_5    : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 5#5, .Regidx 17#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_mul_5      : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 5#5, .Regidx 14#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_add_15_14  : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 14#5, .Regidx 15#5, .ADD))
private abbrev i_bltu_15_13 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 13#5, .Regidx 15#5, .BLTU))
private abbrev i_cli_10_1   : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))
private abbrev i_cli_10_0   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i_jr         : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_dur (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053803#32).run m = .ok i_ld_dur m := by
  unfold ext_decode encdec_backwards i_ld_dur
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0305b8b3#32).run m = .ok i_mulhu_11 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0305b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03058733#32).run m = .ok i_mul_11 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03058733#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00089763#32).run m = .ok i_bne m := by
  unfold ext_decode encdec_backwards i_bne
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_gen (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053803#32).run m = .ok i_ld_gen m := by
  unfold ext_decode encdec_backwards i_ld_gen
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9742#16).run m = .ok i_c_add m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_c_add
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01077363#32).run m = .ok i_bgeu_14 m := by
  unfold ext_decode encdec_backwards i_bgeu_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x577d#16).run m = .ok i_cli_14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_disp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x28053803#32).run m = .ok i_ld_disp m := by
  unfold ext_decode encdec_backwards i_ld_disp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add_15_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010687b3#32).run m = .ok i_add_15_13 m := by
  unfold ext_decode encdec_backwards i_add_15_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu_15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0107f363#32).run m = .ok i_bgeu_15 m := by
  unfold ext_decode encdec_backwards i_bgeu_15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli_15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x57fd#16).run m = .ok i_cli_15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_15_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04e7e263#32).run m = .ok i_bltu_15_14 m := by
  unfold ext_decode encdec_backwards i_bltu_15_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c582b3#32).run m = .ok i_add_5 m := by
  unfold ext_decode encdec_backwards i_add_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_5_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02b2ec63#32).run m = .ok i_bltu_5_11 m := by
  unfold ext_decode encdec_backwards i_bltu_5_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_addi_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0285#16).run m = .ok i_c_addi_5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_c_addi_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beq_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02028963#32).run m = .ok i_beq_5 m := by
  unfold ext_decode encdec_backwards i_beq_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0302b8b3#32).run m = .ok i_mulhu_5 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0302b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03028733#32).run m = .ok i_mul_5 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03028733#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add_15_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010707b3#32).run m = .ok i_add_15_14 m := by
  unfold ext_decode encdec_backwards i_add_15_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_15_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d7e463#32).run m = .ok i_bltu_15_13 m := by
  unfold ext_decode encdec_backwards i_bltu_15_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli_10_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok i_cli_10_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_10_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_cli_10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i_cli_10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i_jr m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Pure CPU Step Semantics & `SailWalk` -/

private def instRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 416#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 640#64, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64))
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE)) =>
      if s.reg 17#5 ≠ s.reg 0#5 then { s with pc := s.pc + 14#64 } else cpuAdvance s 4
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64))
  | .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 16#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 16#5)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx rs1, .BGEU)) =>
      if (s.reg 16#5).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (63#6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (BitVec.ofNat 64 (2 ^ 64 - 1))
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64))
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 + 1#64)
  | .Make_instruction_B (.BTYPE (50#13, .Regidx 0#5, .Regidx 5#5, .BEQ)) =>
      if s.reg 5#5 = s.reg 0#5 then { s with pc := s.pc + 50#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (1#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 1#64
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_ld_dur (s : CPU) :
    cpuStep s i_ld_dur = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_mulhu_11 (s : CPU) :
    cpuStep s i_mulhu_11 = cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_mul_11 (s : CPU) :
    cpuStep s i_mul_11 = cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_mulhu_5 (s : CPU) :
    cpuStep s i_mulhu_5 = cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 5#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_mul_5 (s : CPU) :
    cpuStep s i_mul_5 = cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg 5#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_bne (s : CPU) :
    cpuStep s i_bne = (if s.reg 17#5 ≠ s.reg 0#5 then { s with pc := s.pc + 14#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_ld_gen (s : CPU) :
    cpuStep s i_ld_gen = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_c_add (s : CPU) :
    cpuStep s i_c_add = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 16#5) := rfl
private theorem cpuStep_bgeu_14 (s : CPU) :
    cpuStep s i_bgeu_14 = (if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_cli_14 (s : CPU) :
    cpuStep s i_cli_14 = cpuPut (cpuAdvance s 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_ld_disp (s : CPU) :
    cpuStep s i_ld_disp = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64)) := rfl
private theorem cpuStep_add_15_13 (s : CPU) :
    cpuStep s i_add_15_13 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 13#5 + s.reg 16#5) := rfl
private theorem cpuStep_bgeu_15 (s : CPU) :
    cpuStep s i_bgeu_15 = (if (s.reg 16#5).toNat ≤ (s.reg 15#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_cli_15 (s : CPU) :
    cpuStep s i_cli_15 = cpuPut (cpuAdvance s 2) 15#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_bltu_15_14 (s : CPU) :
    cpuStep s i_bltu_15_14 = (if (s.reg 15#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 68#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_add_5 (s : CPU) :
    cpuStep s i_add_5 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 11#5 + s.reg 12#5) := rfl
private theorem cpuStep_bltu_5_11 (s : CPU) :
    cpuStep s i_bltu_5_11 = (if (s.reg 5#5).toNat < (s.reg 11#5).toNat then { s with pc := s.pc + 56#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c_addi_5 (s : CPU) :
    cpuStep s i_c_addi_5 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 + 1#64) := rfl
private theorem cpuStep_beq_5 (s : CPU) :
    cpuStep s i_beq_5 = (if s.reg 5#5 = s.reg 0#5 then { s with pc := s.pc + 50#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_add_15_14 (s : CPU) :
    cpuStep s i_add_15_14 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 14#5 + s.reg 16#5) := rfl
private theorem cpuStep_bltu_15_13 (s : CPU) :
    cpuStep s i_bltu_15_13 = (if (s.reg 15#5).toNat < (s.reg 13#5).toNat then { s with pc := s.pc + 8#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_cli_10_1 (s : CPU) :
    cpuStep s i_cli_10_1 = cpuPut (cpuAdvance s 2) 10#5 1#64 := rfl
private theorem cpuStep_cli_10_0 (s : CPU) :
    cpuStep s i_cli_10_0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s i_jr = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Placed (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 116 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def HasImage (e : Env) (_v : Variant) : Prop :=
  e.textBytes = 114 ∧
  e.entryOffset = 0 ∧
  e.board = Board e.base e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (Placed e.base e.cpu ∧
    e.canRead (e.base + 114#64) 1 = true ∧ e.canRead (e.base + 115#64) 1 = true) ∧
  e.imageRead = (∀ p, Within e.base.toNat 114 p → e.canRead p 1 = true) ∧
  (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Arithmetic, Saturation, & Memory Helpers -/

private def satSlotTime (m : Lantern.Reference.Memory) (a : Args) (sVal : Nat) : Nat :=
  min (sVal * slotDurationMs m a + genesisTimeMs m a) (2 ^ 64 - 1)

private def satWithDisp (tVal dispVal : Nat) : Nat :=
  min (tVal + dispVal) (2 ^ 64 - 1)

private theorem satSlotTime_lt (m : Lantern.Reference.Memory) (a : Args) (sVal : Nat) :
    satSlotTime m a sVal < 2 ^ 64 := by
  unfold satSlotTime; omega

private theorem satWithDisp_lt (tVal dispVal : Nat) :
    satWithDisp tVal dispVal < 2 ^ 64 := by
  unfold satWithDisp; omega

private theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hp : x * y < 2 ^ 128 := by
    have : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at ht
    change (x * y) / 2 ^ 64 = 0 at ht
    exact Nat.lt_of_div_eq_zero (by decide) ht
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hlt]
    rfl

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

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

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hWin : RAMWindow base 116)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true)
    (hPad115 : canRead (base + 115#64) 1 = true)
    (off k : Nat) (hk : off + k ≤ 116) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  by_cases hlt114 : off + j < 114
  · apply hImgRead
    unfold Within
    have hNoWrap := hWin.noWrap
    have h1 : off + j < 2 ^ 64 := by omega
    have h2 : base.toNat + (off + j) < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  · rcases (by omega : off + j = 114 ∨ off + j = 115) with heq | heq <;>
    · rw [heq]; first | exact hPad114 | exact hPad115

private theorem pc_mod2_at (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 116) (off : Nat) (hoff : off < 116) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hNoWrap := hWin.noWrap
  have h1 : off < 2 ^ 64 := by omega
  have h2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem pc_add_off {base : Addr} (_hWin : RAMWindow base 116)
    {a b : Nat} (_hb : a + b < 116) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem field_perm {canReadFn : Addr → Bool} {m : Lantern.Reference.Memory} {x : Args}
    (ent : spec.entry m x)
    (hperm : ∀ p, spec.readable m x p → canReadFn p = true)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) :
    ∀ j < 8, canReadFn (addr (x.store + off) + BitVec.ofNat 64 j) = true := by
  intro j hj
  apply hperm
  have hfit : Fits x.store STORE_FIXED := ent.2.1
  have hfit_nat : x.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hsum : x.store + off + j < 2 ^ 64 := by omega
  have hadd := addr_add_nat (x.store + off) j hsum
  change Within x.store STORE_FIXED (addr (x.store + off) + BitVec.ofNat 64 j)
  unfold Within
  rw [hadd, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem cpuPut_reg_ne (s : CPU) {d r : Reg} {v : Addr} (_hr0 : r ≠ 0#5) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem lp64d_ne_0 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 0#5 := by decide
private theorem lp64d_ne_5 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 5#5 := by decide
private theorem lp64d_ne_10 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 10#5 := by decide
private theorem lp64d_ne_14 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 14#5 := by decide
private theorem lp64d_ne_15 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 15#5 := by decide
private theorem lp64d_ne_16 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 16#5 := by decide
private theorem lp64d_ne_17 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 17#5 := by decide

/-! ## Generic Step Lemmas -/

private theorem step_ld_field {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (imm : BitVec 12) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (hstore_eq : s.reg 10#5 + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (addr fld))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg 10#5 + imm.signExtend 64) 8 := by
    rw [hstore_eq]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg 10#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hstore_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg 10#5 + imm.signExtend 64) 8 = true := by
    rw [hstore_eq]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 inst 16#5 (read64Mem s.mem (addr fld)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s 10#5 16#5 imm
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    rw [hinst]
    simpa [hstore_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem step_mulhu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst 17#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 rs1 17#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      rw [hinst]
      simpa [mult_unsigned_high] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem step_mul {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst 14#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 rs1 14#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      rw [hinst]
      simpa [mult_signed_low] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem step_bne {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (hdec : (ext_decode w).run m = .ok i_bne m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_bne) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_bne) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have himm : ((14#13 : BitVec 13).signExtend 64) = 14#64 := by decide
  have himm2 : ((14#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_bne (decide (s.reg 17#5 ≠ s.reg 0#5)) (s.pc + 14#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 17#5 0#5 14#13 himm2 hpc_m2
    simpa [i_bne, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc i_bne hdec hm', hb', ?_⟩
  rw [cpuStep_bne]
  by_cases hc : s.reg 17#5 ≠ s.reg 0#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    split; exact hag'; contradiction
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    split; contradiction; exact hag'

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : lHalf off = 0x9742#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_c_add) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_c_add) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x9742#16 := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hw16
  have hdec := dec_c_add m hboard
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 14#5, .Regidx 14#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_c_add exp 14#5 (s.reg 14#5 + s.reg 16#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 16#5 14#5 14#5 .ADD
    simpa [exp] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x9742#16 hread2 rvc_14 i_c_add hdec hm', hb', ?_⟩
  rw [cpuStep_c_add]; exact hag'

private theorem step_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx rs1, .BGEU)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (if (s.reg 16#5).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have himm : ((6#13 : BitVec 13).signExtend 64) = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 inst
    (decide ((s.reg 16#5).toNat ≤ (s.reg rs1).toNat)) (s.pc + 6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd rs1 16#5 6#13 himm2 hpc_m2
      rw [hinst]
      simpa [himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc inst hdec hm', hb', ?_⟩
  by_cases hc : (s.reg 16#5).toNat ≤ (s.reg rs1).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

private theorem step_cli_neg1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : lHalf off = hw16) (hrvc : isRVC hw16 = true)
    (rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LI (63#6, .Regidx rd)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (BitVec.ofNat 64 (2 ^ 64 - 1))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hlh
  let exp : instruction := .Make_instruction_I (.ITYPE ((63#6 : BitVec 6).signExtend 12, zreg, .Regidx rd, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 inst exp rd (BitVec.ofNat 64 (2 ^ 64 - 1))
    (by rw [hinst]; simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((63#6 : BitVec 6).signExtend 12) 0#5 rd .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((63#6 : BitVec 6).signExtend 12).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4 hw16 hread2 hrvc inst hdec hm', hb', hag'⟩

private theorem step_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (rs2 rs1 rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst rd (s.reg rs1 + s.reg rs2) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg rs2 rs1 rd .ADD
    rw [hinst]; exact hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))
    (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 linkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hrvc
  have htgt_m2 : (s.pc + imm.signExtend 64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add]
    have hm := Nat.mod_lt (s.pc.toNat + (imm.signExtend 64).toNat) (by decide : 0 < 2 ^ 64)
    have h2 : 2 ∣ 2 ^ 64 := by decide
    omega
  have hal_tgt : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1 := by
    have hb : (s.pc + imm.signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, htgt_m2]; rfl
    exact congrArg BitVec.ofBool hb
  have hret := retire_branch m s hagree hboard 4 inst
    (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64) (by
      have hbd := (hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)).bare
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd imm rs2 rs1 hal_tgt
      simpa [hinst] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc inst hdec hm', hb', ?_⟩
  by_cases hc : (s.reg rs1).toNat < (s.reg rs2).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

private theorem step_c_addi_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some i_c_addi_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_c_addi_5) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x36 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := 0x36) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := 0x36) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 0x36 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 0x36 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x0285#16 := by
    rw [hpc, readValue_code_2 s base 114 linkedByte 0x36 (by decide) hMem]; exact lh_36
  have hdec := dec_c_addi_5 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 5#5, .Regidx 5#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_c_addi_5 exp 5#5 (s.reg 5#5 + 1#64)
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 1#12 5#5 5#5 .ADDI
      dsimp only [exp]; simpa using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x0285#16 hread2 rvc_36 i_c_addi_5 hdec hm', hb', ?_⟩
  rw [cpuStep_c_addi_5]; exact hag'

private theorem step_beq_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x38) :
    ∃ m', stepScalar.run m = .ok (some i_beq_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_beq_5) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x38 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := 0x38) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 0x38 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 0x38 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hWin hImgRead hPad114 hPad115 0x3a 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02028963#32 := by
    rw [hpc, readValue_code_4 s base 114 linkedByte 0x38 (by decide) hMem]; exact lw_38
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 linkedByte 0x38 (by decide) hMem]; exact not_rvc_38
  have hdec := dec_beq_5 m hboard
  have himm : ((50#13 : BitVec 13).signExtend 64) = 50#64 := by decide
  have himm2 : ((50#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_beq_5 (decide (s.reg 5#5 = s.reg 0#5)) (s.pc + 50#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 5#5 0#5 50#13 himm2 hpc_m2
    simpa [i_beq_5, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02028963#32 hread4 hnotrvc i_beq_5 hdec hm', hb', ?_⟩
  rw [cpuStep_beq_5]
  by_cases hc : s.reg 5#5 = s.reg 0#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

private theorem step_cli_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : lHalf off = hw16) (hrvc : isRVC hw16 = true)
    (imm6 : BitVec 6) (imm12 : BitVec 12) (v : Addr)
    (himm_eq : imm6.signExtend 12 = imm12) (hv : imm12.signExtend 64 = v)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 10#5 v) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hlh
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 inst exp 10#5 v
    (by rw [hinst]; simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend, himm_eq])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg imm12 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, hv] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4 hw16 hread2 hrvc inst hdec hm', hb', hag'⟩

private theorem step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hlh : lHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_jr) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, readValue_code_2 s base 114 linkedByte off (by omega) hMem]; exact hlh
  have hdec := dec_jr m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported i_jr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hlink := lookup_setNextPC m (cpuAdvance s 2).pc
    exact run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5 (cpuAdvance s 2).pc hlink hra
  obtain ⟨m', hm', hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i_jr exp (s.reg 1#5) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 rvc_6c i_jr hdec hm', hb', ?_⟩
  rw [cpuStep_jr]; exact hag'

/-! ## Phase Lemmas (`slotTime`, `withDisp`, `ret`) -/

private theorem slotTime_exec
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off = 0 ∨ off = 0x3c)
    (sReg : Reg) (hsReg : sReg = if off = 0 then 11#5 else 5#5)
    (sVal : Nat) (hsVal : sVal < 2 ^ 64)
    (s0 : CPU) (m0 : SailMachine)
    (ent : spec.entry m a)
    (adm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hplaced : Placed e.base s0)
    (hImgRead : ∀ q, Within e.base.toNat 114 q → e.canRead q 1 = true)
    (hPad114 : e.canRead (e.base + 114#64) 1 = true)
    (hPad115 : e.canRead (e.base + 115#64) 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 off)
    (hmem0 : s0.mem = e.cpu.mem)
    (ha0 : s0.reg 10#5 = addr a.store)
    (hsr : s0.reg sReg = BitVec.ofNat 64 sVal)
    (ha1 : s0.reg 11#5 = addr a.slot)
    (ha2 : s0.reg 12#5 = addr a.slot_range)
    (ha3 : s0.reg 13#5 = addr a.current_time_ms)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    let dur := slotDurationMs m a
    let gen := genesisTimeMs m a
    ∃ mOut sOut seg,
      sOut.pc = e.base + BitVec.ofNat 64 (off + 28) ∧
      sOut.mem = e.cpu.mem ∧
      sOut.reg 10#5 = addr a.store ∧
      sOut.reg 11#5 = addr a.slot ∧
      sOut.reg 12#5 = addr a.slot_range ∧
      sOut.reg 13#5 = addr a.current_time_ms ∧
      sOut.reg 14#5 = BitVec.ofNat 64 (satSlotTime m a sVal) ∧
      sOut.reg 2#5 = e.cpu.reg 2#5 ∧
      sOut.reg 1#5 = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sOut.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ seg, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      seg.flatMap Event.accesses =
        (if sVal * dur < 2 ^ 64 then
           [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
            ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]
         else
           [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩]) ∧
      seg.length = (if sVal * dur < 2 ^ 64 then if sVal * dur + gen < 2 ^ 64 then 7 else 8 else 5) ∧
      ScalarBoard mOut ∧
      StateAgrees e.canRead mOut sOut ∧
      (∀ ms ss evs, SailWalk e.canRead mOut sOut ms ss evs →
        SailWalk e.canRead m0 s0 ms ss (seg ++ evs)) := by
  intro dur gen
  have hWin := hplaced.1
  have hfit : Fits a.store STORE_FIXED := ent.2.1
  have hfit_nat : a.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hal_store : a.store % 8 = 0 := ent.1
  have hdur_lt : dur < 2 ^ 64 := slotDurationMs_lt m a
  have hgen_lt : gen < 2 ^ 64 := genesisTimeMs_lt m a
  have hdur_off : STORE_SLOT_DURATION_MS = 416 := rfl
  have hgen_off : STORE_GENESIS_TIME_MS = 16 := rfl
  have hsf : STORE_FIXED = 2224 := rfl
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by unfold Fits; omega
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by unfold Fits; omega
  have hdur_al : (a.store + STORE_SLOT_DURATION_MS) % 8 = 0 := by omega
  have hgen_al : (a.store + STORE_GENESIS_TIME_MS) % 8 = 0 := by omega
  have hdur_perm : ∀ j < 8, e.canRead (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j) 1 = true :=
    field_perm (canReadFn := (e.canRead · 1)) ent adm.readPerm STORE_SLOT_DURATION_MS (by omega)
  have hgen_perm : ∀ j < 8, e.canRead (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j) 1 = true :=
    field_perm (canReadFn := (e.canRead · 1)) ent adm.readPerm STORE_GENESIS_TIME_MS (by omega)
  have hsReg_ne_1 : sReg ≠ 1#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_2 : sReg ≠ 2#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_10 : sReg ≠ 10#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_14 : sReg ≠ 14#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_16 : sReg ≠ 16#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_17 : sReg ≠ 17#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hpres_ne : ∀ r ∈ lp64dPreservedRegs, ∀ d : Nat, d ∈ [14, 16, 17] → BitVec.ofNat 5 r ≠ BitVec.ofNat 5 d := by
    decide
  have hadd_dur : s0.reg 10#5 + (416#12 : BitVec 12).signExtend 64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    rw [ha0, show (416#12 : BitVec 12).signExtend 64 = 416#64 from by decide, hdur_off]
    exact addr_add_nat a.store 416 (by omega)
  have hadd_dur' : s0.reg 10#5 + 416#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [show (416#12 : BitVec 12).signExtend 64 = 416#64 from by decide] using hadd_dur
  have hread_dur : read64Mem s0.mem (addr (a.store + STORE_SLOT_DURATION_MS)) = BitVec.ofNat 64 dur := by
    have hmem : ∀ p, s0.mem p = m p := fun p => by rw [hmem0]; exact adm.memory p
    rw [show read64Mem s0.mem (addr (a.store + STORE_SLOT_DURATION_MS)) =
        read64Mem m (addr (a.store + STORE_SLOT_DURATION_MS)) from by congr 1; funext p; exact hmem p]
    exact read64Mem_eq_ofNat_u64At m _ hdur_fit
  -- Step 0: ld a6, 416(a0)
  have hld_w : lWord off = 0x1a053803#32 := by rcases hoff with rfl | rfl; exact lw_00; exact lw_3c
  have hld_nrvc : isRVC (lHalf off) = false := by rcases hoff with rfl | rfl; exact not_rvc_00; exact not_rvc_3c
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_ld_field m0 s0 e.base off (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x1a053803#32 hld_w hld_nrvc 416#12 i_ld_dur rfl
    (dec_ld_dur m0 hboard0) (a.store + STORE_SLOT_DURATION_MS) hdur_fit hdur_al hadd_dur
    hagree0 hboard0 hplaced hImgRead hPad114 hPad115 hrw hpc0 hdur_perm
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 i_ld_dur := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 16#5 (read64Mem s0.mem (addr (a.store + STORE_SLOT_DURATION_MS))) := by
    rw [hs1, cpuStep_ld_dur, hadd_dur']
  have hag1' : StateAgrees e.canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_pl : Placed e.base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_sr : s1.reg sReg = BitVec.ofNat 64 sVal := by
    rw [hs1_def, cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide) hsReg_ne_16, cpuAdvance_reg, hsr]
  have hs1_a1 : s1.reg 11#5 = addr a.slot := by rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = addr a.slot_range := by rw [hs1_def, cpuPut_reg]; simp [ha2]
  have hs1_a3 : s1.reg 13#5 = addr a.current_time_ms := by rw [hs1_def, cpuPut_reg]; simp [ha3]
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 dur := by
    rw [hs1_def, cpuPut_reg]; simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hread_dur]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuPut_reg]; simp [hsp]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuPut_reg]; simp [hra]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
      (hpres_ne r hr 16 (by simp)), cpuAdvance_reg, hpres r hr]
  -- Step 1: mulhu a7, sReg, a6
  let inst_mh := if off = 0 then i_mulhu_11 else i_mulhu_5
  have hmh_w : lWord (off + 4) = if off = 0 then 0x0305b8b3#32 else 0x0302b8b3#32 := by
    rcases hoff with rfl | rfl; exact lw_04; exact lw_40
  have hmh_nrvc : isRVC (lHalf (off + 4)) = false := by
    rcases hoff with rfl | rfl; exact not_rvc_04; exact not_rvc_40
  have hmh_inst : inst_mh = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx sReg, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) := by
    rcases hoff with rfl | rfl <;> simp [inst_mh, hsReg]
  have hmh_dec : (ext_decode (if off = 0 then 0x0305b8b3#32 else 0x0302b8b3#32)).run m1 = .ok inst_mh m1 := by
    rcases hoff with rfl | rfl; exact dec_mulhu_11 m1 hb1; exact dec_mulhu_5 m1 hb1
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_mulhu m1 s1 e.base (off + 4) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) _ hmh_w hmh_nrvc sReg inst_mh hmh_inst hmh_dec
    hag1' hb1 hs1_pl hImgRead hPad114 hPad115 hpc1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 inst_mh := ⟨_, rfl⟩
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 17#5 (BitVec.ofNat 64 (((s1.reg sReg).toNat * (s1.reg 16#5).toNat) / 2 ^ 64)) := by
    rcases hoff with rfl | rfl
    · rw [hs2]; simp [inst_mh, hsReg, cpuStep_mulhu_11]
    · rw [hs2]; simp [inst_mh, hsReg, cpuStep_mulhu_5]
  have hag2' : StateAgrees e.canRead m2 s2 := by
    rw [hs2_def]; exact hag2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hpc1]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : Placed e.base s2 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs2_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_def, cpuPut_reg]; simp [hs1_a0]
  have hs2_sr : s2.reg sReg = BitVec.ofNat 64 sVal := by
    rw [hs2_def, cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide) hsReg_ne_17, cpuAdvance_reg, hs1_sr]
  have hs2_a1 : s2.reg 11#5 = addr a.slot := by rw [hs2_def, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = addr a.slot_range := by rw [hs2_def, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = addr a.current_time_ms := by rw [hs2_def, cpuPut_reg]; simp [hs1_a3]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 dur := by rw [hs2_def, cpuPut_reg]; simp [hs1_a6]
  have hs2_a7 : s2.reg 17#5 = BitVec.ofNat 64 ((sVal * dur) / 2 ^ 64) := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((17#5 : Reg) = 0) by decide, ↓reduceIte, hs1_sr, hs1_a6,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal, Nat.mod_eq_of_lt hdur_lt]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_sp]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_ra]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
      (hpres_ne r hr 17 (by simp)), cpuAdvance_reg, hs1_pres r hr]
  -- Step 2: mul a4, sReg, a6
  let inst_m := if off = 0 then i_mul_11 else i_mul_5
  have hm_w : lWord (off + 8) = if off = 0 then 0x03058733#32 else 0x03028733#32 := by
    rcases hoff with rfl | rfl; exact lw_08; exact lw_44
  have hm_nrvc : isRVC (lHalf (off + 8)) = false := by
    rcases hoff with rfl | rfl; exact not_rvc_08; exact not_rvc_44
  have hm_inst : inst_m = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx sReg, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) := by
    rcases hoff with rfl | rfl <;> simp [inst_m, hsReg]
  have hm_dec : (ext_decode (if off = 0 then 0x03058733#32 else 0x03028733#32)).run m2 = .ok inst_m m2 := by
    rcases hoff with rfl | rfl; exact dec_mul_11 m2 hb2; exact dec_mul_5 m2 hb2
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_mul m2 s2 e.base (off + 8) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) _ hm_w hm_nrvc sReg inst_m hm_inst hm_dec
    hag2' hb2 hs2_pl hImgRead hPad114 hPad115 hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 inst_m := ⟨_, rfl⟩
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 14#5 (BitVec.ofNat 64 (((s2.reg sReg).toNat * (s2.reg 16#5).toNat) % 2 ^ 64)) := by
    rcases hoff with rfl | rfl
    · rw [hs3]; simp [inst_m, hsReg, cpuStep_mul_11]
    · rw [hs3]; simp [inst_m, hsReg, cpuStep_mul_5]
  have hag3' : StateAgrees e.canRead m3 s3 := by rw [hs3_def]; exact hag3
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 (off + 12) := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hpc2]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_pl : Placed e.base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_def, cpuPut_reg]; simp [hs2_a0]
  have hs3_a1 : s3.reg 11#5 = addr a.slot := by rw [hs3_def, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = addr a.slot_range := by rw [hs3_def, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = addr a.current_time_ms := by rw [hs3_def, cpuPut_reg]; simp [hs2_a3]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 ((sVal * dur) % 2 ^ 64) := by
    rw [hs3_def, cpuPut_reg]
    simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs2_sr, hs2_a6,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal, Nat.mod_eq_of_lt hdur_lt]
  have hs3_a7 : s3.reg 17#5 = BitVec.ofNat 64 ((sVal * dur) / 2 ^ 64) := by rw [hs3_def, cpuPut_reg]; simp [hs2_a7]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_def, cpuPut_reg]; simp [hs2_sp]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_def, cpuPut_reg]; simp [hs2_ra]
  have hs3_r0 : s3.reg 0#5 = 0#64 := rfl
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
      (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs2_pres r hr]
  -- Step 3: bnez a7, +14
  have hbne_w : lWord (off + 12) = 0x00089763#32 := by rcases hoff with rfl | rfl; exact lw_0c; exact lw_48
  have hbne_nrvc : isRVC (lHalf (off + 12)) = false := by rcases hoff with rfl | rfl; exact not_rvc_0c; exact not_rvc_48
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_bne m3 s3 e.base (off + 12) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x00089763#32 hbne_w hbne_nrvc (dec_bne m3 hb3)
    hag3' hb3 hs3_pl hImgRead hPad114 hPad115 hpc3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 i_bne := ⟨_, rfl⟩
  have hag4' : StateAgrees e.canRead m4 s4 := hs4 ▸ hag4
  have hev0_acc : dataAccessesAt s0 i_ld_dur = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    simp [dataAccessesAt, hadd_dur']
  have hev1_acc : dataAccessesAt s1 inst_mh = [] := by
    rcases hoff with rfl | rfl <;> simp [inst_mh, dataAccessesAt]
  have hev2_acc : dataAccessesAt s2 inst_m = [] := by
    rcases hoff with rfl | rfl <;> simp [inst_m, dataAccessesAt]
  have hev3_acc : dataAccessesAt s3 i_bne = [] := rfl
  by_cases hmul : sVal * dur < 2 ^ 64
  · have ha7_0 : s3.reg 17#5 = 0#64 := by
      rw [hs3_a7]; exact (high_zero_iff sVal dur hsVal hdur_lt).mpr hmul
    have hnot_ne : ¬(s3.reg 17#5 ≠ s3.reg 0#5) := by rw [ha7_0, hs3_r0]; exact fun h => h rfl
    have hs4_eq : s4 = cpuAdvance s3 4 := by rw [hs4, cpuStep_bne]; simp only [hnot_ne, ↓reduceIte]
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 (off + 16) := by
      rw [hs4_eq, cpuAdvance_pc, hpc3]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuAdvance_mem, hs3_mem]
    have hs4_pl : Placed e.base s4 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs4_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_eq, cpuAdvance_reg, hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_eq, cpuAdvance_reg, hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_eq, cpuAdvance_reg, hs3_a2]
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_eq, cpuAdvance_reg, hs3_a3]
    have hs4_a4 : s4.reg 14#5 = BitVec.ofNat 64 (sVal * dur) := by
      rw [hs4_eq, cpuAdvance_reg, hs3_a4, Nat.mod_eq_of_lt hmul]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_sp]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_ra]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq, cpuAdvance_reg, hs3_pres r hr]
    -- Step 4: ld a6, 16(a0)
    have hadd_gen : s4.reg 10#5 + (16#12 : BitVec 12).signExtend 64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
      rw [hs4_a0, show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide, hgen_off]
      exact addr_add_nat a.store 16 (by omega)
    have hadd_gen' : s4.reg 10#5 + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
      simpa [show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide] using hadd_gen
    have hread_gen : read64Mem s4.mem (addr (a.store + STORE_GENESIS_TIME_MS)) = BitVec.ofNat 64 gen := by
      have hmem : ∀ p, s4.mem p = m p := fun p => by rw [hs4_mem]; exact adm.memory p
      rw [show read64Mem s4.mem (addr (a.store + STORE_GENESIS_TIME_MS)) =
          read64Mem m (addr (a.store + STORE_GENESIS_TIME_MS)) from by congr 1; funext p; exact hmem p]
      exact read64Mem_eq_ofNat_u64At m _ hgen_fit
    have hgen_w : lWord (off + 16) = 0x01053803#32 := by rcases hoff with rfl | rfl; exact lw_10; exact lw_4c
    have hgen_nrvc : isRVC (lHalf (off + 16)) = false := by rcases hoff with rfl | rfl; exact not_rvc_10; exact not_rvc_4c
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_ld_field m4 s4 e.base (off + 16) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x01053803#32 hgen_w hgen_nrvc 16#12 i_ld_gen rfl
      (dec_ld_gen m4 hb4) (a.store + STORE_GENESIS_TIME_MS) hgen_fit hgen_al hadd_gen
      hag4' hb4 hs4_pl hImgRead hPad114 hPad115 hrw hpc4 hgen_perm
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 i_ld_gen := ⟨_, rfl⟩
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (addr (a.store + STORE_GENESIS_TIME_MS))) := by
      rw [hs5, cpuStep_ld_gen, hadd_gen']
    have hag5' : StateAgrees e.canRead m5 s5 := hs5_def ▸ hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 (off + 20) := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : Placed e.base s5 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs5_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_a0]
    have hs5_a1 : s5.reg 11#5 = addr a.slot := by rw [hs5_def, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = addr a.slot_range := by rw [hs5_def, cpuPut_reg]; simp [hs4_a2]
    have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_a3]
    have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (sVal * dur) := by rw [hs5_def, cpuPut_reg]; simp [hs4_a4]
    have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 gen := by
      rw [hs5_def, cpuPut_reg]; simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hread_gen]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuPut_reg]; simp [hs4_sp]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuPut_reg]; simp [hs4_ra]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
        (hpres_ne r hr 16 (by simp)), cpuAdvance_reg, hs4_pres r hr]
    -- Step 5: c.add a4, a6
    have hcadd_h : lHalf (off + 20) = 0x9742#16 := by rcases hoff with rfl | rfl; exact lh_14; exact lh_50
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_c_add m5 s5 e.base (off + 20) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) hcadd_h hag5' hb5 hs5_pl hImgRead hPad114 hPad115 hpc5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 i_c_add := ⟨_, rfl⟩
    have hag6' : StateAgrees e.canRead m6 s6 := hs6 ▸ hag6
    have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 14#5 (s5.reg 14#5 + s5.reg 16#5) := by rw [hs6, cpuStep_c_add]
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 (off + 22) := by
      rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hpc5]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : Placed e.base s6 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs6_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
    have hs6_a1 : s6.reg 11#5 = addr a.slot := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
    have hs6_a2 : s6.reg 12#5 = addr a.slot_range := by rw [hs6_def, cpuPut_reg]; simp [hs5_a2]
    have hs6_a3 : s6.reg 13#5 = addr a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_a3]
    have hs6_a4 : s6.reg 14#5 = BitVec.ofNat 64 (sVal * dur + gen) := by
      rw [hs6_def, cpuPut_reg]
      simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs5_a4, hs5_a6, ← BitVec.ofNat_add]
    have hs6_a6 : s6.reg 16#5 = BitVec.ofNat 64 gen := by rw [hs6_def, cpuPut_reg]; simp [hs5_a6]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_def, cpuPut_reg]; simp [hs5_sp]
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_def, cpuPut_reg]; simp [hs5_ra]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
        (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs5_pres r hr]
    -- Step 6: bgeu a4, a6, +6
    have hbge_w : lWord (off + 22) = 0x01077363#32 := by rcases hoff with rfl | rfl; exact lw_16; exact lw_52
    have hbge_nrvc : isRVC (lHalf (off + 22)) = false := by rcases hoff with rfl | rfl; exact not_rvc_16; exact not_rvc_52
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_bgeu m6 s6 e.base (off + 22) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x01077363#32 hbge_w hbge_nrvc 14#5 i_bgeu_14 rfl
      (dec_bgeu_14 m6 hb6) hag6' hb6 hs6_pl hImgRead hPad114 hPad115 hpc6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 i_bgeu_14 := ⟨_, rfl⟩
    have hag7' : StateAgrees e.canRead m7 s7 := by rw [hs7, cpuStep_bgeu_14]; exact hag7
    have hev4_acc : dataAccessesAt s4 i_ld_gen = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      simp [dataAccessesAt, hadd_gen']
    have hev5_acc : dataAccessesAt s5 i_c_add = [] := rfl
    have hev6_acc : dataAccessesAt s6 i_bgeu_14 = [] := rfl
    by_cases hadd : sVal * dur + gen < 2 ^ 64
    · have hge : (s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat := by
        rw [hs6_a6, hs6_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hgen_lt, Nat.mod_eq_of_lt hadd]; omega
      have hs7_eq : s7 = { s6 with pc := s6.pc + 6#64 } := by rw [hs7, cpuStep_bgeu_14]; simp only [hge, ↓reduceIte]
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 (off + 28) := by
        rw [hs7_eq, hpc6]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, hs6_mem]
      have hsat : satSlotTime m a sVal = sVal * dur + gen := by unfold satSlotTime; dsimp only [dur, gen] at *; omega
      let seg : List Event :=
        [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i_ld_dur, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst_mh, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst_m, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bne, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld_gen, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_c_add, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_bgeu_14, none⟩]
      refine ⟨m7, s7, seg, hpc7, hs7_mem, by rw [hs7_eq]; exact hs6_a0, by rw [hs7_eq]; exact hs6_a1,
        by rw [hs7_eq]; exact hs6_a2, by rw [hs7_eq]; exact hs6_a3,
        by rw [hs7_eq]; change s6.reg 14#5 = _; rw [hs6_a4, hsat], by rw [hs7_eq]; exact hs6_sp, by rw [hs7_eq]; exact hs6_ra,
        fun r hr => by rw [hs7_eq]; exact hs6_pres r hr,
        fun ev hev => by
          simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp],
        by simp [seg, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hmul],
        by simp [seg, hmul, hadd], hb7, hag7', fun ms ss evs hwalk => ?_⟩
      simp only [seg, List.cons_append, List.nil_append]
      exact .step rfl hm1 hs1 hag1' (.step (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2'
        (.step (by rcases hoff with rfl | rfl <;> rfl) hm3 hs3 hag3'
        (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5 hag5' (.step rfl hm6 hs6 hag6'
        (.step rfl hm7 hs7 hag7' hwalk))))))
    · have hlt_sum : ¬((s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat) := by
        rw [hs6_a6, hs6_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgen_lt]
        have heq_m : (sVal * dur + gen) % 2 ^ 64 = sVal * dur + gen - 2 ^ 64 := by omega
        rw [heq_m]; omega
      have hs7_eq : s7 = cpuAdvance s6 4 := by rw [hs7, cpuStep_bgeu_14]; simp only [hlt_sum, ↓reduceIte]
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 (off + 26) := by
        rw [hs7_eq, cpuAdvance_pc, hpc6]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
      have hs7_pl : Placed e.base s7 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs7_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
      have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_eq, cpuAdvance_reg, hs6_a0]
      have hs7_a1 : s7.reg 11#5 = addr a.slot := by rw [hs7_eq, cpuAdvance_reg, hs6_a1]
      have hs7_a2 : s7.reg 12#5 = addr a.slot_range := by rw [hs7_eq, cpuAdvance_reg, hs6_a2]
      have hs7_a3 : s7.reg 13#5 = addr a.current_time_ms := by rw [hs7_eq, cpuAdvance_reg, hs6_a3]
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuAdvance_reg, hs6_sp]
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuAdvance_reg, hs6_ra]
      have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs7_eq, cpuAdvance_reg, hs6_pres r hr]
      -- Step 7: c.li a4, -1
      have hcli_h : lHalf (off + 26) = 0x577d#16 := by rcases hoff with rfl | rfl; exact lh_1a; exact lh_56
      obtain ⟨m8, hm8, hb8, hag8⟩ := step_cli_neg1 m7 s7 e.base (off + 26) (by rcases hoff with rfl | rfl <;> decide)
        (by rcases hoff with rfl | rfl <;> decide) 0x577d#16 hcli_h rvc_1a 14#5 i_cli_14 rfl
        (dec_cli_14 m7 hb7) hag7' hb7 hs7_pl hImgRead hPad114 hPad115 hpc7
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 i_cli_14 := ⟨_, rfl⟩
      have hag8' : StateAgrees e.canRead m8 s8 := hs8 ▸ hag8
      have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by rw [hs8, cpuStep_cli_14]
      have hpc8 : s8.pc = e.base + BitVec.ofNat 64 (off + 28) := by
        rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hpc7]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hs7_mem]
      have hs8_a0 : s8.reg 10#5 = addr a.store := by rw [hs8_def, cpuPut_reg]; simp [hs7_a0]
      have hs8_a1 : s8.reg 11#5 = addr a.slot := by rw [hs8_def, cpuPut_reg]; simp [hs7_a1]
      have hs8_a2 : s8.reg 12#5 = addr a.slot_range := by rw [hs8_def, cpuPut_reg]; simp [hs7_a2]
      have hs8_a3 : s8.reg 13#5 = addr a.current_time_ms := by rw [hs8_def, cpuPut_reg]; simp [hs7_a3]
      have hs8_a4 : s8.reg 14#5 = BitVec.ofNat 64 (satSlotTime m a sVal) := by
        have hsat : satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold satSlotTime; dsimp only [dur, gen] at *; omega
        rw [hs8_def, cpuPut_reg, hsat]; rfl
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8_def, cpuPut_reg]; simp [hs7_sp]
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_def, cpuPut_reg]; simp [hs7_ra]
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs8_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
          (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs7_pres r hr]
      have hev7_acc : dataAccessesAt s7 i_cli_14 = [] := rfl
      let seg : List Event :=
        [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i_ld_dur, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst_mh, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst_m, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bne, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld_gen, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_c_add, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_bgeu_14, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_cli_14, none⟩]
      refine ⟨m8, s8, seg, hpc8, hs8_mem, hs8_a0, hs8_a1, hs8_a2, hs8_a3, hs8_a4, hs8_sp, hs8_ra, hs8_pres,
        fun ev hev => by
          simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp],
        by simp [seg, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hev7_acc, hmul],
        by simp [seg, hmul, hadd], hb8, hag8', fun ms ss evs hwalk => ?_⟩
      simp only [seg, List.cons_append, List.nil_append]
      exact .step rfl hm1 hs1 hag1' (.step (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2'
        (.step (by rcases hoff with rfl | rfl <;> rfl) hm3 hs3 hag3'
        (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5 hag5' (.step rfl hm6 hs6 hag6'
        (.step rfl hm7 hs7 hag7' (.step rfl hm8 hs8 hag8' hwalk)))))))
  · have ha7_nz : s3.reg 17#5 ≠ s3.reg 0#5 := by
      rw [hs3_a7, hs3_r0]; intro heq; exact hmul ((high_zero_iff sVal dur hsVal hdur_lt).mp heq)
    have hs4_eq : s4 = { s3 with pc := s3.pc + 14#64 } := by rw [hs4, cpuStep_bne]; split; exact rfl; contradiction
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 (off + 26) := by
      rw [hs4_eq, hpc3]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, hs3_mem]
    have hs4_pl : Placed e.base s4 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs4_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_eq]; exact hs3_a0
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_eq]; exact hs3_a1
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_eq]; exact hs3_a2
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_eq]; exact hs3_a3
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq]; exact hs3_sp
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq]; exact hs3_ra
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq]; exact hs3_pres r hr
    -- Step 4 (overflow): c.li a4, -1
    have hcli_h : lHalf (off + 26) = 0x577d#16 := by rcases hoff with rfl | rfl; exact lh_1a; exact lh_56
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_cli_neg1 m4 s4 e.base (off + 26) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x577d#16 hcli_h rvc_1a 14#5 i_cli_14 rfl
      (dec_cli_14 m4 hb4) hag4' hb4 hs4_pl hImgRead hPad114 hPad115 hpc4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 i_cli_14 := ⟨_, rfl⟩
    have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by rw [hs5, cpuStep_cli_14]
    have hag5' : StateAgrees e.canRead m5 s5 := hs5_def ▸ hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 (off + 28) := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_a0]
    have hs5_a1 : s5.reg 11#5 = addr a.slot := by rw [hs5_def, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = addr a.slot_range := by rw [hs5_def, cpuPut_reg]; simp [hs4_a2]
    have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_a3]
    have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (satSlotTime m a sVal) := by
      have hsat : satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold satSlotTime; dsimp only [dur, gen] at *; omega
      rw [hs5_def, cpuPut_reg, hsat]; rfl
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuPut_reg]; simp [hs4_sp]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuPut_reg]; simp [hs4_ra]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
        (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs4_pres r hr]
    have hev4_acc : dataAccessesAt s4 i_cli_14 = [] := rfl
    let seg : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i_ld_dur, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst_mh, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst_m, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bne, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_cli_14, none⟩]
    refine ⟨m5, s5, seg, hpc5, hs5_mem, hs5_a0, hs5_a1, hs5_a2, hs5_a3, hs5_a4, hs5_sp, hs5_ra, hs5_pres,
      fun ev hev => by
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl <;>
          simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp],
      by simp [seg, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hmul],
      by simp [seg, hmul], hb5, hag5', fun ms ss evs hwalk => ?_⟩
    simp only [seg, List.cons_append, List.nil_append]
    exact .step rfl hm1 hs1 hag1' (.step (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2'
      (.step (by rcases hoff with rfl | rfl <;> rfl) hm3 hs3 hag3'
      (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5 hag5' hwalk))))

private theorem withDisp_exec
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off = 0x1c ∨ off = 0x58)
    (srcReg : Reg) (hsrcReg : srcReg = if off = 0x1c then 13#5 else 14#5)
    (srcVal : Nat) (hsrcVal : srcVal < 2 ^ 64)
    (s0 : CPU) (m0 : SailMachine)
    (ent : spec.entry m a)
    (adm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hplaced : Placed e.base s0)
    (hImgRead : ∀ q, Within e.base.toNat 114 q → e.canRead q 1 = true)
    (hPad114 : e.canRead (e.base + 114#64) 1 = true)
    (hPad115 : e.canRead (e.base + 115#64) 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 off)
    (hmem0 : s0.mem = e.cpu.mem)
    (ha0 : s0.reg 10#5 = addr a.store)
    (ha1 : s0.reg 11#5 = addr a.slot)
    (ha2 : s0.reg 12#5 = addr a.slot_range)
    (ha3 : s0.reg 13#5 = addr a.current_time_ms)
    (hsrc : s0.reg srcReg = BitVec.ofNat 64 srcVal)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    let disp := disparity m a
    ∃ mOut sOut seg,
      sOut.pc = e.base + BitVec.ofNat 64 (off + 14) ∧
      sOut.mem = e.cpu.mem ∧
      sOut.reg 10#5 = addr a.store ∧
      sOut.reg 11#5 = addr a.slot ∧
      sOut.reg 12#5 = addr a.slot_range ∧
      sOut.reg 13#5 = addr a.current_time_ms ∧
      sOut.reg srcReg = BitVec.ofNat 64 srcVal ∧
      sOut.reg 14#5 = s0.reg 14#5 ∧
      sOut.reg 15#5 = BitVec.ofNat 64 (satWithDisp srcVal disp) ∧
      sOut.reg 2#5 = e.cpu.reg 2#5 ∧
      sOut.reg 1#5 = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sOut.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ seg, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      seg.flatMap Event.accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      seg.length = (if srcVal + disp < 2 ^ 64 then 3 else 4) ∧
      ScalarBoard mOut ∧
      StateAgrees e.canRead mOut sOut ∧
      (∀ ms ss evs, SailWalk e.canRead mOut sOut ms ss evs →
        SailWalk e.canRead m0 s0 ms ss (seg ++ evs)) := by
  intro disp
  have hWin := hplaced.1
  have hfit : Fits a.store STORE_FIXED := ent.2.1
  have hfit_nat : a.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hal_store : a.store % 8 = 0 := ent.1
  have hdisp_lt : disp < 2 ^ 64 := disparity_lt m a
  have hdisp_off : STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY = 640 := rfl
  have hsf : STORE_FIXED = 2224 := rfl
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by unfold Fits; omega
  have hdisp_al : (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) % 8 = 0 := by omega
  have hdisp_perm : ∀ j < 8, e.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j) 1 = true :=
    field_perm (canReadFn := (e.canRead · 1)) ent adm.readPerm STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY (by omega)
  have hsrc_ne_15 : srcReg ≠ 15#5 := by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide
  have hsrc_ne_16 : srcReg ≠ 16#5 := by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide
  have hpres_ne : ∀ r ∈ lp64dPreservedRegs, ∀ d : Nat, d ∈ [15, 16] → BitVec.ofNat 5 r ≠ BitVec.ofNat 5 d := by
    decide
  have hadd_disp : s0.reg 10#5 + (640#12 : BitVec 12).signExtend 64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    rw [ha0, show (640#12 : BitVec 12).signExtend 64 = 640#64 from by decide, hdisp_off]
    exact addr_add_nat a.store 640 (by omega)
  have hadd_disp' : s0.reg 10#5 + 640#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [show (640#12 : BitVec 12).signExtend 64 = 640#64 from by decide] using hadd_disp
  have hread_disp : read64Mem s0.mem (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) = BitVec.ofNat 64 disp := by
    have hmem : ∀ p, s0.mem p = m p := fun p => by rw [hmem0]; exact adm.memory p
    rw [show read64Mem s0.mem (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) =
        read64Mem m (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) from by congr 1; funext p; exact hmem p]
    exact read64Mem_eq_ofNat_u64At m _ hdisp_fit
  -- Step 0: ld a6, 640(a0)
  have hld_w : lWord off = 0x28053803#32 := by rcases hoff with rfl | rfl; exact lw_1c; exact lw_58
  have hld_nrvc : isRVC (lHalf off) = false := by rcases hoff with rfl | rfl; exact not_rvc_1c; exact not_rvc_58
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_ld_field m0 s0 e.base off (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x28053803#32 hld_w hld_nrvc 640#12 i_ld_disp rfl
    (dec_ld_disp m0 hboard0) (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) hdisp_fit hdisp_al hadd_disp
    hagree0 hboard0 hplaced hImgRead hPad114 hPad115 hrw hpc0 hdisp_perm
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 i_ld_disp := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 16#5 (read64Mem s0.mem (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))) := by
    rw [hs1, cpuStep_ld_disp, hadd_disp']
  have hag1' : StateAgrees e.canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_pl : Placed e.base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.slot := by rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = addr a.slot_range := by rw [hs1_def, cpuPut_reg]; simp [ha2]
  have hs1_a3 : s1.reg 13#5 = addr a.current_time_ms := by rw [hs1_def, cpuPut_reg]; simp [ha3]
  have hs1_src : s1.reg srcReg = BitVec.ofNat 64 srcVal := by
    rw [hs1_def, cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide) hsrc_ne_16, cpuAdvance_reg, hsrc]
  have hs1_a4 : s1.reg 14#5 = s0.reg 14#5 := by rw [hs1_def, cpuPut_reg]; simp
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 disp := by
    rw [hs1_def, cpuPut_reg]; simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hread_disp]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuPut_reg]; simp [hsp]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuPut_reg]; simp [hra]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
      (hpres_ne r hr 16 (by simp)), cpuAdvance_reg, hpres r hr]
  -- Step 1: add a5, srcReg, a6
  let inst_add := if off = 0x1c then i_add_15_13 else i_add_15_14
  have hadd_w : lWord (off + 4) = if off = 0x1c then 0x010687b3#32 else 0x010707b3#32 := by
    rcases hoff with rfl | rfl; exact lw_20; exact lw_5c
  have hadd_nrvc : isRVC (lHalf (off + 4)) = false := by
    rcases hoff with rfl | rfl; exact not_rvc_20; exact not_rvc_5c
  have hadd_inst : inst_add = .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx srcReg, .Regidx 15#5, .ADD)) := by
    rcases hoff with rfl | rfl <;> simp [inst_add, hsrcReg]
  have hadd_dec : (ext_decode (if off = 0x1c then 0x010687b3#32 else 0x010707b3#32)).run m1 = .ok inst_add m1 := by
    rcases hoff with rfl | rfl; exact dec_add_15_13 m1 hb1; exact dec_add_15_14 m1 hb1
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_add m1 s1 e.base (off + 4) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) _ hadd_w hadd_nrvc 16#5 srcReg 15#5 inst_add hadd_inst hadd_dec
    hag1' hb1 hs1_pl hImgRead hPad114 hPad115 hpc1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 inst_add := ⟨_, rfl⟩
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 15#5 (s1.reg srcReg + s1.reg 16#5) := by
    rcases hoff with rfl | rfl
    · rw [hs2]; simp [inst_add, hsrcReg, cpuStep_add_15_13]
    · rw [hs2]; simp [inst_add, hsrcReg, cpuStep_add_15_14]
  have hag2' : StateAgrees e.canRead m2 s2 := by rw [hs2_def]; exact hag2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hpc1]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : Placed e.base s2 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs2_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_def, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.slot := by rw [hs2_def, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = addr a.slot_range := by rw [hs2_def, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = addr a.current_time_ms := by rw [hs2_def, cpuPut_reg]; simp [hs1_a3]
  have hs2_src : s2.reg srcReg = BitVec.ofNat 64 srcVal := by
    rw [hs2_def, cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide) hsrc_ne_15, cpuAdvance_reg, hs1_src]
  have hs2_a4 : s2.reg 14#5 = s0.reg 14#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_a4]
  have hs2_a5 : s2.reg 15#5 = BitVec.ofNat 64 (srcVal + disp) := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((15#5 : Reg) = 0) by decide, ↓reduceIte, hs1_src, hs1_a6, ← BitVec.ofNat_add]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 disp := by rw [hs2_def, cpuPut_reg]; simp [hs1_a6]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_sp]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_ra]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
      (hpres_ne r hr 15 (by simp)), cpuAdvance_reg, hs1_pres r hr]
  -- Step 2: bgeu a5, a6, +6
  have hbge_w : lWord (off + 8) = 0x0107f363#32 := by rcases hoff with rfl | rfl; exact lw_24; exact lw_60
  have hbge_nrvc : isRVC (lHalf (off + 8)) = false := by rcases hoff with rfl | rfl; exact not_rvc_24; exact not_rvc_60
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_bgeu m2 s2 e.base (off + 8) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x0107f363#32 hbge_w hbge_nrvc 15#5 i_bgeu_15 rfl
    (dec_bgeu_15 m2 hb2) hag2' hb2 hs2_pl hImgRead hPad114 hPad115 hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 i_bgeu_15 := ⟨_, rfl⟩
  have hag3' : StateAgrees e.canRead m3 s3 := by rw [hs3, cpuStep_bgeu_15]; exact hag3
  have hev0_acc : dataAccessesAt s0 i_ld_disp = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    simp [dataAccessesAt, hadd_disp']
  have hev1_acc : dataAccessesAt s1 inst_add = [] := by
    rcases hoff with rfl | rfl <;> simp [inst_add, dataAccessesAt]
  have hev2_acc : dataAccessesAt s2 i_bgeu_15 = [] := rfl
  by_cases hno : srcVal + disp < 2 ^ 64
  · have hge : (s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat := by
      rw [hs2_a6, hs2_a5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdisp_lt, Nat.mod_eq_of_lt hno]; omega
    have hs3_eq : s3 = { s2 with pc := s2.pc + 6#64 } := by rw [hs3, cpuStep_bgeu_15]; simp only [hge, ↓reduceIte]
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 (off + 14) := by
      rw [hs3_eq, hpc2]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, hs2_mem]
    have hsat : satWithDisp srcVal disp = srcVal + disp := by unfold satWithDisp; omega
    let seg : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i_ld_disp, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst_add, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bgeu_15, none⟩]
    refine ⟨m3, s3, seg, hpc3, hs3_mem, by rw [hs3_eq]; exact hs2_a0, by rw [hs3_eq]; exact hs2_a1,
      by rw [hs3_eq]; exact hs2_a2, by rw [hs3_eq]; exact hs2_a3,
      by rw [hs3_eq]; exact hs2_src, by rw [hs3_eq]; exact hs2_a4, by rw [hs3_eq]; change s2.reg 15#5 = _; rw [hs2_a5, hsat],
      by rw [hs3_eq]; exact hs2_sp, by rw [hs3_eq]; exact hs2_ra,
      fun r hr => by rw [hs3_eq]; exact hs2_pres r hr,
      fun ev hev => by
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl <;> simp [hsp, hs1_sp, hs2_sp],
      by simp [seg, hev0_acc, hev1_acc, hev2_acc],
      by simp [seg, hno], hb3, hag3', fun ms ss evs hwalk => ?_⟩
    simp only [seg, List.cons_append, List.nil_append]
    exact .step rfl hm1 hs1 hag1' (.step (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2' (.step rfl hm3 hs3 hag3' hwalk))
  · have hlt : ¬((s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat) := by
      rw [hs2_a6, hs2_a5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
      have heq_m : (srcVal + disp) % 2 ^ 64 = srcVal + disp - 2 ^ 64 := by omega
      rw [heq_m]; omega
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3, cpuStep_bgeu_15]; simp only [hlt, ↓reduceIte]
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 (off + 12) := by
      rw [hs3_eq, cpuAdvance_pc, hpc2]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_pl : Placed e.base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuAdvance_reg, hs2_a0]
    have hs3_a1 : s3.reg 11#5 = addr a.slot := by rw [hs3_eq, cpuAdvance_reg, hs2_a1]
    have hs3_a2 : s3.reg 12#5 = addr a.slot_range := by rw [hs3_eq, cpuAdvance_reg, hs2_a2]
    have hs3_a3 : s3.reg 13#5 = addr a.current_time_ms := by rw [hs3_eq, cpuAdvance_reg, hs2_a3]
    have hs3_src : s3.reg srcReg = BitVec.ofNat 64 srcVal := by rw [hs3_eq, cpuAdvance_reg, hs2_src]
    have hs3_a4 : s3.reg 14#5 = s0.reg 14#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_a4]
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_sp]
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_ra]
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq, cpuAdvance_reg, hs2_pres r hr]
    -- Step 3: c.li a5, -1
    have hcli_h : lHalf (off + 12) = 0x57fd#16 := by rcases hoff with rfl | rfl; exact lh_28; exact lh_64
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_cli_neg1 m3 s3 e.base (off + 12) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x57fd#16 hcli_h rvc_28 15#5 i_cli_15 rfl
      (dec_cli_15 m3 hb3) hag3' hb3 hs3_pl hImgRead hPad114 hPad115 hpc3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 i_cli_15 := ⟨_, rfl⟩
    have hag4' : StateAgrees e.canRead m4 s4 := hs4 ▸ hag4
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 15#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by rw [hs4, cpuStep_cli_15]
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 (off + 14) := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hpc3]; exact pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_def, cpuPut_reg]; simp [hs3_a2]
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_def, cpuPut_reg]; simp [hs3_a3]
    have hs4_src : s4.reg srcReg = BitVec.ofNat 64 srcVal := by
      rw [hs4_def, cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide) hsrc_ne_15, cpuAdvance_reg, hs3_src]
    have hs4_a4 : s4.reg 14#5 = s0.reg 14#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_a4]
    have hs4_a5 : s4.reg 15#5 = BitVec.ofNat 64 (satWithDisp srcVal disp) := by
      have hsat : satWithDisp srcVal disp = 2 ^ 64 - 1 := by unfold satWithDisp; omega
      rw [hs4_def, cpuPut_reg, hsat]; rfl
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_sp]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_ra]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
        (hpres_ne r hr 15 (by simp)), cpuAdvance_reg, hs3_pres r hr]
    have hev3_acc : dataAccessesAt s3 i_cli_15 = [] := rfl
    let seg : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i_ld_disp, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst_add, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bgeu_15, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_cli_15, none⟩]
    refine ⟨m4, s4, seg, hpc4, hs4_mem, hs4_a0, hs4_a1, hs4_a2, hs4_a3, hs4_src, hs4_a4, hs4_a5, hs4_sp, hs4_ra, hs4_pres,
      fun ev hev => by
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl <;> simp [hsp, hs1_sp, hs2_sp, hs3_sp],
      by simp [seg, hev0_acc, hev1_acc, hev2_acc, hev3_acc],
      by simp [seg, hno], hb4, hag4', fun ms ss evs hwalk => ?_⟩
    simp only [seg, List.cons_append, List.nil_append]
    exact .step rfl hm1 hs1 hag1' (.step (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2' (.step rfl hm3 hs3 hag3'
      (.step rfl hm4 hs4 hag4' hwalk)))

private theorem ret_exec
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (retVal : BitVec 64) (offMov : Nat)
    (hw : retVal = 1#64 ∧ offMov = 0x6a ∨ retVal = 0#64 ∧ offMov = 0x6e)
    (s0 : CPU) (m0 : SailMachine)
    (adm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hplaced : Placed e.base s0)
    (hImgRead : ∀ q, Within e.base.toNat 114 q → e.canRead q 1 = true)
    (hPad114 : e.canRead (e.base + 114#64) 1 = true)
    (hPad115 : e.canRead (e.base + 115#64) 1 = true)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 offMov)
    (hmem0 : s0.mem = e.cpu.mem)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead m0 s0 mf sf evs ∧
      sf.mem = e.cpu.mem ∧
      (sf.reg 10#5).toNat = retVal.toNat ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  have hWin := hplaced.1
  let imm6 : BitVec 6 := if offMov = 0x6a then 1#6 else 0#6
  let imm12 : BitVec 12 := if offMov = 0x6a then 1#12 else 0#12
  let hw16 : BitVec 16 := if offMov = 0x6a then 0x4505#16 else 0x4501#16
  let inst_li := if offMov = 0x6a then i_cli_10_1 else i_cli_10_0
  have hlh : lHalf offMov = hw16 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact lh_6a; exact lh_6e
  have hrvc : isRVC hw16 = true := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact rvc_6a; exact rvc_6e
  have himm_eq : imm6.signExtend 12 = imm12 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hv : imm12.signExtend 64 = retVal := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hinst : inst_li = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)) := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hdec : (ext_decode_compressed hw16).run m0 = .ok inst_li m0 := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact dec_cli_10_1 m0 hboard0; exact dec_cli_10_0 m0 hboard0
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_cli_10 m0 s0 e.base offMov
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    hw16 hlh hrvc imm6 imm12 retVal himm_eq hv inst_li hinst hdec hagree0 hboard0 hplaced
    hImgRead hPad114 hPad115 hpc0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 inst_li := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 10#5 retVal := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hs1]; rfl
    · rw [hs1]; rfl
  have hag1' : StateAgrees e.canRead m1 s1 := by rw [hs1_def]; exact hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 (offMov + 2) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_add_off hWin (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_pl : Placed e.base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = retVal := by rw [hs1_def, cpuPut_reg]; rfl
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuPut_reg]; simp [hsp]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuPut_reg]; simp [hra]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact adm.raEven
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
      (lp64d_ne_10 r hr),
      cpuAdvance_reg, hpres r hr]
  -- Step: c.jr ra
  have hjr_h : lHalf (offMov + 2) = 0x8082#16 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact lh_6c; exact lh_70
  obtain ⟨mf, hm2, hb2, hag2⟩ := step_jr m1 s1 e.base (offMov + 2)
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    hjr_h hag1' hb1 hs1_pl hImgRead hPad114 hPad115 hpc1 hs1_ra_even
  obtain ⟨sf, hsf⟩ : ∃ sf, sf = cpuStep s1 i_jr := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead mf sf := hsf ▸ hag2
  have hsf_def : sf = { s1 with pc := s1.reg 1#5 } := by rw [hsf, cpuStep_jr]
  have hev1_acc : dataAccessesAt s0 inst_li = [] := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hev2_acc : dataAccessesAt s1 i_jr = [] := rfl
  let evs : List Event :=
    [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 inst_li, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_jr, none⟩]
  refine ⟨mf, sf, evs, ?_, by rw [hsf_def, hs1_mem], by rw [hsf_def]; change (s1.reg 10#5).toNat = _; rw [hs1_a0], ?_, ?_, rfl, ?_⟩
  · exact .step (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) hm1 hs1 hag1' (.last rfl hm2 hsf hag2')
  · refine ⟨by rw [hsf_def, hs1_ra]; rfl, ?_⟩
    intro r hr; rw [hsf_def]; exact hs1_pres r hr
  · simp [evs, hev1_acc, hev2_acc]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp [hsp, hs1_sp]

/-! ## Top-Level Evaluation, Equality, Public Trace, and Non-Vacuity -/

private theorem within_of_add {base off : Nat} (hoff : off + 8 ≤ 2224) (hfit : Fits (base + off) 8)
    {j : Nat} (hj : j < 8) :
    Within base 2224 (addr (base + off) + BitVec.ofNat 64 j) := by
  have hsum : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  have hbo : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
  have hj64 : j < 2 ^ 64 := by omega
  unfold Within
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbo, Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hsum]
  exact ⟨by omega, by omega⟩

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hwithin : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        unfold Within
        unfold Fits at hfit
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + off + k < 2 ^ 64)]
        omega
      have hb := hagree _ hwithin
      have htail := ih (k + 1) (by omega)
      rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
      rw [hb, htail]
  exact hstep 8 0 (by omega)

private theorem eval_fn
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ent : spec.entry m a) (adm : machine.admissible e m a) :
    let dur := slotDurationMs m a
    let gen := genesisTimeMs m a
    let disp := disparity m a
    ∃ f evs,
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      (project e f.cpu evs).status = expectedFlag m a ∧
      (∀ p, (project e f.cpu evs).after p = m p) ∧
      Returned e f ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      evs.flatMap Event.accesses =
        ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
         (if a.slot * dur < 2 ^ 64 then [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] else []) ++
         [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
         (if a.current_time_ms + disp < a.slot * dur + gen ∨
             2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
          else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
               (if (a.slot + a.slot_range + 1) * dur < 2 ^ 64 then [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] else []) ++
               [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) ∧
      evs.length =
        (if a.slot * dur < 2 ^ 64 then if a.slot * dur + gen < 2 ^ 64 then 7 else 8 else 5) +
        3 +
        (if a.current_time_ms + disp < a.slot * dur + gen then 3
         else if 2 ^ 64 ≤ a.slot + a.slot_range then 5
         else if 2 ^ 64 ≤ a.slot + a.slot_range + 1 then 7
         else 5 +
           (if (a.slot + a.slot_range + 1) * dur < 2 ^ 64 then
              if (a.slot + a.slot_range + 1) * dur + gen < 2 ^ 64 then 7 else 8
            else 5) +
           (if satSlotTime m a (a.slot + a.slot_range + 1) + disp < 2 ^ 64 then 3 else 4) + 3) := by
  intro dur gen disp
  obtain ⟨_, hfit, hslot_lt, hrange_lt, hcur_lt, hdur_pos, hclk_lt⟩ := id ent
  obtain ⟨v, _, htext, heoff, hboard_eq, hview_eq, hplaced_eq, himg_eq, hrw, hexec_eq⟩ := adm.1
  have hadm := adm.2
  have hboard : ScalarBoard e.sail := by change Board e.base e.sail; rw [← hboard_eq]; exact hadm.board
  have hview : StateAgrees e.canRead e.sail e.cpu := hview_eq ▸ hadm.view
  obtain ⟨hplaced, hPad114, hPad115⟩ : Placed e.base e.cpu ∧
      e.canRead (e.base + 114#64) 1 = true ∧ e.canRead (e.base + 115#64) 1 = true :=
    hplaced_eq ▸ hadm.placed
  have hWin := hplaced.1
  have hImgRead : ∀ q, Within e.base.toNat 114 q → e.canRead q 1 = true := himg_eq ▸ hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.store := by simpa [argsList, IsWithinSlotRange.argsList, addr] using hadm.argRegs 0 (by simp [argsList, IsWithinSlotRange.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.slot := by simpa [argsList, IsWithinSlotRange.argsList, addr] using hadm.argRegs 1 (by simp [argsList, IsWithinSlotRange.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.slot_range := by simpa [argsList, IsWithinSlotRange.argsList, addr] using hadm.argRegs 2 (by simp [argsList, IsWithinSlotRange.argsList])
  have ha3 : e.cpu.reg 13#5 = addr a.current_time_ms := by simpa [argsList, IsWithinSlotRange.argsList, addr] using hadm.argRegs 3 (by simp [argsList, IsWithinSlotRange.argsList])
  have hexp_eq : expectedFlag m a = if isWithinSlotRangeNat m a then 1 else 0 :=
    expectedFlag_eq m a hslot_lt hrange_lt hcur_lt
  -- Phase 1: slotTime(slot)
  obtain ⟨m1, s1, seg1, hpc1, hs1_mem, hs1_a0, hs1_a1, hs1_a2, hs1_a3, hs1_a4, hs1_sp, hs1_ra, hs1_pres,
    hev1, hacc1, hlen1, hb1, hag1, hlift1⟩ :=
    slotTime_exec e m a 0 (Or.inl rfl) 11#5 rfl a.slot hslot_lt e.cpu e.sail
      ent hadm hplaced hImgRead hPad114 hPad115 hrw hboard hview hpc0 rfl ha0 ha1 ha1 ha2 ha3 rfl rfl (fun _ _ => rfl)
  have hs1_pl : Placed e.base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem]; exact hplaced.2.2 i hi⟩
  -- Phase 2: withDisp(current_time_ms)
  obtain ⟨m2, s2, seg2, hpc2, hs2_mem, hs2_a0, hs2_a1, hs2_a2, hs2_a3, _, hs2_a4_eq, hs2_a5, hs2_sp, hs2_ra, hs2_pres,
    hev2, hacc2, hlen2, hb2, hag2, hlift2⟩ :=
    withDisp_exec e m a 0x1c (Or.inl rfl) 13#5 rfl a.current_time_ms hcur_lt s1 m1
      ent hadm hs1_pl hImgRead hPad114 hPad115 hrw hb1 hag1 hpc1 hs1_mem hs1_a0 hs1_a1 hs1_a2 hs1_a3 hs1_a3 hs1_sp hs1_ra hs1_pres
  have hs2_a4 : s2.reg 14#5 = BitVec.ofNat 64 (satSlotTime m a a.slot) := by rw [hs2_a4_eq, hs1_a4]
  have hs2_pl : Placed e.base s2 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs2_mem]; exact hplaced.2.2 i hi⟩
  have hclk64 : a.current_time_ms + disp < 2 ^ 64 := by omega
  have hclk64' : a.current_time_ms + disparity m a < 2 ^ 64 := hclk64
  have hlen2_3 : seg2.length = 3 := by rw [hlen2]; simp only [eq_true hclk64', ↓reduceIte]
  have hs2_a5_val : s2.reg 15#5 = BitVec.ofNat 64 (a.current_time_ms + disp) := by
    rw [hs2_a5, show satWithDisp a.current_time_ms disp = a.current_time_ms + disp by unfold satWithDisp; omega]
  -- Step 0x2a: bltu a5, a4, 0x6e (+68)
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_bltu m2 s2 e.base 0x2a (by decide) (by decide)
    0x04e7e263#32 lw_2a not_rvc_2a 68#13 14#5 15#5 i_bltu_15_14 rfl (by decide)
    (dec_bltu_15_14 m2 hb2) hag2 hb2 hs2_pl hImgRead hPad114 hPad115 hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 i_bltu_15_14 := ⟨_, rfl⟩
  have hag3' : StateAgrees e.canRead m3 s3 := by rw [hs3, cpuStep_bltu_15_14]; exact hag3
  have hev2a_acc : dataAccessesAt s2 i_bltu_15_14 = [] := rfl
  have hcmp1_iff : (s2.reg 15#5).toNat < (s2.reg 14#5).toNat ↔ a.current_time_ms + disp < a.slot * dur + gen := by
    rw [hs2_a5_val, hs2_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hclk64, Nat.mod_eq_of_lt (satSlotTime_lt m a a.slot)]
    dsimp only [dur, gen]; unfold satSlotTime
    omega
  by_cases hfut : a.current_time_ms + disp < a.slot * dur + gen
  · have hlt : (s2.reg 15#5).toNat < (s2.reg 14#5).toNat := hcmp1_iff.mpr hfut
    have hs3_eq : s3 = { s2 with pc := s2.pc + 68#64 } := by rw [hs3, cpuStep_bltu_15_14]; simp only [hlt, ↓reduceIte]
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 0x6e := by
      rw [hs3_eq, hpc2]; exact pc_add_off hWin (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, hs2_mem]
    have hs3_pl : Placed e.base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem]; exact hplaced.2.2 i hi⟩
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq]; exact hs2_sp
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq]; exact hs2_ra
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq]; exact hs2_pres r hr
    obtain ⟨mf, sf, evsR, hwalkR, hmemR, ha0R, hretR, haccR, hlenR, hevR⟩ :=
      ret_exec e m a 0#64 0x6e (Or.inr ⟨rfl, rfl⟩) s3 m3 hadm hs3_pl hImgRead hPad114 hPad115 hb3 hag3'
        hpc3 hs3_mem hs3_sp hs3_ra hs3_pres
    let ev2a : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bltu_15_14, none⟩
    let evs := seg1 ++ seg2 ++ [ev2a] ++ evsR
    have hwalk : SailWalk e.canRead e.sail e.cpu mf sf evs := by
      rw [show evs = seg1 ++ (seg2 ++ (ev2a :: evsR)) by simp [evs, List.append_assoc]]
      exact hlift1 _ _ _ (hlift2 _ _ _ (.step rfl hm3 hs3 hag3' hwalkR))
    have hfut' : a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a := hfut
    have hexp0 : expectedFlag m a = 0 := by
      rw [hexp_eq]
      have hnw : isWithinSlotRangeNat m a = false := by
        unfold isWithinSlotRangeNat; simp only [decide_eq_false_iff_not]; omega
      rw [hnw]; rfl
    refine ⟨⟨mf, sf⟩, evs, ?_, ?_, ?_, hretR, ?_, ?_, ?_⟩
    · rw [hexec_eq]; exact hwalk
    · simp [project, ha0R, hexp0]
    · intro p; dsimp only [project]; rw [hmemR]; exact hadm.memory p
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with ((hev | hev) | rfl) | hev
      · exact hev1 ev hev
      · exact hev2 ev hev
      · simp [ev2a, hs2_sp]
      · exact hevR ev hev
    · dsimp only [dur, gen, disp]
      simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ev2a, hev2a_acc, hacc1, hacc2, haccR, eq_true (Or.inl hfut'), ↓reduceIte]
      split <;> simp
    · dsimp only [dur, gen, disp]
      simp [evs, hlen1, hlen2_3, hlenR, hfut']
  · have hnlt : ¬((s2.reg 15#5).toNat < (s2.reg 14#5).toNat) := fun h => hfut (hcmp1_iff.mp h)
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3, cpuStep_bltu_15_14]; simp only [hnlt, ↓reduceIte]
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 0x2e := by
      rw [hs3_eq, cpuAdvance_pc, hpc2]; exact pc_add_off hWin (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_pl : Placed e.base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem]; exact hplaced.2.2 i hi⟩
    have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuAdvance_reg, hs2_a0]
    have hs3_a1 : s3.reg 11#5 = addr a.slot := by rw [hs3_eq, cpuAdvance_reg, hs2_a1]
    have hs3_a2 : s3.reg 12#5 = addr a.slot_range := by rw [hs3_eq, cpuAdvance_reg, hs2_a2]
    have hs3_a3 : s3.reg 13#5 = addr a.current_time_ms := by rw [hs3_eq, cpuAdvance_reg, hs2_a3]
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_sp]
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_ra]
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq, cpuAdvance_reg, hs2_pres r hr]
    -- Step 0x2e: add t0, a1, a2
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_add m3 s3 e.base 0x2e (by decide) (by decide)
      0x00c582b3#32 lw_2e not_rvc_2e 12#5 11#5 5#5 i_add_5 rfl (dec_add_5 m3 hb3)
      hag3' hb3 hs3_pl hImgRead hPad114 hPad115 hpc3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 i_add_5 := ⟨_, rfl⟩
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 5#5 (s3.reg 11#5 + s3.reg 12#5) := by rw [hs4, cpuStep_add_5]
    have hag4' : StateAgrees e.canRead m4 s4 := by rw [hs4_def]; exact hag4
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 0x32 := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hpc3]; exact pc_add_off hWin (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : Placed e.base s4 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs4_mem]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_def, cpuPut_reg]; simp [hs3_a2]
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_def, cpuPut_reg]; simp [hs3_a3]
    have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range) := by
      rw [hs4_def, cpuPut_reg]
      simp only [show ¬((5#5 : Reg) = 0) by decide, ↓reduceIte, hs3_a1, hs3_a2, addr, ← BitVec.ofNat_add]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_sp]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_ra]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
        (lp64d_ne_5 r hr),
        cpuAdvance_reg, hs3_pres r hr]
    have hev2e_acc : dataAccessesAt s3 i_add_5 = [] := rfl
    -- Step 0x32: bltu t0, a1, 0x6a (+56)
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_bltu m4 s4 e.base 0x32 (by decide) (by decide)
      0x02b2ec63#32 lw_32 not_rvc_32 56#13 11#5 5#5 i_bltu_5_11 rfl (by decide)
      (dec_bltu_5_11 m4 hb4) hag4' hb4 hs4_pl hImgRead hPad114 hPad115 hpc4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 i_bltu_5_11 := ⟨_, rfl⟩
    have hag5' : StateAgrees e.canRead m5 s5 := by rw [hs5, cpuStep_bltu_5_11]; exact hag5
    have hev32_acc : dataAccessesAt s4 i_bltu_5_11 = [] := rfl
    by_cases hov_sr : 2 ^ 64 ≤ a.slot + a.slot_range
    · have hlt : (s4.reg 5#5).toNat < (s4.reg 11#5).toNat := by
        rw [hs4_t0, hs4_a1, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]
        have hmod : (a.slot + a.slot_range) % 2 ^ 64 = a.slot + a.slot_range - 2 ^ 64 := by omega
        rw [hmod]; omega
      have hs5_eq : s5 = { s4 with pc := s4.pc + 56#64 } := by rw [hs5, cpuStep_bltu_5_11]; simp only [hlt, ↓reduceIte]
      have hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x6a := by
        rw [hs5_eq, hpc4]; exact pc_add_off hWin (by decide)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, hs4_mem]
      have hs5_pl : Placed e.base s5 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs5_mem]; exact hplaced.2.2 i hi⟩
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq]; exact hs4_sp
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq]; exact hs4_ra
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs5_eq]; exact hs4_pres r hr
      obtain ⟨mf, sf, evsR, hwalkR, hmemR, ha0R, hretR, haccR, hlenR, hevR⟩ :=
        ret_exec e m a 1#64 0x6a (Or.inl ⟨rfl, rfl⟩) s5 m5 hadm hs5_pl hImgRead hPad114 hPad115 hb5 hag5'
          hpc5 hs5_mem hs5_sp hs5_ra hs5_pres
      let ev2a : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bltu_15_14, none⟩
      let ev2e : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_add_5, none⟩
      let ev32 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bltu_5_11, none⟩
      let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32] ++ evsR
      have hwalk : SailWalk e.canRead e.sail e.cpu mf sf evs := by
        rw [show evs = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: evsR)) by simp [evs, List.append_assoc]]
        exact hlift1 _ _ _ (hlift2 _ _ _ (.step rfl hm3 hs3 hag3' (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5 hag5' hwalkR))))
      have hfut' : ¬(a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a) := hfut
      have hexp1 : expectedFlag m a = 1 := by
        rw [hexp_eq]
        have hmul_ge : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hdur_pos)
        have hw : isWithinSlotRangeNat m a = true := by
          unfold isWithinSlotRangeNat; simp only [decide_eq_true_eq]; exact ⟨by dsimp only [dur, gen, disp] at hfut; omega, by omega⟩
        rw [hw]; rfl
      refine ⟨⟨mf, sf⟩, evs, ?_, ?_, ?_, hretR, ?_, ?_, ?_⟩
      · rw [hexec_eq]; exact hwalk
      · simp [project, ha0R, hexp1]
      · intro p; dsimp only [project]; rw [hmemR]; exact hadm.memory p
      · intro ev hev
        simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with ((hev | hev) | rfl | rfl | rfl) | hev
        · exact hev1 ev hev
        · exact hev2 ev hev
        · simp [ev2a, hs2_sp]
        · simp [ev2e, hs3_sp]
        · simp [ev32, hs4_sp]
        · exact hevR ev hev
      · dsimp only [dur, gen, disp]
        simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ev2a, ev2e, ev32, hev2a_acc, hev2e_acc, hev32_acc, hacc1, hacc2, haccR,
          eq_true (Or.inr (Or.inl hov_sr)), ↓reduceIte]
        split <;> simp
      · dsimp only [dur, gen, disp]
        simp [evs, hlen1, hlen2_3, hlenR, hfut', hov_sr]
    · have hn_sr : a.slot + a.slot_range < 2 ^ 64 := by omega
      have hnlt : ¬((s4.reg 5#5).toNat < (s4.reg 11#5).toNat) := by
        rw [hs4_t0, hs4_a1, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn_sr, Nat.mod_eq_of_lt hslot_lt]; omega
      have hs5_eq : s5 = cpuAdvance s4 4 := by rw [hs5, cpuStep_bltu_5_11]; simp only [hnlt, ↓reduceIte]
      have hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x36 := by
        rw [hs5_eq, cpuAdvance_pc, hpc4]; exact pc_add_off hWin (by decide)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuAdvance_mem, hs4_mem]
      have hs5_pl : Placed e.base s5 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs5_mem]; exact hplaced.2.2 i hi⟩
      have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_eq, cpuAdvance_reg, hs4_a0]
      have hs5_a1 : s5.reg 11#5 = addr a.slot := by rw [hs5_eq, cpuAdvance_reg, hs4_a1]
      have hs5_a2 : s5.reg 12#5 = addr a.slot_range := by rw [hs5_eq, cpuAdvance_reg, hs4_a2]
      have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_eq, cpuAdvance_reg, hs4_a3]
      have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range) := by rw [hs5_eq, cpuAdvance_reg, hs4_t0]
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuAdvance_reg, hs4_sp]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuAdvance_reg, hs4_ra]
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs5_eq, cpuAdvance_reg, hs4_pres r hr]
      -- Step 0x36: c.addi t0, 1
      obtain ⟨m6, hm6, hb6, hag6⟩ := step_c_addi_5 m5 s5 e.base hag5' hb5 hs5_pl hImgRead hPad114 hPad115 hpc5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 i_c_addi_5 := ⟨_, rfl⟩
      have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 5#5 (s5.reg 5#5 + 1#64) := by rw [hs6, cpuStep_c_addi_5]
      have hag6' : StateAgrees e.canRead m6 s6 := by rw [hs6_def]; exact hag6
      have hpc6 : s6.pc = e.base + BitVec.ofNat 64 0x38 := by
        rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hpc5]; exact pc_add_off hWin (by decide)
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
      have hs6_pl : Placed e.base s6 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs6_mem]; exact hplaced.2.2 i hi⟩
      have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
      have hs6_a1 : s6.reg 11#5 = addr a.slot := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
      have hs6_a2 : s6.reg 12#5 = addr a.slot_range := by rw [hs6_def, cpuPut_reg]; simp [hs5_a2]
      have hs6_a3 : s6.reg 13#5 = addr a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_a3]
      have hs6_t0 : s6.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by
        rw [hs6_def, cpuPut_reg]
        simp only [show ¬((5#5 : Reg) = 0) by decide, ↓reduceIte, hs5_t0,
          ← BitVec.ofNat_add]
      have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_def, cpuPut_reg]; simp [hs5_sp]
      have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_def, cpuPut_reg]; simp [hs5_ra]
      have hs6_r0 : s6.reg 0#5 = 0#64 := rfl
      have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs6_def, cpuPut_reg_ne _ (lp64d_ne_0 r hr)
          (lp64d_ne_5 r hr),
          cpuAdvance_reg, hs5_pres r hr]
      have hev36_acc : dataAccessesAt s5 i_c_addi_5 = [] := rfl
      -- Step 0x38: beqz t0, 0x6a (+50)
      obtain ⟨m7, hm7, hb7, hag7⟩ := step_beq_5 m6 s6 e.base hag6' hb6 hs6_pl hImgRead hPad114 hPad115 hpc6
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 i_beq_5 := ⟨_, rfl⟩
      have hag7' : StateAgrees e.canRead m7 s7 := by rw [hs7, cpuStep_beq_5]; exact hag7
      have hev38_acc : dataAccessesAt s6 i_beq_5 = [] := rfl
      by_cases hov_after : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · have heq0 : s6.reg 5#5 = s6.reg 0#5 := by
          have h264 : a.slot + a.slot_range + 1 = 2 ^ 64 := by omega
          rw [hs6_t0, hs6_r0, h264]; decide
        have hs7_eq : s7 = { s6 with pc := s6.pc + 50#64 } := by rw [hs7, cpuStep_beq_5]; simp only [heq0, ↓reduceIte]
        have hpc7 : s7.pc = e.base + BitVec.ofNat 64 0x6a := by
          rw [hs7_eq, hpc6]; exact pc_add_off hWin (by decide)
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, hs6_mem]
        have hs7_pl : Placed e.base s7 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs7_mem]; exact hplaced.2.2 i hi⟩
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq]; exact hs6_sp
        have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq]; exact hs6_ra
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs7_eq]; exact hs6_pres r hr
        obtain ⟨mf, sf, evsR, hwalkR, hmemR, ha0R, hretR, haccR, hlenR, hevR⟩ :=
          ret_exec e m a 1#64 0x6a (Or.inl ⟨rfl, rfl⟩) s7 m7 hadm hs7_pl hImgRead hPad114 hPad115 hb7 hag7'
            hpc7 hs7_mem hs7_sp hs7_ra hs7_pres
        let ev2a : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bltu_15_14, none⟩
        let ev2e : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_add_5, none⟩
        let ev32 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bltu_5_11, none⟩
        let ev36 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_c_addi_5, none⟩
        let ev38 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_beq_5, none⟩
        let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32, ev36, ev38] ++ evsR
        have hwalk : SailWalk e.canRead e.sail e.cpu mf sf evs := by
          rw [show evs = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: ev36 :: ev38 :: evsR)) by simp [evs, List.append_assoc]]
          exact hlift1 _ _ _ (hlift2 _ _ _ (.step rfl hm3 hs3 hag3' (.step rfl hm4 hs4 hag4'
            (.step rfl hm5 hs5 hag5' (.step rfl hm6 hs6 hag6' (.step rfl hm7 hs7 hag7' hwalkR))))))
        have hfut' : ¬(a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a) := hfut
        have hexp1 : expectedFlag m a = 1 := by
          rw [hexp_eq]
          have hmul_ge : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hdur_pos)
          have hw : isWithinSlotRangeNat m a = true := by
            unfold isWithinSlotRangeNat; simp only [decide_eq_true_eq]; exact ⟨by dsimp only [dur, gen, disp] at hfut; omega, by omega⟩
          rw [hw]; rfl
        refine ⟨⟨mf, sf⟩, evs, ?_, ?_, ?_, hretR, ?_, ?_, ?_⟩
        · rw [hexec_eq]; exact hwalk
        · simp [project, ha0R, hexp1]
        · intro p; dsimp only [project]; rw [hmemR]; exact hadm.memory p
        · intro ev hev
          simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with ((hev | hev) | rfl | rfl | rfl | rfl | rfl) | hev
          · exact hev1 ev hev
          · exact hev2 ev hev
          · simp [ev2a, hs2_sp]
          · simp [ev2e, hs3_sp]
          · simp [ev32, hs4_sp]
          · simp [ev36, hs5_sp]
          · simp [ev38, hs6_sp]
          · exact hevR ev hev
        · dsimp only [dur, gen, disp]
          simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ev2a, ev2e, ev32, ev36, ev38, hev2a_acc, hev2e_acc, hev32_acc, hev36_acc, hev38_acc,
            hacc1, hacc2, haccR, eq_true (Or.inr (Or.inr hov_after)), ↓reduceIte]
          split <;> simp
        · dsimp only [dur, gen, disp]
          simp [evs, hlen1, hlen2_3, hlenR, hfut', hov_sr, hov_after]
      · have hn_after : a.slot + a.slot_range + 1 < 2 ^ 64 := by omega
        have hne0 : s6.reg 5#5 ≠ s6.reg 0#5 := by
          intro heq
          have hval := congrArg BitVec.toNat heq
          rw [hs6_t0, hs6_r0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_after] at hval
          simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hval
          omega
        have hs7_eq : s7 = cpuAdvance s6 4 := by rw [hs7, cpuStep_beq_5]; simp only [hne0, ↓reduceIte]
        have hpc7 : s7.pc = e.base + BitVec.ofNat 64 0x3c := by
          rw [hs7_eq, cpuAdvance_pc, hpc6]; exact pc_add_off hWin (by decide)
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
        have hs7_pl : Placed e.base s7 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs7_mem]; exact hplaced.2.2 i hi⟩
        have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_eq, cpuAdvance_reg, hs6_a0]
        have hs7_a1 : s7.reg 11#5 = addr a.slot := by rw [hs7_eq, cpuAdvance_reg, hs6_a1]
        have hs7_a2 : s7.reg 12#5 = addr a.slot_range := by rw [hs7_eq, cpuAdvance_reg, hs6_a2]
        have hs7_a3 : s7.reg 13#5 = addr a.current_time_ms := by rw [hs7_eq, cpuAdvance_reg, hs6_a3]
        have hs7_t0 : s7.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by rw [hs7_eq, cpuAdvance_reg, hs6_t0]
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuAdvance_reg, hs6_sp]
        have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuAdvance_reg, hs6_ra]
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs7_eq, cpuAdvance_reg, hs6_pres r hr]
        -- Phase 4: slotTime(slot + slot_range + 1)
        obtain ⟨m8, s8, seg4, hpc8, hs8_mem, hs8_a0, hs8_a1, hs8_a2, hs8_a3, hs8_a4, hs8_sp, hs8_ra, hs8_pres,
          hev4, hacc4, hlen4, hb8, hag8, hlift4⟩ :=
          slotTime_exec e m a 0x3c (Or.inr rfl) 5#5 rfl (a.slot + a.slot_range + 1) hn_after s7 m7
            ent hadm hs7_pl hImgRead hPad114 hPad115 hrw hb7 hag7' hpc7 hs7_mem hs7_a0 hs7_t0 hs7_a1 hs7_a2 hs7_a3 hs7_sp hs7_ra hs7_pres
        have hs8_pl : Placed e.base s8 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs8_mem]; exact hplaced.2.2 i hi⟩
        -- Phase 5: withDisp(satSlotTime (slot + slot_range + 1))
        obtain ⟨m9, s9, seg5, hpc9, hs9_mem, hs9_a0, hs9_a1, hs9_a2, hs9_a3, _, _, hs9_a5, hs9_sp, hs9_ra, hs9_pres,
          hev5, hacc5, hlen5, hb9, hag9, hlift5⟩ :=
          withDisp_exec e m a 0x58 (Or.inr rfl) 14#5 rfl (satSlotTime m a (a.slot + a.slot_range + 1)) (satSlotTime_lt m a _)
            s8 m8 ent hadm hs8_pl hImgRead hPad114 hPad115 hrw hb8 hag8 hpc8 hs8_mem hs8_a0 hs8_a1 hs8_a2 hs8_a3 hs8_a4 hs8_sp hs8_ra hs8_pres
        have hs9_pl : Placed e.base s9 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs9_mem]; exact hplaced.2.2 i hi⟩
        -- Step 0x66: bltu a5, a3, 0x6e (+8)
        obtain ⟨m10, hm10, hb10, hag10⟩ := step_bltu m9 s9 e.base 0x66 (by decide) (by decide)
          0x00d7e463#32 lw_66 not_rvc_66 8#13 13#5 15#5 i_bltu_15_13 rfl (by decide)
          (dec_bltu_15_13 m9 hb9) hag9 hb9 hs9_pl hImgRead hPad114 hPad115 hpc9
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 i_bltu_15_13 := ⟨_, rfl⟩
        have hag10' : StateAgrees e.canRead m10 s10 := by rw [hs10, cpuStep_bltu_15_13]; exact hag10
        have hev66_acc : dataAccessesAt s9 i_bltu_15_13 = [] := rfl
        have hcmp2_iff : (s9.reg 15#5).toNat < (s9.reg 13#5).toNat ↔
            (a.slot + a.slot_range + 1) * dur + gen + disp < a.current_time_ms := by
          rw [hs9_a5, hs9_a3, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (satWithDisp_lt _ _), Nat.mod_eq_of_lt hcur_lt]
          dsimp only [dur, gen, disp]; unfold satWithDisp satSlotTime
          omega
        let ev2a : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bltu_15_14, none⟩
        let ev2e : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_add_5, none⟩
        let ev32 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_bltu_5_11, none⟩
        let ev36 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_c_addi_5, none⟩
        let ev38 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_beq_5, none⟩
        let ev66 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_bltu_15_13, none⟩
        by_cases hpast : (a.slot + a.slot_range + 1) * dur + gen + disp < a.current_time_ms
        · have hlt : (s9.reg 15#5).toNat < (s9.reg 13#5).toNat := hcmp2_iff.mpr hpast
          have hs10_eq : s10 = { s9 with pc := s9.pc + 8#64 } := by rw [hs10, cpuStep_bltu_15_13]; simp only [hlt, ↓reduceIte]
          have hpc10 : s10.pc = e.base + BitVec.ofNat 64 0x6e := by
            rw [hs10_eq, hpc9]; exact pc_add_off hWin (by decide)
          have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, hs9_mem]
          have hs10_pl : Placed e.base s10 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs10_mem]; exact hplaced.2.2 i hi⟩
          have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10_eq]; exact hs9_sp
          have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10_eq]; exact hs9_ra
          have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs10_eq]; exact hs9_pres r hr
          obtain ⟨mf, sf, evsR, hwalkR, hmemR, ha0R, hretR, haccR, hlenR, hevR⟩ :=
            ret_exec e m a 0#64 0x6e (Or.inr ⟨rfl, rfl⟩) s10 m10 hadm hs10_pl hImgRead hPad114 hPad115 hb10 hag10'
              hpc10 hs10_mem hs10_sp hs10_ra hs10_pres
          let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32, ev36, ev38] ++ seg4 ++ seg5 ++ [ev66] ++ evsR
          have hwalk : SailWalk e.canRead e.sail e.cpu mf sf evs := by
            rw [show evs = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: ev36 :: ev38 :: (seg4 ++ (seg5 ++ (ev66 :: evsR))))) by
              simp [evs, List.append_assoc]]
            exact hlift1 _ _ _ (hlift2 _ _ _ (.step rfl hm3 hs3 hag3' (.step rfl hm4 hs4 hag4'
              (.step rfl hm5 hs5 hag5' (.step rfl hm6 hs6 hag6' (.step rfl hm7 hs7 hag7'
                (hlift4 _ _ _ (hlift5 _ _ _ (.step rfl hm10 hs10 hag10' hwalkR)))))))))
          have hfut' : ¬(a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a) := hfut
          have hexp0 : expectedFlag m a = 0 := by
            rw [hexp_eq]
            have hw : isWithinSlotRangeNat m a = false := by
              unfold isWithinSlotRangeNat; simp only [decide_eq_false_iff_not]; dsimp only [dur, gen, disp] at hpast; omega
            rw [hw]; rfl
          refine ⟨⟨mf, sf⟩, evs, ?_, ?_, ?_, hretR, ?_, ?_, ?_⟩
          · rw [hexec_eq]; exact hwalk
          · simp [project, ha0R, hexp0]
          · intro p; dsimp only [project]; rw [hmemR]; exact hadm.memory p
          · intro ev hev
            simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (((((hev | hev) | rfl | rfl | rfl | rfl | rfl) | hev) | hev) | rfl) | hev
            · exact hev1 ev hev
            · exact hev2 ev hev
            · simp [ev2a, hs2_sp]
            · simp [ev2e, hs3_sp]
            · simp [ev32, hs4_sp]
            · simp [ev36, hs5_sp]
            · simp [ev38, hs6_sp]
            · exact hev4 ev hev
            · exact hev5 ev hev
            · simp [ev66, hs9_sp]
            · exact hevR ev hev
          · dsimp only [dur, gen, disp]
            have hnot : ¬(a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
                2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
              rintro (h | h | h)
              · exact hfut' h
              · exact hov_sr h
              · exact hov_after h
            simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              ev2a, ev2e, ev32, ev36, ev38, ev66, hev2a_acc, hev2e_acc, hev32_acc, hev36_acc, hev38_acc, hev66_acc,
              hacc1, hacc2, hacc4, hacc5, haccR, eq_false hnot, ↓reduceIte]
            by_cases hm1 : a.slot * slotDurationMs m a < 2 ^ 64 <;>
              by_cases hm2 : (a.slot + a.slot_range + 1) * slotDurationMs m a < 2 ^ 64 <;>
              simp [hm1, hm2]
          · dsimp only [dur, gen, disp]
            simp [evs, hlen1, hlen2_3, hlen4, hlen5, hlenR, hfut', hov_sr, hov_after]
            omega
        · have hnlt : ¬((s9.reg 15#5).toNat < (s9.reg 13#5).toNat) := fun h => hpast (hcmp2_iff.mp h)
          have hs10_eq : s10 = cpuAdvance s9 4 := by rw [hs10, cpuStep_bltu_15_13]; simp only [hnlt, ↓reduceIte]
          have hpc10 : s10.pc = e.base + BitVec.ofNat 64 0x6a := by
            rw [hs10_eq, cpuAdvance_pc, hpc9]; exact pc_add_off hWin (by decide)
          have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuAdvance_mem, hs9_mem]
          have hs10_pl : Placed e.base s10 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs10_mem]; exact hplaced.2.2 i hi⟩
          have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10_eq, cpuAdvance_reg, hs9_sp]
          have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10_eq, cpuAdvance_reg, hs9_ra]
          have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hs10_eq, cpuAdvance_reg, hs9_pres r hr]
          obtain ⟨mf, sf, evsR, hwalkR, hmemR, ha0R, hretR, haccR, hlenR, hevR⟩ :=
            ret_exec e m a 1#64 0x6a (Or.inl ⟨rfl, rfl⟩) s10 m10 hadm hs10_pl hImgRead hPad114 hPad115 hb10 hag10'
              hpc10 hs10_mem hs10_sp hs10_ra hs10_pres
          let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32, ev36, ev38] ++ seg4 ++ seg5 ++ [ev66] ++ evsR
          have hwalk : SailWalk e.canRead e.sail e.cpu mf sf evs := by
            rw [show evs = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: ev36 :: ev38 :: (seg4 ++ (seg5 ++ (ev66 :: evsR))))) by
              simp [evs, List.append_assoc]]
            exact hlift1 _ _ _ (hlift2 _ _ _ (.step rfl hm3 hs3 hag3' (.step rfl hm4 hs4 hag4'
              (.step rfl hm5 hs5 hag5' (.step rfl hm6 hs6 hag6' (.step rfl hm7 hs7 hag7'
                (hlift4 _ _ _ (hlift5 _ _ _ (.step rfl hm10 hs10 hag10' hwalkR)))))))))
          have hfut' : ¬(a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a) := hfut
          have hexp1 : expectedFlag m a = 1 := by
            rw [hexp_eq]
            have hw : isWithinSlotRangeNat m a = true := by
              unfold isWithinSlotRangeNat; simp only [decide_eq_true_eq]; dsimp only [dur, gen, disp] at hfut hpast; omega
            rw [hw]; rfl
          refine ⟨⟨mf, sf⟩, evs, ?_, ?_, ?_, hretR, ?_, ?_, ?_⟩
          · rw [hexec_eq]; exact hwalk
          · simp [project, ha0R, hexp1]
          · intro p; dsimp only [project]; rw [hmemR]; exact hadm.memory p
          · intro ev hev
            simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (((((hev | hev) | rfl | rfl | rfl | rfl | rfl) | hev) | hev) | rfl) | hev
            · exact hev1 ev hev
            · exact hev2 ev hev
            · simp [ev2a, hs2_sp]
            · simp [ev2e, hs3_sp]
            · simp [ev32, hs4_sp]
            · simp [ev36, hs5_sp]
            · simp [ev38, hs6_sp]
            · exact hev4 ev hev
            · exact hev5 ev hev
            · simp [ev66, hs9_sp]
            · exact hevR ev hev
          · dsimp only [dur, gen, disp]
            have hnot : ¬(a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
                2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
              rintro (h | h | h)
              · exact hfut' h
              · exact hov_sr h
              · exact hov_after h
            simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              ev2a, ev2e, ev32, ev36, ev38, ev66, hev2a_acc, hev2e_acc, hev32_acc, hev36_acc, hev38_acc, hev66_acc,
              hacc1, hacc2, hacc4, hacc5, haccR, eq_false hnot, ↓reduceIte]
            by_cases hm1 : a.slot * slotDurationMs m a < 2 ^ 64 <;>
              by_cases hm2 : (a.slot + a.slot_range + 1) * slotDurationMs m a < 2 ^ 64 <;>
              simp [hm1, hm2]
          · dsimp only [dur, gen, disp]
            simp [evs, hlen1, hlen2_3, hlen4, hlen5, hlenR, hfut', hov_sr, hov_after]
            omega

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m x ent adm
  obtain ⟨f, evs, hex, hstat, hafter, hret, hev, hacc, hlen⟩ := eval_fn e m x ent adm
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec_eq⟩ := adm.1
  have hfit : Fits x.store STORE_FIXED := ent.2.1
  have hfit_nat : x.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hdur_off : STORE_SLOT_DURATION_MS = 416 := rfl
  have hgen_off : STORE_GENESIS_TIME_MS = 16 := rfl
  have hdisp_off : STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY = 640 := rfl
  have hsf : STORE_FIXED = 2224 := rfl
  have hdur_fit : Fits (x.store + STORE_SLOT_DURATION_MS) 8 := by unfold Fits; omega
  have hgen_fit : Fits (x.store + STORE_GENESIS_TIME_MS) 8 := by unfold Fits; omega
  have hdisp_fit : Fits (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by unfold Fits; omega
  have hfilt : List.filter (fun a => a.write == true) (evs.flatMap Event.accesses) = [] := by
    rw [hacc, List.filter_eq_nil_iff]
    intro acc hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | h1) | rfl) | h2)
    · simp
    · split at h1 <;> simp at h1; subst h1; simp
    · simp
    · split at h2
      · simp at h2
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with (rfl | h3) | rfl
        · simp
        · split at h3 <;> simp at h3; subst h3; simp
        · simp
  have hwr : dataBytes e true evs = [] := by
    dsimp only [dataBytes]
    rw [hfilt]
    rfl
  have hrd : ∀ p ∈ dataBytes e false evs, spec.readable m x p := by
    intro p hp
    dsimp only [dataBytes] at hp
    rw [hacc] at hp
    have hp1 := (List.mem_filter.mp hp).1
    simp only [List.mem_flatMap, List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp1
    obtain ⟨acc, ⟨hacc_mem, _⟩, haddr⟩ := hp1
    have hin :
        acc = ⟨false, addr (x.store + STORE_SLOT_DURATION_MS), 8⟩ ∨
        acc = ⟨false, addr (x.store + STORE_GENESIS_TIME_MS), 8⟩ ∨
        acc = ⟨false, addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩ := by
      rcases hacc_mem with (((rfl | h1) | rfl) | h2)
      · exact Or.inl rfl
      · split at h1 <;> simp at h1; subst h1; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · split at h2
        · simp at h2
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with (rfl | h3) | rfl
          · exact Or.inl rfl
          · split at h3 <;> simp at h3; subst h3; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    rcases hin with rfl | rfl | rfl <;>
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr <;>
      obtain ⟨j, hj, rfl⟩ := haddr <;>
      change Within x.store STORE_FIXED _
    · exact within_of_add (by omega) hdur_fit hj
    · exact within_of_add (by omega) hgen_fit hj
    · exact within_of_add (by omega) hdisp_fit hj
  have hcalls_nil : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) →
      calls e xs = [] := by
    intro xs hxs
    dsimp only [calls]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.filterMap_cons, (hxs y List.mem_cons_self).2, Option.map_none]
      exact ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
  have hcalls : calls e evs = [] := hcalls_nil evs hev
  have hstk_zero : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) →
      stackUse e xs = 0 := by
    intro xs hxs
    dsimp only [stackUse]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have hsp : y.sp = e.cpu.reg 2#5 := (hxs y List.mem_cons_self).1
      have hsub : (e.cpu.reg 2 - y.sp : BitVec 64) = 0#64 := by rw [hsp]; exact BitVec.sub_self _
      simp only [List.map_cons, List.foldl_cons, hsub, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.max_self]
      exact ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
  have hstk : stackUse e evs = 0 := hstk_zero evs hev
  have hsteps : evs.length ≤ stepBound m x := by
    have hb1 : (if x.slot * slotDurationMs m x < 2 ^ 64 then
        if x.slot * slotDurationMs m x + genesisTimeMs m x < 2 ^ 64 then 7 else 8 else 5) ≤ 8 := by
      split
      · split <;> omega
      · omega
    have hb2 : (if (x.slot + x.slot_range + 1) * slotDurationMs m x < 2 ^ 64 then
        if (x.slot + x.slot_range + 1) * slotDurationMs m x + genesisTimeMs m x < 2 ^ 64 then 7 else 8 else 5) ≤ 8 := by
      split
      · split <;> omega
      · omega
    have hb3 : (if satSlotTime m x (x.slot + x.slot_range + 1) + disparity m x < 2 ^ 64 then 3 else 4) ≤ 4 := by
      split <;> omega
    have hc_le : (if x.current_time_ms + disparity m x < x.slot * slotDurationMs m x + genesisTimeMs m x then 3
        else if 2 ^ 64 ≤ x.slot + x.slot_range then 5
        else if 2 ^ 64 ≤ x.slot + x.slot_range + 1 then 7
        else 5 +
          (if (x.slot + x.slot_range + 1) * slotDurationMs m x < 2 ^ 64 then
             if (x.slot + x.slot_range + 1) * slotDurationMs m x + genesisTimeMs m x < 2 ^ 64 then 7 else 8
           else 5) +
          (if satSlotTime m x (x.slot + x.slot_range + 1) + disparity m x < 2 ^ 64 then 3 else 4) + 3) ≤ 20 := by
      split
      · omega
      · split
        · omega
        · split
          · omega
          · omega
    dsimp only [stepBound]
    rw [hlen]
    omega
  refine ⟨⟨f, project e f.cpu evs, ⟨evs, hex, rfl⟩⟩, ?_⟩
  intro f' r' ⟨evs', hex', hr'⟩
  rcases f with ⟨fs, fc⟩
  rcases f' with ⟨fs', fc'⟩
  rw [hexec_eq] at hex hex'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hex hex'
  subst hr'
  refine ⟨?_, hret⟩
  refine
    { result := ⟨hafter, hstat⟩
      writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
      reads := fun p hp => Or.inl (hrd p hp)
      unchanged := fun p _ _ _ => hafter p
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      stack := by dsimp only [project]; rw [hstk]; simp [spec, IsWithinSlotRange.spec]
      steps := by dsimp only [project]; exact hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ x _f₁ _f₂ _r₁ _r₂ ent₁ ent₂ adm₁ adm₂ hpub hpubBytes hrun₁ hrun₂
  obtain ⟨f₁, evs₁, hex₁, _, _, _, hev₁, hacc₁, hlen₁⟩ := eval_fn e₁ m₁ x ent₁ adm₁
  obtain ⟨f₂, evs₂, hex₂, _, _, _, hev₂, hacc₂, hlen₂⟩ := eval_fn e₂ m₂ x ent₂ adm₂
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec₁⟩ := adm₁.1
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec₂⟩ := adm₂.1
  rcases hrun₁ with ⟨evs₁', hex₁', rfl⟩
  rcases hrun₂ with ⟨evs₂', hex₂', rfl⟩
  rw [hexec₁] at hex₁ hex₁'
  rw [hexec₂] at hex₂ hex₂'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hex₁ hex₁'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hex₂ hex₂'
  have hfit : Fits x.store STORE_FIXED := ent₁.2.1
  have hdur_eq : slotDurationMs m₁ x = slotDurationMs m₂ x :=
    u64At_eq_of_readable_eq (fun p hp => hpubBytes p hp (by simp [spec, IsWithinSlotRange.spec])) (by decide) hfit
  have hgen_eq : genesisTimeMs m₁ x = genesisTimeMs m₂ x :=
    u64At_eq_of_readable_eq (fun p hp => hpubBytes p hp (by simp [spec, IsWithinSlotRange.spec])) (by decide) hfit
  have hdisp_eq : disparity m₁ x = disparity m₂ x :=
    u64At_eq_of_readable_eq (fun p hp => hpubBytes p hp (by simp [spec, IsWithinSlotRange.spec])) (by decide) hfit
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  rcases hpub with ⟨hbase, htext, _heoff, hbound, _, _, hsp, _⟩
  have hstack_eq : ∀ p, stack e₁' p ↔ stack e₂' p := fun p => by unfold stack; rw [hsp, hbound]
  have himg_eq : ∀ p, image e₁' p ↔ image e₂' p := fun p => by unfold image; rw [hbase, htext]
  have hpred : (fun p => !decide (stack e₁' p) && !decide (image e₁' p)) =
      (fun p => !decide (stack e₂' p) && !decide (image e₂' p)) := by
    funext p
    have h1 : decide (stack e₁' p) = decide (stack e₂' p) := decide_eq_decide.mpr (hstack_eq p)
    have h2 : decide (image e₁' p) = decide (image e₂' p) := decide_eq_decide.mpr (himg_eq p)
    rw [h1, h2]
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, hdur_eq, hgen_eq, hdisp_eq]
  have hsat_eq : satSlotTime m₁ x (x.slot + x.slot_range + 1) = satSlotTime m₂ x (x.slot + x.slot_range + 1) := by
    unfold satSlotTime; rw [hdur_eq, hgen_eq]
  have hcalls : ∀ (e : Env) (evs : List Event), (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) →
      calls e evs = [] := by
    intro e evs h; induction evs with
    | nil => rfl
    | cons y ys ih => simp only [calls, List.filterMap_cons, (h y List.mem_cons_self).2, Option.map_none]; exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁' false evs₁ = dataBytes e₂' false evs₂; dsimp only [dataBytes]; rw [hacc_eq, hpred]
  · change dataBytes e₁' true evs₁ = dataBytes e₂' true evs₂; dsimp only [dataBytes]; rw [hacc_eq, hpred]
  · dsimp only [project]; rw [hcalls e₁ evs₁ hev₁, hcalls e₂ evs₂ hev₂]
  · dsimp only [project]; rw [hlen₁, hlen₂, hdur_eq, hgen_eq, hdisp_eq, hsat_eq]

/-! ### Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80008000#64
private def nvRa : Addr := 0x80000800#64
private def nvX : Args := ⟨0x80002000, 10, 5, 200000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < 114 then linkedByte (p - nvBase).toNat
  else if p = BitVec.ofNat 64 (0x80002000 + STORE_SLOT_DURATION_MS) then 1#8
  else 0#8

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001074) ||
    (0x80002000 ≤ q && q < 0x80002000 + STORE_FIXED)

private def nvCanWrite (_ : Addr) (_ : Nat) : Bool := false

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvX.store
      else if r = 11#5 then addr nvX.slot
      else if r = 12#5 then addr nvX.slot_range
      else if r = 13#5 then addr nvX.current_time_ms
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range 116).map (0x80001000 + ·) ++
  (List.range STORE_FIXED).map (0x80002000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨pairwise_range_map 0x80001000 116, pairwise_range_map 0x80002000 STORE_FIXED, fun x hx y hy => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001074) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h
      · left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := 114
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := Placed nvBase nvCpu ∧
        nvCanRead (nvBase + 114#64) 1 = true ∧ nvCanRead (nvBase + 115#64) 1 = true
      imageRead := ∀ p, Within nvBase.toNat 114 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : Placed nvBase nvCpu ∧
      nvCanRead (nvBase + 114#64) 1 = true ∧ nvCanRead (nvBase + 115#64) 1 = true := by
    refine ⟨⟨by decide, by decide, fun i hi => ?_⟩, by decide, by decide⟩
    have hsub : (nvBase + BitVec.ofNat 64 i - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [nvCpu, nvMem, hsub, hi]
  have hv : ⟨none, .mainnet, some .fulu, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .fulu, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001074) ∨
                 (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED) := by
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
      rcases hp' with h | h
      · exact ⟨by omega, by omega⟩
      · unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at h; exact ⟨by omega, by omega⟩, rfl⟩
  have hdur_pos : 0 < slotDurationMs nvMem nvX := by
    unfold slotDurationMs u64At readLE byteAt nvMem nvBase nvX
      STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS
    decide
  have hclk_lt : nvX.current_time_ms + disparity nvMem nvX < 2 ^ 64 - 1 := by
    unfold disparity u64At readLE byteAt nvMem nvBase nvX
      STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY
    decide
  refine ⟨e, nvMem, nvX, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE nvX; decide,
    by decide, by decide, by decide, hdur_pos, hclk_lt⟩, ⟨⟨_, hv, him⟩, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001074 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => simp [e, nvCpu, CPU.reg, argsList, IsWithinSlotRange.argsList, nvX, addr]
        | 1 => simp [e, nvCpu, CPU.reg, argsList, IsWithinSlotRange.argsList, nvX, addr]
        | 2 => simp [e, nvCpu, CPU.reg, argsList, IsWithinSlotRange.argsList, nvX, addr]
        | 3 => simp [e, nvCpu, CPU.reg, argsList, IsWithinSlotRange.argsList, nvX, addr]
        | n + 4 => simp [argsList, IsWithinSlotRange.argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, IsWithinSlotRange.argsList, nvX] at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
      spAligned := by simp [e, nvCpu, CPU.reg, nvSp]
      stackBound := rfl
      stackRAM := by simp [e, nvCpu, CPU.reg, nvSp, spec, IsWithinSlotRange.spec, stackBytes]
      raEven := by simp [e, nvCpu, CPU.reg, nvRa]
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp => False.elim hp
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED at hp
        dsimp only [e, nvCanRead]
        simp [Nat.mod_eq_of_lt p.isLt, hp.1, hp.2]
      writePerm := fun _ hp => False.elim hp }

end Lantern.RISCV64.lantern_is_within_slot_range
end
