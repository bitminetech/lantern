import LanternReference.IsCurrentOrPreviousEpoch
import LanternReference.IsWithinSlotRange
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_within_slot_rangeImage
import LanternModels.RISCV64.lantern_is_current_or_previous_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_is_within_slot_range.Equal

/-!
RISC-V (`RV64GC`, LP64D) `equal`, `publicTrace`, and `nonVacuity` proofs for
`lantern_is_current_or_previous_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `lantern_is_within_slot_range` across the two `auipc`+`jalr` call sites at `+0x2e` and `+0x52`.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_current_or_previous_epoch
open Lantern.Reference
open Lantern.Reference.IsCurrentOrPreviousEpoch
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev store64Mem := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsCurrentOrPreviousEpoch.spec
abbrev argsList := Lantern.Reference.IsCurrentOrPreviousEpoch.argsList

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 111

/-! ## Linked Caller Built-Code Image (`bytes0`/`bytes1` + 7 relocations) -/

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  BitVec.ofNat 32 ((hi20.toNat <<< 12) ||| 0x00000097)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  BitVec.ofNat 32 ((lo12.toNat <<< 20) ||| 0x000080e7)

private def expectedRelocs : List Lantern.Models.Relocation := [
  ⟨0x22, ".local+0x38", "R_RISCV_BRANCH"⟩,
  ⟨0x2e, "lantern_is_within_slot_range", "R_RISCV_CALL_PLT"⟩,
  ⟨0x36, ".local+0x5e", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x3c, ".local+0x5c", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x5c", "R_RISCV_BRANCH"⟩,
  ⟨0x52, "lantern_is_within_slot_range", "R_RISCV_CALL_PLT"⟩,
  ⟨0x5a, ".local+0x5e", "R_RISCV_RVC_BRANCH"⟩
]

private theorem relocs0_eq : relocations0 = expectedRelocs := rfl
private theorem relocs1_eq : relocations1 = expectedRelocs := rfl
private theorem bytes0_size : bytes0.size = 120 := by decide
private theorem bytes1_size : bytes1.size = 120 := by decide

def linkedByte (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat) : BitVec 8 :=
  if i = 0x22 then 0x63#8 else
  if i = 0x23 then 0x9b#8 else
  if i = 0x24 then 0x02#8 else
  if i = 0x25 then 0x00#8 else
  if i = 0x2e then (auipcWord hi1).extractLsb' 0 8 else
  if i = 0x2f then (auipcWord hi1).extractLsb' 8 8 else
  if i = 0x30 then (auipcWord hi1).extractLsb' 16 8 else
  if i = 0x31 then (auipcWord hi1).extractLsb' 24 8 else
  if i = 0x32 then (jalrWord lo1).extractLsb' 0 8 else
  if i = 0x33 then (jalrWord lo1).extractLsb' 8 8 else
  if i = 0x34 then (jalrWord lo1).extractLsb' 16 8 else
  if i = 0x35 then (jalrWord lo1).extractLsb' 24 8 else
  if i = 0x36 then 0x05#8 else
  if i = 0x37 then 0xe5#8 else
  if i = 0x3c then 0x63#8 else
  if i = 0x3d then 0x80#8 else
  if i = 0x3e then 0x02#8 else
  if i = 0x3f then 0x02#8 else
  if i = 0x44 then 0x63#8 else
  if i = 0x45 then 0x1c#8 else
  if i = 0x46 then 0x03#8 else
  if i = 0x47 then 0x00#8 else
  if i = 0x52 then (auipcWord hi2).extractLsb' 0 8 else
  if i = 0x53 then (auipcWord hi2).extractLsb' 8 8 else
  if i = 0x54 then (auipcWord hi2).extractLsb' 16 8 else
  if i = 0x55 then (auipcWord hi2).extractLsb' 24 8 else
  if i = 0x56 then (jalrWord lo2).extractLsb' 0 8 else
  if i = 0x57 then (jalrWord lo2).extractLsb' 8 8 else
  if i = 0x58 then (jalrWord lo2).extractLsb' 16 8 else
  if i = 0x59 then (jalrWord lo2).extractLsb' 24 8 else
  if i = 0x5a then 0x11#8 else
  if i = 0x5b then 0xa0#8 else
  (if p = .mainnet then bytes0 else bytes1)[i]!.toBitVec

private def lHalf (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat) : BitVec 16 :=
  (linkedByte p hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte p hi1 lo1 hi2 lo2 off)

private def lWord (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat) : BitVec 32 :=
  (((linkedByte p hi1 lo1 hi2 lo2 (off + 3)).append (linkedByte p hi1 lo1 hi2 lo2 (off + 2))).append
    (linkedByte p hi1 lo1 hi2 lo2 (off + 1))).append (linkedByte p hi1 lo1 hi2 lo2 off)

private abbrev pInst0 : instruction := .Make_instruction_C (.C_ADDI16SP 58#6)
private abbrev pSdsp (uimm6 : BitVec 6) (rs2 : Reg) : instruction := .Make_instruction_C (.C_SDSP (uimm6, .Regidx rs2))
private abbrev pMv9_10 : instruction := .Make_instruction_C (.C_MV (.Regidx 9#5, .Regidx 10#5))
private abbrev pMv18_11 : instruction := .Make_instruction_C (.C_MV (.Regidx 18#5, .Regidx 11#5))
private abbrev pMv19_12 : instruction := .Make_instruction_C (.C_MV (.Regidx 19#5, .Regidx 12#5))
private abbrev pSrli1 (p : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (64 - log2SlotsPerEpoch p), .Regidx 18#5, .Regidx 5#5, .SRLI))
private abbrev pBnez5 : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev pSlli1 (p : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (log2SlotsPerEpoch p), .Regidx 18#5, .Regidx 11#5, .SLLI))
private abbrev pCli12 (p : Preset) : instruction :=
  .Make_instruction_C (.C_LI (BitVec.ofNat 6 (slotsPerEpoch p - 1), .Regidx 12#5))
private abbrev pMv13_19 : instruction := .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 19#5))
private abbrev pAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev pJalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev pCbnez10 : instruction := .Make_instruction_C (.C_BNEZ (20#8, .Cregidx 2#3))
private abbrev pAddi5 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 18#5, .Regidx 5#5, .ADDI))
private abbrev pBeqz5 : instruction := .Make_instruction_B (.BTYPE (32#13, .Regidx 0#5, .Regidx 5#5, .BEQ))
private abbrev pSrli2 (p : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (64 - log2SlotsPerEpoch p), .Regidx 5#5, .Regidx 6#5, .SRLI))
private abbrev pBnez6 : instruction := .Make_instruction_B (.BTYPE (24#13, .Regidx 0#5, .Regidx 6#5, .BNE))
private abbrev pMv10_9 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 9#5))
private abbrev pSlli2 (p : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (log2SlotsPerEpoch p), .Regidx 5#5, .Regidx 11#5, .SLLI))
private abbrev pCj : instruction := .Make_instruction_C (.C_J 2#11)
private abbrev pCli10_0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev pLdsp (uimm6 : BitVec 6) (rd : Reg) : instruction := .Make_instruction_C (.C_LDSP (uimm6, .Regidx rd))
private abbrev pAddi16spPos : instruction := .Make_instruction_C (.C_ADDI16SP 6#6)
private abbrev pJr : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private def c1ExpectedRelocs : List Lantern.Models.Relocation := [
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

private def c1LinkedBytes : ByteArray :=
  if Lantern.Models.RISCV64.lantern_is_within_slot_range.relocations0 == c1ExpectedRelocs then
    let b := Lantern.Models.RISCV64.lantern_is_within_slot_range.bytes0.data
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
    Lantern.Models.RISCV64.lantern_is_within_slot_range.bytes0

private theorem c1Bytes0_size : Lantern.Models.RISCV64.lantern_is_within_slot_range.bytes0.size = 114 := by decide
private theorem c1LinkedBytes_size : c1LinkedBytes.size = 114 := by decide

private def c1LinkedByte (i : Nat) : BitVec 8 :=
  (c1LinkedBytes.data[i]!).toBitVec

private def c1Half (off : Nat) : BitVec 16 :=
  (c1LinkedByte (off + 1)).append (c1LinkedByte off)

private def c1Word (off : Nat) : BitVec 32 :=
  (((c1LinkedByte (off + 3)).append (c1LinkedByte (off + 2))).append
    (c1LinkedByte (off + 1))).append (c1LinkedByte off)

private theorem c1_lw_00 : c1Word 0x00 = 0x1a053803#32 := by decide
private theorem c1_lw_04 : c1Word 0x04 = 0x0305b8b3#32 := by decide
private theorem c1_lw_08 : c1Word 0x08 = 0x03058733#32 := by decide
private theorem c1_lw_0c : c1Word 0x0c = 0x00089763#32 := by decide
private theorem c1_lw_10 : c1Word 0x10 = 0x01053803#32 := by decide
private theorem c1_lh_14 : c1Half 0x14 = 0x9742#16 := by decide
private theorem c1_lw_16 : c1Word 0x16 = 0x01077363#32 := by decide
private theorem c1_lh_1a : c1Half 0x1a = 0x577d#16 := by decide
private theorem c1_lw_1c : c1Word 0x1c = 0x28053803#32 := by decide
private theorem c1_lw_20 : c1Word 0x20 = 0x010687b3#32 := by decide
private theorem c1_lw_24 : c1Word 0x24 = 0x0107f363#32 := by decide
private theorem c1_lh_28 : c1Half 0x28 = 0x57fd#16 := by decide
private theorem c1_lw_2a : c1Word 0x2a = 0x04e7e263#32 := by decide
private theorem c1_lw_2e : c1Word 0x2e = 0x00c582b3#32 := by decide
private theorem c1_lw_32 : c1Word 0x32 = 0x02b2ec63#32 := by decide
private theorem c1_lh_36 : c1Half 0x36 = 0x0285#16 := by decide
private theorem c1_lw_38 : c1Word 0x38 = 0x02028963#32 := by decide
private theorem c1_lw_3c : c1Word 0x3c = 0x1a053803#32 := by decide
private theorem c1_lw_40 : c1Word 0x40 = 0x0302b8b3#32 := by decide
private theorem c1_lw_44 : c1Word 0x44 = 0x03028733#32 := by decide
private theorem c1_lw_48 : c1Word 0x48 = 0x00089763#32 := by decide
private theorem c1_lw_4c : c1Word 0x4c = 0x01053803#32 := by decide
private theorem c1_lh_50 : c1Half 0x50 = 0x9742#16 := by decide
private theorem c1_lw_52 : c1Word 0x52 = 0x01077363#32 := by decide
private theorem c1_lh_56 : c1Half 0x56 = 0x577d#16 := by decide
private theorem c1_lw_58 : c1Word 0x58 = 0x28053803#32 := by decide
private theorem c1_lw_5c : c1Word 0x5c = 0x010707b3#32 := by decide
private theorem c1_lw_60 : c1Word 0x60 = 0x0107f363#32 := by decide
private theorem c1_lh_64 : c1Half 0x64 = 0x57fd#16 := by decide
private theorem c1_lw_66 : c1Word 0x66 = 0x00d7e463#32 := by decide
private theorem c1_lh_6a : c1Half 0x6a = 0x4505#16 := by decide
private theorem c1_lh_6c : c1Half 0x6c = 0x8082#16 := by decide
private theorem c1_lh_6e : c1Half 0x6e = 0x4501#16 := by decide
private theorem c1_lh_70 : c1Half 0x70 = 0x8082#16 := by decide

private theorem c1_rvc_14 : isRVC 0x9742#16 = true := by decide
private theorem c1_rvc_1a : isRVC 0x577d#16 = true := by decide
private theorem c1_rvc_28 : isRVC 0x57fd#16 = true := by decide
private theorem c1_rvc_36 : isRVC 0x0285#16 = true := by decide
private theorem c1_rvc_6a : isRVC 0x4505#16 = true := by decide
private theorem c1_rvc_6c : isRVC 0x8082#16 = true := by decide
private theorem c1_rvc_6e : isRVC 0x4501#16 = true := by decide

private theorem c1_not_rvc_00 : isRVC (c1Half 0x00) = false := by decide
private theorem c1_not_rvc_04 : isRVC (c1Half 0x04) = false := by decide
private theorem c1_not_rvc_08 : isRVC (c1Half 0x08) = false := by decide
private theorem c1_not_rvc_0c : isRVC (c1Half 0x0c) = false := by decide
private theorem c1_not_rvc_10 : isRVC (c1Half 0x10) = false := by decide
private theorem c1_not_rvc_16 : isRVC (c1Half 0x16) = false := by decide
private theorem c1_not_rvc_1c : isRVC (c1Half 0x1c) = false := by decide
private theorem c1_not_rvc_20 : isRVC (c1Half 0x20) = false := by decide
private theorem c1_not_rvc_24 : isRVC (c1Half 0x24) = false := by decide
private theorem c1_not_rvc_2a : isRVC (c1Half 0x2a) = false := by decide
private theorem c1_not_rvc_2e : isRVC (c1Half 0x2e) = false := by decide
private theorem c1_not_rvc_32 : isRVC (c1Half 0x32) = false := by decide
private theorem c1_not_rvc_38 : isRVC (c1Half 0x38) = false := by decide
private theorem c1_not_rvc_3c : isRVC (c1Half 0x3c) = false := by decide
private theorem c1_not_rvc_40 : isRVC (c1Half 0x40) = false := by decide
private theorem c1_not_rvc_44 : isRVC (c1Half 0x44) = false := by decide
private theorem c1_not_rvc_48 : isRVC (c1Half 0x48) = false := by decide
private theorem c1_not_rvc_4c : isRVC (c1Half 0x4c) = false := by decide
private theorem c1_not_rvc_52 : isRVC (c1Half 0x52) = false := by decide
private theorem c1_not_rvc_58 : isRVC (c1Half 0x58) = false := by decide
private theorem c1_not_rvc_5c : isRVC (c1Half 0x5c) = false := by decide
private theorem c1_not_rvc_60 : isRVC (c1Half 0x60) = false := by decide
private theorem c1_not_rvc_66 : isRVC (c1Half 0x66) = false := by decide

/-! ## Decoded Instructions -/

private abbrev c1_i_ld_dur     : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev c1_i_mulhu_11   : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 17#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev c1_i_mul_11     : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 14#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev c1_i_bne        : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE))
private abbrev c1_i_ld_gen     : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev c1_i_c_add      : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 16#5))
private abbrev c1_i_bgeu_14    : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 14#5, .BGEU))
private abbrev c1_i_cli_14     : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 14#5))
private abbrev c1_i_ld_disp    : instruction := .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev c1_i_add_15_13  : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 15#5, .ADD))
private abbrev c1_i_bgeu_15    : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 15#5, .BGEU))
private abbrev c1_i_cli_15     : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 15#5))
private abbrev c1_i_bltu_15_14 : instruction := .Make_instruction_B (.BTYPE (68#13, .Regidx 14#5, .Regidx 15#5, .BLTU))
private abbrev c1_i_add_5      : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 11#5, .Regidx 5#5, .ADD))
private abbrev c1_i_bltu_5_11  : instruction := .Make_instruction_B (.BTYPE (56#13, .Regidx 11#5, .Regidx 5#5, .BLTU))
private abbrev c1_i_c_addi_5   : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 5#5))
private abbrev c1_i_beq_5      : instruction := .Make_instruction_B (.BTYPE (50#13, .Regidx 0#5, .Regidx 5#5, .BEQ))
private abbrev c1_i_mulhu_5    : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 5#5, .Regidx 17#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev c1_i_mul_5      : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 5#5, .Regidx 14#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev c1_i_add_15_14  : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 14#5, .Regidx 15#5, .ADD))
private abbrev c1_i_bltu_15_13 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 13#5, .Regidx 15#5, .BLTU))
private abbrev c1_i_cli_10_1   : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))
private abbrev c1_i_cli_10_0   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev c1_i_jr         : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_ld_dur (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053803#32).run m = .ok c1_i_ld_dur m := by
  unfold ext_decode encdec_backwards c1_i_ld_dur
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_mulhu_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0305b8b3#32).run m = .ok c1_i_mulhu_11 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0305b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards c1_i_mulhu_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_mul_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03058733#32).run m = .ok c1_i_mul_11 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03058733#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards c1_i_mul_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_bne (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00089763#32).run m = .ok c1_i_bne m := by
  unfold ext_decode encdec_backwards c1_i_bne
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_ld_gen (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053803#32).run m = .ok c1_i_ld_gen m := by
  unfold ext_decode encdec_backwards c1_i_ld_gen
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c1_dec_c_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9742#16).run m = .ok c1_i_c_add m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_c_add
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_bgeu_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01077363#32).run m = .ok c1_i_bgeu_14 m := by
  unfold ext_decode encdec_backwards c1_i_bgeu_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c1_dec_cli_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x577d#16).run m = .ok c1_i_cli_14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_cli_14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_ld_disp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x28053803#32).run m = .ok c1_i_ld_disp m := by
  unfold ext_decode encdec_backwards c1_i_ld_disp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_add_15_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010687b3#32).run m = .ok c1_i_add_15_13 m := by
  unfold ext_decode encdec_backwards c1_i_add_15_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_bgeu_15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0107f363#32).run m = .ok c1_i_bgeu_15 m := by
  unfold ext_decode encdec_backwards c1_i_bgeu_15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c1_dec_cli_15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x57fd#16).run m = .ok c1_i_cli_15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_cli_15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_bltu_15_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04e7e263#32).run m = .ok c1_i_bltu_15_14 m := by
  unfold ext_decode encdec_backwards c1_i_bltu_15_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_add_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c582b3#32).run m = .ok c1_i_add_5 m := by
  unfold ext_decode encdec_backwards c1_i_add_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_bltu_5_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02b2ec63#32).run m = .ok c1_i_bltu_5_11 m := by
  unfold ext_decode encdec_backwards c1_i_bltu_5_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c1_dec_c_addi_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0285#16).run m = .ok c1_i_c_addi_5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_c_addi_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_beq_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02028963#32).run m = .ok c1_i_beq_5 m := by
  unfold ext_decode encdec_backwards c1_i_beq_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_mulhu_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0302b8b3#32).run m = .ok c1_i_mulhu_5 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0302b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards c1_i_mulhu_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_mul_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03028733#32).run m = .ok c1_i_mul_5 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03028733#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards c1_i_mul_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_add_15_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010707b3#32).run m = .ok c1_i_add_15_14 m := by
  unfold ext_decode encdec_backwards c1_i_add_15_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c1_dec_bltu_15_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d7e463#32).run m = .ok c1_i_bltu_15_13 m := by
  unfold ext_decode encdec_backwards c1_i_bltu_15_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c1_dec_cli_10_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok c1_i_cli_10_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_cli_10_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem c1_dec_cli_10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok c1_i_cli_10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_cli_10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem c1_dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok c1_i_jr m := by
  unfold ext_decode_compressed encdec_compressed_backwards c1_i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]


/-! ## Unified CPU Step Semantics, `dataAccessesAt`, `targetAt`, and `SailDWalk` -/

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (uimm6, .Regidx _)) =>
      [⟨true, s.reg 2#5 + (uimm6.zeroExtend 64 <<< 3), 8⟩]
  | .Make_instruction_C (.C_LDSP (uimm6, .Regidx _)) =>
      [⟨false, s.reg 2#5 + (uimm6.zeroExtend 64 <<< 3), 8⟩]
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 416#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 640#64, 8⟩]
  | _ => []

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 58#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0xfa0#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_ADDI16SP 6#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x060#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SDSP (uimm6, .Regidx rs2)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (uimm6.zeroExtend 64 <<< 3)) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (uimm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (uimm6.zeroExtend 64 <<< 3)))
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 <<< sh.toNat)
  | .Make_instruction_B (.BTYPE (imm, .Regidx 0#5, .Regidx rs1, .BNE)) =>
      if s.reg rs1 ≠ s.reg 0#5 then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (imm, .Regidx 0#5, .Regidx rs1, .BEQ)) =>
      if s.reg rs1 = s.reg 0#5 then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (31#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 31#64
  | .Make_instruction_C (.C_LI (7#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 7#64
  | .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_BNEZ (20#8, .Cregidx 2#3)) =>
      if s.reg 10#5 ≠ 0#64 then { s with pc := s.pc + 40#64 } else cpuAdvance s 2
  | .Make_instruction_I (.ITYPE (1#12, .Regidx 18#5, .Regidx 5#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 18#5 + 1#64)
  | .Make_instruction_C (.C_J 2#11) =>
      { s with pc := s.pc + 4#64 }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64))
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
  | .Make_instruction_C (.C_LI (1#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 1#64
  | _ => s

private theorem cpuStep_c1_ld_dur (s : CPU) :
    cpuStep s c1_i_ld_dur = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_c1_mulhu_11 (s : CPU) :
    cpuStep s c1_i_mulhu_11 = cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_c1_mul_11 (s : CPU) :
    cpuStep s c1_i_mul_11 = cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_c1_mulhu_5 (s : CPU) :
    cpuStep s c1_i_mulhu_5 = cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 5#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_c1_mul_5 (s : CPU) :
    cpuStep s c1_i_mul_5 = cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg 5#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_c1_bne (s : CPU) :
    cpuStep s c1_i_bne = (if s.reg 17#5 ≠ s.reg 0#5 then { s with pc := s.pc + 14#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_ld_gen (s : CPU) :
    cpuStep s c1_i_ld_gen = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_c1_c_add (s : CPU) :
    cpuStep s c1_i_c_add = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 16#5) := rfl
private theorem cpuStep_c1_bgeu_14 (s : CPU) :
    cpuStep s c1_i_bgeu_14 = (if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_cli_14 (s : CPU) :
    cpuStep s c1_i_cli_14 = cpuPut (cpuAdvance s 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_c1_ld_disp (s : CPU) :
    cpuStep s c1_i_ld_disp = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64)) := rfl
private theorem cpuStep_c1_add_15_13 (s : CPU) :
    cpuStep s c1_i_add_15_13 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 13#5 + s.reg 16#5) := rfl
private theorem cpuStep_c1_bgeu_15 (s : CPU) :
    cpuStep s c1_i_bgeu_15 = (if (s.reg 16#5).toNat ≤ (s.reg 15#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_cli_15 (s : CPU) :
    cpuStep s c1_i_cli_15 = cpuPut (cpuAdvance s 2) 15#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_c1_bltu_15_14 (s : CPU) :
    cpuStep s c1_i_bltu_15_14 = (if (s.reg 15#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 68#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_add_5 (s : CPU) :
    cpuStep s c1_i_add_5 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 11#5 + s.reg 12#5) := rfl
private theorem cpuStep_c1_bltu_5_11 (s : CPU) :
    cpuStep s c1_i_bltu_5_11 = (if (s.reg 5#5).toNat < (s.reg 11#5).toNat then { s with pc := s.pc + 56#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_c_addi_5 (s : CPU) :
    cpuStep s c1_i_c_addi_5 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 + 1#64) := rfl
private theorem cpuStep_c1_beq_5 (s : CPU) :
    cpuStep s c1_i_beq_5 = (if s.reg 5#5 = s.reg 0#5 then { s with pc := s.pc + 50#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_add_15_14 (s : CPU) :
    cpuStep s c1_i_add_15_14 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 14#5 + s.reg 16#5) := rfl
private theorem cpuStep_c1_bltu_15_13 (s : CPU) :
    cpuStep s c1_i_bltu_15_13 = (if (s.reg 15#5).toNat < (s.reg 13#5).toNat then { s with pc := s.pc + 8#64 } else cpuAdvance s 4) := rfl
private theorem cpuStep_c1_cli_10_1 (s : CPU) :
    cpuStep s c1_i_cli_10_1 = cpuPut (cpuAdvance s 2) 10#5 1#64 := rfl
private theorem cpuStep_c1_cli_10_0 (s : CPU) :
    cpuStep s c1_i_cli_10_0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_c1_jr (s : CPU) :
    cpuStep s c1_i_jr = { s with pc := s.reg 1#5 } := rfl

inductive SailDWalk (canRead : Addr → Nat → Bool) :
    Nat → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | done {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailDWalk canRead 0 m s m' s' [mkEvent s i]
  | ret {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead (d + 1) m s m' s' (mkEvent s i :: evs)
  | call {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead (d + 1) m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)
  | step {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = false →
      isRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)

private theorem isCall_not_isRet {i : instruction} (hc : isCall i = true) : isRet i = false := by
  cases i with
  | Make_instruction_J j => cases j <;> simp [isRet]
  | _ => simp [isCall] at hc

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : SailDWalk canRead d m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact ⟨(EStateM.Result.ok.inj hRun₂).2, hCpu₁.trans hCpu₂.symm, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
  | ret hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | ret _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2; subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂; exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2; subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂; exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₁ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₁; cases hNot₁
  | step hNot₁ hNotRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNot₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2; subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂; exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

/-! ## Environment Contract (`HasCalleePreset`, `fixEnv`, `machine`) -/

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ c1Base : Addr, ∃ hi1 hi2 : BitVec 20, ∃ lo1 lo2 : BitVec 12,
    relocations0 = expectedRelocs ∧
    relocations1 = expectedRelocs ∧
    e.calleeName c1Base = "lantern_is_within_slot_range" ∧
    (e.base + 0x2e#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
    (e.base + 0x52#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c1Base ∧
    e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 hi2 lo2 i) ∧
    RAMWindow c1Base 116 ∧ c1Base.toNat % 4 = 0 ∧
    (∀ j < 116, e.canRead (c1Base + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within c1Base.toNat 116 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < 114, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = c1LinkedByte i)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

private theorem read64Mem_eq_of_within {mem1 mem2 : Lantern.Reference.Memory} {base off : Nat}
    (hoff : off + 8 ≤ 2224) (hfit : Fits base 2224)
    (heq : ∀ q, Within base 2224 q → mem1 q = mem2 q) :
    read64Mem mem1 (addr (base + off)) = read64Mem mem2 (addr (base + off)) := by
  have hbyte : ∀ j < 8, mem1 (addr (base + off) + BitVec.ofNat 64 j) = mem2 (addr (base + off) + BitVec.ofNat 64 j) := by
    intro j hj
    apply heq
    unfold Within addr
    unfold Fits at hfit
    have hsum : base + off + j < 2 ^ 64 := by omega
    rw [addr_add_nat (base + off) j hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
    omega
  have h0 : mem1 (addr (base + off)) = mem2 (addr (base + off)) := by
    simpa [BitVec.add_zero] using hbyte 0 (by omega)
  unfold read64Mem
  rw [hbyte 7 (by omega), hbyte 6 (by omega), hbyte 5 (by omega), hbyte 4 (by omega),
      hbyte 3 (by omega), hbyte 2 (by omega), hbyte 1 (by omega), h0]


def C1Placed (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 116 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = c1LinkedByte i

/-! ## Arithmetic, Saturation, & Memory Helpers -/

private def c1_satSlotTime (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) (sVal : Nat) : Nat :=
  min (sVal * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a) (2 ^ 64 - 1)

private def c1_satWithDisp (tVal dispVal : Nat) : Nat :=
  min (tVal + dispVal) (2 ^ 64 - 1)

private theorem c1_satSlotTime_lt (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) (sVal : Nat) :
    c1_satSlotTime m a sVal < 2 ^ 64 := by
  unfold c1_satSlotTime; omega

private theorem c1_satWithDisp_lt (tVal dispVal : Nat) :
    c1_satWithDisp tVal dispVal < 2 ^ 64 := by
  unfold c1_satWithDisp; omega

private theorem c1_mult_unsigned_high (x y : BitVec 64) :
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

private theorem c1_toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem c1_mult_signed_low (x y : BitVec 64) :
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
      Int.mul_emod, c1_toInt_emod_64 x, c1_toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem c1_high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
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

private theorem c1_canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), c1_canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem c1_ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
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

private theorem c1_codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hWin : RAMWindow base 116)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true)
    (hPad115 : canRead (base + 115#64) 1 = true)
    (off k : Nat) (hk : off + k ≤ 116) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply c1_canReadSpan_of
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

private theorem c1_pc_mod2_at (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 116) (off : Nat) (hoff : off < 116) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hNoWrap := hWin.noWrap
  have h1 : off < 2 ^ 64 := by omega
  have h2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem c1_pc_add_off {base : Addr} (_hWin : RAMWindow base 116)
    {a b : Nat} (_hb : a + b < 116) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem c1_field_perm {canReadFn : Addr → Bool} {m : Lantern.Reference.Memory} {x : Lantern.Reference.IsWithinSlotRange.Args}
    (ent : Lantern.Reference.IsWithinSlotRange.spec.entry m x)
    (hperm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m x p → canReadFn p = true)
    (off : Nat) (hoff : off + 8 ≤ Lantern.Reference.IsWithinSlotRange.STORE_FIXED) :
    ∀ j < 8, canReadFn (addr (x.store + off) + BitVec.ofNat 64 j) = true := by
  intro j hj
  apply hperm
  have hfit : Fits x.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED := ent.2.1
  have hfit_nat : x.store + Lantern.Reference.IsWithinSlotRange.STORE_FIXED ≤ 2 ^ 64 := hfit
  have hsum : x.store + off + j < 2 ^ 64 := by omega
  have hadd := addr_add_nat (x.store + off) j hsum
  change Within x.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED (addr (x.store + off) + BitVec.ofNat 64 j)
  unfold Within
  rw [hadd, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

private theorem c1_exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem c1_cpuPut_reg_ne (s : CPU) {d r : Reg} {v : Addr} (_hr0 : r ≠ 0#5) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem c1_lp64d_ne_0 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 0#5 := by decide
private theorem c1_lp64d_ne_5 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 5#5 := by decide
private theorem c1_lp64d_ne_10 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 10#5 := by decide
private theorem c1_lp64d_ne_14 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 14#5 := by decide
private theorem c1_lp64d_ne_15 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 15#5 := by decide
private theorem c1_lp64d_ne_16 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 16#5 := by decide
private theorem c1_lp64d_ne_17 : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 17#5 := by decide

/-! ## Generic Step Lemmas -/

private theorem c1_step_ld_field {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (imm : BitVec 12) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (hstore_eq : s.reg 10#5 + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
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
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg 10#5 + imm.signExtend 64) 8 := by
    rw [hstore_eq]; exact c1_ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg 10#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hstore_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg 10#5 + imm.signExtend 64) 8 = true := by
    rw [hstore_eq]; exact c1_canReadSpan_of 8 hperm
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

private theorem c1_step_mulhu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst 17#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := c1_exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 rs1 17#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      rw [hinst]
      simpa [c1_mult_unsigned_high] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem c1_step_mul {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst 14#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := c1_exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 rs1 14#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      rw [hinst]
      simpa [c1_mult_signed_low] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem c1_step_bne {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (hdec : (ext_decode w).run m = .ok c1_i_bne m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some c1_i_bne) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s c1_i_bne) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
  have himm : ((14#13 : BitVec 13).signExtend 64) = 14#64 := by decide
  have himm2 : ((14#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 c1_i_bne (decide (s.reg 17#5 ≠ s.reg 0#5)) (s.pc + 14#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 17#5 0#5 14#13 himm2 hpc_m2
    simpa [c1_i_bne, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc c1_i_bne hdec hm', hb', ?_⟩
  rw [cpuStep_c1_bne]
  by_cases hc : s.reg 17#5 ≠ s.reg 0#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    split; exact hag'; contradiction
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    split; contradiction; exact hag'

private theorem c1_step_c_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : c1Half off = 0x9742#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some c1_i_c_add) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s c1_i_c_add) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x9742#16 := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hw16
  have hdec := c1_dec_c_add m hboard
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 14#5, .Regidx 14#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 c1_i_c_add exp 14#5 (s.reg 14#5 + s.reg 16#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 16#5 14#5 14#5 .ADD
    simpa [exp] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x9742#16 hread2 c1_rvc_14 c1_i_c_add hdec hm', hb', ?_⟩
  rw [cpuStep_c1_c_add]; exact hag'

private theorem c1_step_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx rs1, .BGEU)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (if (s.reg 16#5).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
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

private theorem c1_step_cli_neg1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : c1Half off = hw16) (hrvc : isRVC hw16 = true)
    (rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LI (63#6, .Regidx rd)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (BitVec.ofNat 64 (2 ^ 64 - 1))) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hlh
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

private theorem c1_step_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (rs2 rs1 rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst rd (s.reg rs1 + s.reg rs2) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg rs2 rs1 rd .ADD
    rw [hinst]; exact hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem c1_step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : c1Word off = w) (hrvc : isRVC (c1Half off) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))
    (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hrvc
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

private theorem c1_step_c_addi_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some c1_i_c_addi_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s c1_i_c_addi_5) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin 0x36 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := 0x36) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := 0x36) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 0x36 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 0x36 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x0285#16 := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte 0x36 (by decide) hMem]; exact c1_lh_36
  have hdec := c1_dec_c_addi_5 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 5#5, .Regidx 5#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 c1_i_c_addi_5 exp 5#5 (s.reg 5#5 + 1#64)
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 1#12 5#5 5#5 .ADDI
      dsimp only [exp]; simpa using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x0285#16 hread2 c1_rvc_36 c1_i_c_addi_5 hdec hm', hb', ?_⟩
  rw [cpuStep_c1_c_addi_5]; exact hag'

private theorem c1_step_beq_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x38) :
    ∃ m', stepScalar.run m = .ok (some c1_i_beq_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s c1_i_beq_5) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin 0x38 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hWin.offset (k := 0x38) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 0x38 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 0x38 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 0x3a 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02028963#32 := by
    rw [hpc, readValue_code_4 s base 114 c1LinkedByte 0x38 (by decide) hMem]; exact c1_lw_38
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte 0x38 (by decide) hMem]; exact c1_not_rvc_38
  have hdec := c1_dec_beq_5 m hboard
  have himm : ((50#13 : BitVec 13).signExtend 64) = 50#64 := by decide
  have himm2 : ((50#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 c1_i_beq_5 (decide (s.reg 5#5 = s.reg 0#5)) (s.pc + 50#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 5#5 0#5 50#13 himm2 hpc_m2
    simpa [c1_i_beq_5, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02028963#32 hread4 hnotrvc c1_i_beq_5 hdec hm', hb', ?_⟩
  rw [cpuStep_c1_beq_5]
  by_cases hc : s.reg 5#5 = s.reg 0#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

private theorem c1_step_cli_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : c1Half off = hw16) (hrvc : isRVC hw16 = true)
    (imm6 : BitVec 6) (imm12 : BitVec 12) (v : Addr)
    (himm_eq : imm6.signExtend 12 = imm12) (hv : imm12.signExtend 64 = v)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 10#5 v) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hlh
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

private theorem c1_step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hlh : c1Half off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : C1Placed base s)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some c1_i_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s c1_i_jr) := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact c1_pc_mod2_at base hBase4 hWin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hWin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c1_codeSpan_ok hWin hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, readValue_code_2 s base 114 c1LinkedByte off (by omega) hMem]; exact hlh
  have hdec := c1_dec_jr m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported c1_i_jr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hlink := lookup_setNextPC m (cpuAdvance s 2).pc
    exact run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5 (cpuAdvance s 2).pc hlink hra
  obtain ⟨m', hm', hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 c1_i_jr exp (s.reg 1#5) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 c1_rvc_6c c1_i_jr hdec hm', hb', ?_⟩
  rw [cpuStep_c1_jr]; exact hag'

/-! ## Phase Lemmas (`slotTime`, `withDisp`, `ret`) -/

private theorem c1_slotTime_exec
    (canRead : Addr → Nat → Bool) (c1Base raRet spVal : Addr) (mem0 : Lantern.Reference.Memory)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args)
    (off : Nat) (hoff : off = 0 ∨ off = 0x3c)
    (sReg : Reg) (hsReg : sReg = if off = 0 then 11#5 else 5#5)
    (sVal : Nat) (hsVal : sVal < 2 ^ 64)
    (s0 : CPU) (m0 : SailMachine)
    (ent : Lantern.Reference.IsWithinSlotRange.spec.entry m a)
    (hReadPerm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m a p → canRead p 1 = true)
    (hMemStore : ∀ p, Within a.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED p → mem0 p = m p)
    (hplaced : C1Placed c1Base s0)
    (hImgRead : ∀ q, Within c1Base.toNat 114 q → canRead q 1 = true)
    (hPad114 : canRead (c1Base + 114#64) 1 = true)
    (hPad115 : canRead (c1Base + 115#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = c1Base + BitVec.ofNat 64 off)
    (hmem0 : s0.mem = mem0)
    (ha0 : s0.reg 10#5 = addr a.store)
    (hsr : s0.reg sReg = BitVec.ofNat 64 sVal)
    (ha1 : s0.reg 11#5 = addr a.slot)
    (ha2 : s0.reg 12#5 = addr a.slot_range)
    (ha3 : s0.reg 13#5 = addr a.current_time_ms)
    (hsp : s0.reg 2#5 = spVal)
    (hra : s0.reg 1#5 = raRet) (_hraEven : raRet.toNat % 2 = 0)
    (presReg : Nat → Addr) (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = presReg r) :
    let dur := Lantern.Reference.IsWithinSlotRange.slotDurationMs m a
    let gen := Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a
    ∃ mOut sOut seg,
      sOut.pc = c1Base + BitVec.ofNat 64 (off + 28) ∧
      sOut.mem = mem0 ∧
      sOut.reg 10#5 = addr a.store ∧
      sOut.reg 11#5 = addr a.slot ∧
      sOut.reg 12#5 = addr a.slot_range ∧
      sOut.reg 13#5 = addr a.current_time_ms ∧
      sOut.reg 14#5 = BitVec.ofNat 64 (c1_satSlotTime m a sVal) ∧
      sOut.reg 2#5 = spVal ∧
      sOut.reg 1#5 = raRet ∧
      (∀ r ∈ lp64dPreservedRegs, sOut.reg (BitVec.ofNat 5 r) = presReg r) ∧
      (∀ ev ∈ seg, ev.sp = spVal ∧ ev.target = none) ∧
      seg.flatMap Event.accesses =
        (if sVal * dur < 2 ^ 64 then
           [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS), 8⟩,
            ⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS), 8⟩]
         else
           [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS), 8⟩]) ∧
      seg.length = (if sVal * dur < 2 ^ 64 then if sVal * dur + gen < 2 ^ 64 then 7 else 8 else 5) ∧
      ScalarBoard mOut ∧
      StateAgrees canRead mOut sOut ∧
      (∀ ms ss evs, SailDWalk canRead 1 mOut sOut ms ss evs →
        SailDWalk canRead 1 m0 s0 ms ss (seg ++ evs)) := by
  intro dur gen
  have hWin := hplaced.1
  have hfit : Fits a.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED := ent.2.1
  have hfit_nat : a.store + Lantern.Reference.IsWithinSlotRange.STORE_FIXED ≤ 2 ^ 64 := hfit
  have hal_store : a.store % 8 = 0 := ent.1
  have hdur_lt : dur < 2 ^ 64 := Lantern.Reference.IsWithinSlotRange.slotDurationMs_lt m a
  have hgen_lt : gen < 2 ^ 64 := Lantern.Reference.IsWithinSlotRange.genesisTimeMs_lt m a
  have hdur_off : Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS = 416 := rfl
  have hgen_off : Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS = 16 := rfl
  have hsf : Lantern.Reference.IsWithinSlotRange.STORE_FIXED = 2224 := rfl
  have hdur_fit : Fits (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS) 8 := by unfold Fits; omega
  have hgen_fit : Fits (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS) 8 := by unfold Fits; omega
  have hdur_al : (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS) % 8 = 0 := by omega
  have hgen_al : (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS) % 8 = 0 := by omega
  have hdur_perm : ∀ j < 8, canRead (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j) 1 = true :=
    c1_field_perm (canReadFn := (canRead · 1)) ent hReadPerm Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS (by omega)
  have hgen_perm : ∀ j < 8, canRead (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j) 1 = true :=
    c1_field_perm (canReadFn := (canRead · 1)) ent hReadPerm Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS (by omega)
  have hsReg_ne_1 : sReg ≠ 1#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_2 : sReg ≠ 2#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_10 : sReg ≠ 10#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_14 : sReg ≠ 14#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_16 : sReg ≠ 16#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_17 : sReg ≠ 17#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hpres_ne : ∀ r ∈ lp64dPreservedRegs, ∀ d : Nat, d ∈ [14, 16, 17] → BitVec.ofNat 5 r ≠ BitVec.ofNat 5 d := by
    decide
  have hadd_dur : s0.reg 10#5 + (416#12 : BitVec 12).signExtend 64 = addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS) := by
    rw [ha0, show (416#12 : BitVec 12).signExtend 64 = 416#64 from by decide, hdur_off]
    exact addr_add_nat a.store 416 (by omega)
  have hadd_dur' : s0.reg 10#5 + 416#64 = addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS) := by
    simpa [show (416#12 : BitVec 12).signExtend 64 = 416#64 from by decide] using hadd_dur
  have hread_dur : read64Mem s0.mem (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS)) = BitVec.ofNat 64 dur := by
    rw [read64Mem_eq_of_within (mem2 := m) (by change 416 + 8 ≤ 2224; omega) hfit (fun q hq => by rw [hmem0]; exact hMemStore q hq)]
    exact read64Mem_eq_ofNat_u64At m _ hdur_fit
  -- Step 0: ld a6, 416(a0)
  have hld_w : c1Word off = 0x1a053803#32 := by rcases hoff with rfl | rfl; exact c1_lw_00; exact c1_lw_3c
  have hld_nrvc : isRVC (c1Half off) = false := by rcases hoff with rfl | rfl; exact c1_not_rvc_00; exact c1_not_rvc_3c
  obtain ⟨m1, hm1, hb1, hag1⟩ := c1_step_ld_field m0 s0 c1Base off (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x1a053803#32 hld_w hld_nrvc 416#12 c1_i_ld_dur rfl
    (c1_dec_ld_dur m0 hboard0) (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS) hdur_fit hdur_al hadd_dur
    hagree0 hboard0 hplaced hImgRead hPad114 hPad115 hrw hpc0 hdur_perm
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 c1_i_ld_dur := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 16#5 (read64Mem s0.mem (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS))) := by
    rw [hs1, cpuStep_c1_ld_dur, hadd_dur']
  have hag1' : StateAgrees canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = c1Base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs1_mem : s1.mem = mem0 := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_pl : C1Placed c1Base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_sr : s1.reg sReg = BitVec.ofNat 64 sVal := by
    rw [hs1_def, c1_cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide) hsReg_ne_16, cpuAdvance_reg, hsr]
  have hs1_a1 : s1.reg 11#5 = addr a.slot := by rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = addr a.slot_range := by rw [hs1_def, cpuPut_reg]; simp [ha2]
  have hs1_a3 : s1.reg 13#5 = addr a.current_time_ms := by rw [hs1_def, cpuPut_reg]; simp [ha3]
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 dur := by
    rw [hs1_def, cpuPut_reg]; simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hread_dur]
  have hs1_sp : s1.reg 2#5 = spVal := by rw [hs1_def, cpuPut_reg]; simp [hsp]
  have hs1_ra : s1.reg 1#5 = raRet := by rw [hs1_def, cpuPut_reg]; simp [hra]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = presReg r := by
    intro r hr; rw [hs1_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
      (hpres_ne r hr 16 (by simp)), cpuAdvance_reg, hpres r hr]
  -- Step 1: mulhu a7, sReg, a6
  let inst_mh := if off = 0 then c1_i_mulhu_11 else c1_i_mulhu_5
  have hmh_w : c1Word (off + 4) = if off = 0 then 0x0305b8b3#32 else 0x0302b8b3#32 := by
    rcases hoff with rfl | rfl; exact c1_lw_04; exact c1_lw_40
  have hmh_nrvc : isRVC (c1Half (off + 4)) = false := by
    rcases hoff with rfl | rfl; exact c1_not_rvc_04; exact c1_not_rvc_40
  have hmh_inst : inst_mh = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx sReg, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) := by
    rcases hoff with rfl | rfl <;> simp [inst_mh, hsReg]
  have hmh_dec : (ext_decode (if off = 0 then 0x0305b8b3#32 else 0x0302b8b3#32)).run m1 = .ok inst_mh m1 := by
    rcases hoff with rfl | rfl; exact c1_dec_mulhu_11 m1 hb1; exact c1_dec_mulhu_5 m1 hb1
  obtain ⟨m2, hm2, hb2, hag2⟩ := c1_step_mulhu m1 s1 c1Base (off + 4) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) _ hmh_w hmh_nrvc sReg inst_mh hmh_inst hmh_dec
    hag1' hb1 hs1_pl hImgRead hPad114 hPad115 hpc1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 inst_mh := ⟨_, rfl⟩
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 17#5 (BitVec.ofNat 64 (((s1.reg sReg).toNat * (s1.reg 16#5).toNat) / 2 ^ 64)) := by
    rcases hoff with rfl | rfl
    · rw [hs2]; simp [inst_mh, hsReg, cpuStep_c1_mulhu_11]
    · rw [hs2]; simp [inst_mh, hsReg, cpuStep_c1_mulhu_5]
  have hag2' : StateAgrees canRead m2 s2 := by
    rw [hs2_def]; exact hag2
  have hpc2 : s2.pc = c1Base + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hpc1]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs2_mem : s2.mem = mem0 := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : C1Placed c1Base s2 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs2_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_def, cpuPut_reg]; simp [hs1_a0]
  have hs2_sr : s2.reg sReg = BitVec.ofNat 64 sVal := by
    rw [hs2_def, c1_cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide) hsReg_ne_17, cpuAdvance_reg, hs1_sr]
  have hs2_a1 : s2.reg 11#5 = addr a.slot := by rw [hs2_def, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = addr a.slot_range := by rw [hs2_def, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = addr a.current_time_ms := by rw [hs2_def, cpuPut_reg]; simp [hs1_a3]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 dur := by rw [hs2_def, cpuPut_reg]; simp [hs1_a6]
  have hs2_a7 : s2.reg 17#5 = BitVec.ofNat 64 ((sVal * dur) / 2 ^ 64) := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((17#5 : Reg) = 0) by decide, ↓reduceIte, hs1_sr, hs1_a6,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal, Nat.mod_eq_of_lt hdur_lt]
  have hs2_sp : s2.reg 2#5 = spVal := by rw [hs2_def, cpuPut_reg]; simp [hs1_sp]
  have hs2_ra : s2.reg 1#5 = raRet := by rw [hs2_def, cpuPut_reg]; simp [hs1_ra]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = presReg r := by
    intro r hr; rw [hs2_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
      (hpres_ne r hr 17 (by simp)), cpuAdvance_reg, hs1_pres r hr]
  -- Step 2: mul a4, sReg, a6
  let inst_m := if off = 0 then c1_i_mul_11 else c1_i_mul_5
  have hm_w : c1Word (off + 8) = if off = 0 then 0x03058733#32 else 0x03028733#32 := by
    rcases hoff with rfl | rfl; exact c1_lw_08; exact c1_lw_44
  have hm_nrvc : isRVC (c1Half (off + 8)) = false := by
    rcases hoff with rfl | rfl; exact c1_not_rvc_08; exact c1_not_rvc_44
  have hm_inst : inst_m = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx sReg, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) := by
    rcases hoff with rfl | rfl <;> simp [inst_m, hsReg]
  have hm_dec : (ext_decode (if off = 0 then 0x03058733#32 else 0x03028733#32)).run m2 = .ok inst_m m2 := by
    rcases hoff with rfl | rfl; exact c1_dec_mul_11 m2 hb2; exact c1_dec_mul_5 m2 hb2
  obtain ⟨m3, hm3, hb3, hag3⟩ := c1_step_mul m2 s2 c1Base (off + 8) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) _ hm_w hm_nrvc sReg inst_m hm_inst hm_dec
    hag2' hb2 hs2_pl hImgRead hPad114 hPad115 hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 inst_m := ⟨_, rfl⟩
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 14#5 (BitVec.ofNat 64 (((s2.reg sReg).toNat * (s2.reg 16#5).toNat) % 2 ^ 64)) := by
    rcases hoff with rfl | rfl
    · rw [hs3]; simp [inst_m, hsReg, cpuStep_c1_mul_11]
    · rw [hs3]; simp [inst_m, hsReg, cpuStep_c1_mul_5]
  have hag3' : StateAgrees canRead m3 s3 := by rw [hs3_def]; exact hag3
  have hpc3 : s3.pc = c1Base + BitVec.ofNat 64 (off + 12) := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hpc2]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs3_mem : s3.mem = mem0 := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_pl : C1Placed c1Base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_def, cpuPut_reg]; simp [hs2_a0]
  have hs3_a1 : s3.reg 11#5 = addr a.slot := by rw [hs3_def, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = addr a.slot_range := by rw [hs3_def, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = addr a.current_time_ms := by rw [hs3_def, cpuPut_reg]; simp [hs2_a3]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 ((sVal * dur) % 2 ^ 64) := by
    rw [hs3_def, cpuPut_reg]
    simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs2_sr, hs2_a6,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal, Nat.mod_eq_of_lt hdur_lt]
  have hs3_a7 : s3.reg 17#5 = BitVec.ofNat 64 ((sVal * dur) / 2 ^ 64) := by rw [hs3_def, cpuPut_reg]; simp [hs2_a7]
  have hs3_sp : s3.reg 2#5 = spVal := by rw [hs3_def, cpuPut_reg]; simp [hs2_sp]
  have hs3_ra : s3.reg 1#5 = raRet := by rw [hs3_def, cpuPut_reg]; simp [hs2_ra]
  have hs3_r0 : s3.reg 0#5 = 0#64 := rfl
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = presReg r := by
    intro r hr; rw [hs3_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
      (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs2_pres r hr]
  -- Step 3: bnez a7, +14
  have hbne_w : c1Word (off + 12) = 0x00089763#32 := by rcases hoff with rfl | rfl; exact c1_lw_0c; exact c1_lw_48
  have hbne_nrvc : isRVC (c1Half (off + 12)) = false := by rcases hoff with rfl | rfl; exact c1_not_rvc_0c; exact c1_not_rvc_48
  obtain ⟨m4, hm4, hb4, hag4⟩ := c1_step_bne m3 s3 c1Base (off + 12) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x00089763#32 hbne_w hbne_nrvc (c1_dec_bne m3 hb3)
    hag3' hb3 hs3_pl hImgRead hPad114 hPad115 hpc3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 c1_i_bne := ⟨_, rfl⟩
  have hag4' : StateAgrees canRead m4 s4 := hs4 ▸ hag4
  have hev0_acc : dataAccessesAt s0 c1_i_ld_dur = [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS), 8⟩] := by
    simp [dataAccessesAt, hadd_dur']
  have hev1_acc : dataAccessesAt s1 inst_mh = [] := by
    rcases hoff with rfl | rfl <;> simp [inst_mh, dataAccessesAt]
  have hev2_acc : dataAccessesAt s2 inst_m = [] := by
    rcases hoff with rfl | rfl <;> simp [inst_m, dataAccessesAt]
  have hev3_acc : dataAccessesAt s3 c1_i_bne = [] := rfl
  by_cases hmul : sVal * dur < 2 ^ 64
  · have ha7_0 : s3.reg 17#5 = 0#64 := by
      rw [hs3_a7]; exact (c1_high_zero_iff sVal dur hsVal hdur_lt).mpr hmul
    have hnot_ne : ¬(s3.reg 17#5 ≠ s3.reg 0#5) := by rw [ha7_0, hs3_r0]; exact fun h => h rfl
    have hs4_eq : s4 = cpuAdvance s3 4 := by rw [hs4, cpuStep_c1_bne]; simp only [hnot_ne, ↓reduceIte]
    have hpc4 : s4.pc = c1Base + BitVec.ofNat 64 (off + 16) := by
      rw [hs4_eq, cpuAdvance_pc, hpc3]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs4_mem : s4.mem = mem0 := by rw [hs4_eq, cpuAdvance_mem, hs3_mem]
    have hs4_pl : C1Placed c1Base s4 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs4_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_eq, cpuAdvance_reg, hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_eq, cpuAdvance_reg, hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_eq, cpuAdvance_reg, hs3_a2]
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_eq, cpuAdvance_reg, hs3_a3]
    have hs4_a4 : s4.reg 14#5 = BitVec.ofNat 64 (sVal * dur) := by
      rw [hs4_eq, cpuAdvance_reg, hs3_a4, Nat.mod_eq_of_lt hmul]
    have hs4_sp : s4.reg 2#5 = spVal := by rw [hs4_eq, cpuAdvance_reg, hs3_sp]
    have hs4_ra : s4.reg 1#5 = raRet := by rw [hs4_eq, cpuAdvance_reg, hs3_ra]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs4_eq, cpuAdvance_reg, hs3_pres r hr]
    -- Step 4: ld a6, 16(a0)
    have hadd_gen : s4.reg 10#5 + (16#12 : BitVec 12).signExtend 64 = addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS) := by
      rw [hs4_a0, show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide, hgen_off]
      exact addr_add_nat a.store 16 (by omega)
    have hadd_gen' : s4.reg 10#5 + 16#64 = addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS) := by
      simpa [show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide] using hadd_gen
    have hread_gen : read64Mem s4.mem (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS)) = BitVec.ofNat 64 gen := by
      rw [read64Mem_eq_of_within (mem2 := m) (by change 16 + 8 ≤ 2224; omega) hfit (fun q hq => by rw [hs4_mem]; exact hMemStore q hq)]
      exact read64Mem_eq_ofNat_u64At m _ hgen_fit
    have hgen_w : c1Word (off + 16) = 0x01053803#32 := by rcases hoff with rfl | rfl; exact c1_lw_10; exact c1_lw_4c
    have hgen_nrvc : isRVC (c1Half (off + 16)) = false := by rcases hoff with rfl | rfl; exact c1_not_rvc_10; exact c1_not_rvc_4c
    obtain ⟨m5, hm5, hb5, hag5⟩ := c1_step_ld_field m4 s4 c1Base (off + 16) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x01053803#32 hgen_w hgen_nrvc 16#12 c1_i_ld_gen rfl
      (c1_dec_ld_gen m4 hb4) (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS) hgen_fit hgen_al hadd_gen
      hag4' hb4 hs4_pl hImgRead hPad114 hPad115 hrw hpc4 hgen_perm
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 c1_i_ld_gen := ⟨_, rfl⟩
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS))) := by
      rw [hs5, cpuStep_c1_ld_gen, hadd_gen']
    have hag5' : StateAgrees canRead m5 s5 := hs5_def ▸ hag5
    have hpc5 : s5.pc = c1Base + BitVec.ofNat 64 (off + 20) := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs5_mem : s5.mem = mem0 := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : C1Placed c1Base s5 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs5_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_a0]
    have hs5_a1 : s5.reg 11#5 = addr a.slot := by rw [hs5_def, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = addr a.slot_range := by rw [hs5_def, cpuPut_reg]; simp [hs4_a2]
    have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_a3]
    have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (sVal * dur) := by rw [hs5_def, cpuPut_reg]; simp [hs4_a4]
    have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 gen := by
      rw [hs5_def, cpuPut_reg]; simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hread_gen]
    have hs5_sp : s5.reg 2#5 = spVal := by rw [hs5_def, cpuPut_reg]; simp [hs4_sp]
    have hs5_ra : s5.reg 1#5 = raRet := by rw [hs5_def, cpuPut_reg]; simp [hs4_ra]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs5_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
        (hpres_ne r hr 16 (by simp)), cpuAdvance_reg, hs4_pres r hr]
    -- Step 5: c.add a4, a6
    have hcadd_h : c1Half (off + 20) = 0x9742#16 := by rcases hoff with rfl | rfl; exact c1_lh_14; exact c1_lh_50
    obtain ⟨m6, hm6, hb6, hag6⟩ := c1_step_c_add m5 s5 c1Base (off + 20) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) hcadd_h hag5' hb5 hs5_pl hImgRead hPad114 hPad115 hpc5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 c1_i_c_add := ⟨_, rfl⟩
    have hag6' : StateAgrees canRead m6 s6 := hs6 ▸ hag6
    have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 14#5 (s5.reg 14#5 + s5.reg 16#5) := by rw [hs6, cpuStep_c1_c_add]
    have hpc6 : s6.pc = c1Base + BitVec.ofNat 64 (off + 22) := by
      rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hpc5]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs6_mem : s6.mem = mem0 := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : C1Placed c1Base s6 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs6_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
    have hs6_a1 : s6.reg 11#5 = addr a.slot := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
    have hs6_a2 : s6.reg 12#5 = addr a.slot_range := by rw [hs6_def, cpuPut_reg]; simp [hs5_a2]
    have hs6_a3 : s6.reg 13#5 = addr a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_a3]
    have hs6_a4 : s6.reg 14#5 = BitVec.ofNat 64 (sVal * dur + gen) := by
      rw [hs6_def, cpuPut_reg]
      simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs5_a4, hs5_a6, ← BitVec.ofNat_add]
    have hs6_a6 : s6.reg 16#5 = BitVec.ofNat 64 gen := by rw [hs6_def, cpuPut_reg]; simp [hs5_a6]
    have hs6_sp : s6.reg 2#5 = spVal := by rw [hs6_def, cpuPut_reg]; simp [hs5_sp]
    have hs6_ra : s6.reg 1#5 = raRet := by rw [hs6_def, cpuPut_reg]; simp [hs5_ra]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs6_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
        (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs5_pres r hr]
    -- Step 6: bgeu a4, a6, +6
    have hbge_w : c1Word (off + 22) = 0x01077363#32 := by rcases hoff with rfl | rfl; exact c1_lw_16; exact c1_lw_52
    have hbge_nrvc : isRVC (c1Half (off + 22)) = false := by rcases hoff with rfl | rfl; exact c1_not_rvc_16; exact c1_not_rvc_52
    obtain ⟨m7, hm7, hb7, hag7⟩ := c1_step_bgeu m6 s6 c1Base (off + 22) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x01077363#32 hbge_w hbge_nrvc 14#5 c1_i_bgeu_14 rfl
      (c1_dec_bgeu_14 m6 hb6) hag6' hb6 hs6_pl hImgRead hPad114 hPad115 hpc6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 c1_i_bgeu_14 := ⟨_, rfl⟩
    have hag7' : StateAgrees canRead m7 s7 := by rw [hs7, cpuStep_c1_bgeu_14]; exact hag7
    have hev4_acc : dataAccessesAt s4 c1_i_ld_gen = [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS), 8⟩] := by
      simp [dataAccessesAt, hadd_gen']
    have hev5_acc : dataAccessesAt s5 c1_i_c_add = [] := rfl
    have hev6_acc : dataAccessesAt s6 c1_i_bgeu_14 = [] := rfl
    by_cases hadd : sVal * dur + gen < 2 ^ 64
    · have hge : (s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat := by
        rw [hs6_a6, hs6_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hgen_lt, Nat.mod_eq_of_lt hadd]; omega
      have hs7_eq : s7 = { s6 with pc := s6.pc + 6#64 } := by rw [hs7, cpuStep_c1_bgeu_14]; simp only [hge, ↓reduceIte]
      have hpc7 : s7.pc = c1Base + BitVec.ofNat 64 (off + 28) := by
        rw [hs7_eq, hpc6]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
      have hs7_mem : s7.mem = mem0 := by rw [hs7_eq, hs6_mem]
      have hsat : c1_satSlotTime m a sVal = sVal * dur + gen := by unfold c1_satSlotTime; dsimp only [dur, gen] at *; omega
      let seg : List Event :=
        [mkEvent s0 c1_i_ld_dur,
         mkEvent s1 inst_mh,
         mkEvent s2 inst_m,
         mkEvent s3 c1_i_bne,
         mkEvent s4 c1_i_ld_gen,
         mkEvent s5 c1_i_c_add,
         mkEvent s6 c1_i_bgeu_14]
      refine ⟨m7, s7, seg, hpc7, hs7_mem, by rw [hs7_eq]; exact hs6_a0, by rw [hs7_eq]; exact hs6_a1,
        by rw [hs7_eq]; exact hs6_a2, by rw [hs7_eq]; exact hs6_a3,
        by rw [hs7_eq]; change s6.reg 14#5 = _; rw [hs6_a4, hsat], by rw [hs7_eq]; exact hs6_sp, by rw [hs7_eq]; exact hs6_ra,
        fun r hr => by rw [hs7_eq]; exact hs6_pres r hr,
        fun ev hev => by
          simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hoff with rfl | rfl <;> simp [mkEvent, targetAt, inst_mh, inst_m, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp],
        by simp [seg, mkEvent, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hmul],
        by simp [seg, mkEvent, hmul, hadd], hb7, hag7', fun ms ss evs hwalk => ?_⟩
      simp only [seg, List.cons_append, List.nil_append]
      exact SailDWalk.step rfl rfl hm1 hs1 hag1' (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2'
        (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm3 hs3 hag3'
        (SailDWalk.step rfl rfl hm4 hs4 hag4' (SailDWalk.step rfl rfl hm5 hs5 hag5' (SailDWalk.step rfl rfl hm6 hs6 hag6'
        (SailDWalk.step rfl rfl hm7 hs7 hag7' hwalk))))))
    · have hlt_sum : ¬((s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat) := by
        rw [hs6_a6, hs6_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgen_lt]
        have heq_m : (sVal * dur + gen) % 2 ^ 64 = sVal * dur + gen - 2 ^ 64 := by omega
        rw [heq_m]; omega
      have hs7_eq : s7 = cpuAdvance s6 4 := by rw [hs7, cpuStep_c1_bgeu_14]; simp only [hlt_sum, ↓reduceIte]
      have hpc7 : s7.pc = c1Base + BitVec.ofNat 64 (off + 26) := by
        rw [hs7_eq, cpuAdvance_pc, hpc6]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
      have hs7_mem : s7.mem = mem0 := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
      have hs7_pl : C1Placed c1Base s7 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs7_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
      have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_eq, cpuAdvance_reg, hs6_a0]
      have hs7_a1 : s7.reg 11#5 = addr a.slot := by rw [hs7_eq, cpuAdvance_reg, hs6_a1]
      have hs7_a2 : s7.reg 12#5 = addr a.slot_range := by rw [hs7_eq, cpuAdvance_reg, hs6_a2]
      have hs7_a3 : s7.reg 13#5 = addr a.current_time_ms := by rw [hs7_eq, cpuAdvance_reg, hs6_a3]
      have hs7_sp : s7.reg 2#5 = spVal := by rw [hs7_eq, cpuAdvance_reg, hs6_sp]
      have hs7_ra : s7.reg 1#5 = raRet := by rw [hs7_eq, cpuAdvance_reg, hs6_ra]
      have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = presReg r := by
        intro r hr; rw [hs7_eq, cpuAdvance_reg, hs6_pres r hr]
      -- Step 7: c.li a4, -1
      have hcli_h : c1Half (off + 26) = 0x577d#16 := by rcases hoff with rfl | rfl; exact c1_lh_1a; exact c1_lh_56
      obtain ⟨m8, hm8, hb8, hag8⟩ := c1_step_cli_neg1 m7 s7 c1Base (off + 26) (by rcases hoff with rfl | rfl <;> decide)
        (by rcases hoff with rfl | rfl <;> decide) 0x577d#16 hcli_h c1_rvc_1a 14#5 c1_i_cli_14 rfl
        (c1_dec_cli_14 m7 hb7) hag7' hb7 hs7_pl hImgRead hPad114 hPad115 hpc7
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 c1_i_cli_14 := ⟨_, rfl⟩
      have hag8' : StateAgrees canRead m8 s8 := hs8 ▸ hag8
      have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by rw [hs8, cpuStep_c1_cli_14]
      have hpc8 : s8.pc = c1Base + BitVec.ofNat 64 (off + 28) := by
        rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hpc7]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
      have hs8_mem : s8.mem = mem0 := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hs7_mem]
      have hs8_a0 : s8.reg 10#5 = addr a.store := by rw [hs8_def, cpuPut_reg]; simp [hs7_a0]
      have hs8_a1 : s8.reg 11#5 = addr a.slot := by rw [hs8_def, cpuPut_reg]; simp [hs7_a1]
      have hs8_a2 : s8.reg 12#5 = addr a.slot_range := by rw [hs8_def, cpuPut_reg]; simp [hs7_a2]
      have hs8_a3 : s8.reg 13#5 = addr a.current_time_ms := by rw [hs8_def, cpuPut_reg]; simp [hs7_a3]
      have hs8_a4 : s8.reg 14#5 = BitVec.ofNat 64 (c1_satSlotTime m a sVal) := by
        have hsat : c1_satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold c1_satSlotTime; dsimp only [dur, gen] at *; omega
        rw [hs8_def, cpuPut_reg, hsat]; rfl
      have hs8_sp : s8.reg 2#5 = spVal := by rw [hs8_def, cpuPut_reg]; simp [hs7_sp]
      have hs8_ra : s8.reg 1#5 = raRet := by rw [hs8_def, cpuPut_reg]; simp [hs7_ra]
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = presReg r := by
        intro r hr; rw [hs8_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
          (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs7_pres r hr]
      have hev7_acc : dataAccessesAt s7 c1_i_cli_14 = [] := rfl
      let seg : List Event :=
        [mkEvent s0 c1_i_ld_dur,
         mkEvent s1 inst_mh,
         mkEvent s2 inst_m,
         mkEvent s3 c1_i_bne,
         mkEvent s4 c1_i_ld_gen,
         mkEvent s5 c1_i_c_add,
         mkEvent s6 c1_i_bgeu_14,
         mkEvent s7 c1_i_cli_14]
      refine ⟨m8, s8, seg, hpc8, hs8_mem, hs8_a0, hs8_a1, hs8_a2, hs8_a3, hs8_a4, hs8_sp, hs8_ra, hs8_pres,
        fun ev hev => by
          simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hoff with rfl | rfl <;> simp [mkEvent, targetAt, inst_mh, inst_m, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp],
        by simp [seg, mkEvent, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hev7_acc, hmul],
        by simp [seg, mkEvent, hmul, hadd], hb8, hag8', fun ms ss evs hwalk => ?_⟩
      simp only [seg, List.cons_append, List.nil_append]
      exact SailDWalk.step rfl rfl hm1 hs1 hag1' (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2'
        (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm3 hs3 hag3'
        (SailDWalk.step rfl rfl hm4 hs4 hag4' (SailDWalk.step rfl rfl hm5 hs5 hag5' (SailDWalk.step rfl rfl hm6 hs6 hag6'
        (SailDWalk.step rfl rfl hm7 hs7 hag7' (SailDWalk.step rfl rfl hm8 hs8 hag8' hwalk)))))))
  · have ha7_nz : s3.reg 17#5 ≠ s3.reg 0#5 := by
      rw [hs3_a7, hs3_r0]; intro heq; exact hmul ((c1_high_zero_iff sVal dur hsVal hdur_lt).mp heq)
    have hs4_eq : s4 = { s3 with pc := s3.pc + 14#64 } := by rw [hs4, cpuStep_c1_bne]; split; exact rfl; contradiction
    have hpc4 : s4.pc = c1Base + BitVec.ofNat 64 (off + 26) := by
      rw [hs4_eq, hpc3]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs4_mem : s4.mem = mem0 := by rw [hs4_eq, hs3_mem]
    have hs4_pl : C1Placed c1Base s4 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs4_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_eq]; exact hs3_a0
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_eq]; exact hs3_a1
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_eq]; exact hs3_a2
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_eq]; exact hs3_a3
    have hs4_sp : s4.reg 2#5 = spVal := by rw [hs4_eq]; exact hs3_sp
    have hs4_ra : s4.reg 1#5 = raRet := by rw [hs4_eq]; exact hs3_ra
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs4_eq]; exact hs3_pres r hr
    -- Step 4 (overflow): c.li a4, -1
    have hcli_h : c1Half (off + 26) = 0x577d#16 := by rcases hoff with rfl | rfl; exact c1_lh_1a; exact c1_lh_56
    obtain ⟨m5, hm5, hb5, hag5⟩ := c1_step_cli_neg1 m4 s4 c1Base (off + 26) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x577d#16 hcli_h c1_rvc_1a 14#5 c1_i_cli_14 rfl
      (c1_dec_cli_14 m4 hb4) hag4' hb4 hs4_pl hImgRead hPad114 hPad115 hpc4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 c1_i_cli_14 := ⟨_, rfl⟩
    have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by rw [hs5, cpuStep_c1_cli_14]
    have hag5' : StateAgrees canRead m5 s5 := hs5_def ▸ hag5
    have hpc5 : s5.pc = c1Base + BitVec.ofNat 64 (off + 28) := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs5_mem : s5.mem = mem0 := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_a0]
    have hs5_a1 : s5.reg 11#5 = addr a.slot := by rw [hs5_def, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = addr a.slot_range := by rw [hs5_def, cpuPut_reg]; simp [hs4_a2]
    have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_a3]
    have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (c1_satSlotTime m a sVal) := by
      have hsat : c1_satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold c1_satSlotTime; dsimp only [dur, gen] at *; omega
      rw [hs5_def, cpuPut_reg, hsat]; rfl
    have hs5_sp : s5.reg 2#5 = spVal := by rw [hs5_def, cpuPut_reg]; simp [hs4_sp]
    have hs5_ra : s5.reg 1#5 = raRet := by rw [hs5_def, cpuPut_reg]; simp [hs4_ra]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs5_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
        (hpres_ne r hr 14 (by simp)), cpuAdvance_reg, hs4_pres r hr]
    have hev4_acc : dataAccessesAt s4 c1_i_cli_14 = [] := rfl
    let seg : List Event :=
      [mkEvent s0 c1_i_ld_dur,
       mkEvent s1 inst_mh,
       mkEvent s2 inst_m,
       mkEvent s3 c1_i_bne,
       mkEvent s4 c1_i_cli_14]
    refine ⟨m5, s5, seg, hpc5, hs5_mem, hs5_a0, hs5_a1, hs5_a2, hs5_a3, hs5_a4, hs5_sp, hs5_ra, hs5_pres,
      fun ev hev => by
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl <;>
          rcases hoff with rfl | rfl <;> simp [mkEvent, targetAt, inst_mh, inst_m, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp],
      by simp [seg, mkEvent, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hmul],
      by simp [seg, mkEvent, hmul], hb5, hag5', fun ms ss evs hwalk => ?_⟩
    simp only [seg, List.cons_append, List.nil_append]
    exact SailDWalk.step rfl rfl hm1 hs1 hag1' (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2'
      (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm3 hs3 hag3'
      (SailDWalk.step rfl rfl hm4 hs4 hag4' (SailDWalk.step rfl rfl hm5 hs5 hag5' hwalk))))

private theorem c1_withDisp_exec
    (canRead : Addr → Nat → Bool) (c1Base raRet spVal : Addr) (mem0 : Lantern.Reference.Memory)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args)
    (off : Nat) (hoff : off = 0x1c ∨ off = 0x58)
    (srcReg : Reg) (hsrcReg : srcReg = if off = 0x1c then 13#5 else 14#5)
    (srcVal : Nat) (hsrcVal : srcVal < 2 ^ 64)
    (s0 : CPU) (m0 : SailMachine)
    (ent : Lantern.Reference.IsWithinSlotRange.spec.entry m a)
    (hReadPerm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m a p → canRead p 1 = true)
    (hMemStore : ∀ p, Within a.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED p → mem0 p = m p)
    (hplaced : C1Placed c1Base s0)
    (hImgRead : ∀ q, Within c1Base.toNat 114 q → canRead q 1 = true)
    (hPad114 : canRead (c1Base + 114#64) 1 = true)
    (hPad115 : canRead (c1Base + 115#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = c1Base + BitVec.ofNat 64 off)
    (hmem0 : s0.mem = mem0)
    (ha0 : s0.reg 10#5 = addr a.store)
    (ha1 : s0.reg 11#5 = addr a.slot)
    (ha2 : s0.reg 12#5 = addr a.slot_range)
    (ha3 : s0.reg 13#5 = addr a.current_time_ms)
    (hsrc : s0.reg srcReg = BitVec.ofNat 64 srcVal)
    (hsp : s0.reg 2#5 = spVal)
    (hra : s0.reg 1#5 = raRet) (_hraEven : raRet.toNat % 2 = 0)
    (presReg : Nat → Addr) (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = presReg r) :
    let disp := Lantern.Reference.IsWithinSlotRange.disparity m a
    ∃ mOut sOut seg,
      sOut.pc = c1Base + BitVec.ofNat 64 (off + 14) ∧
      sOut.mem = mem0 ∧
      sOut.reg 10#5 = addr a.store ∧
      sOut.reg 11#5 = addr a.slot ∧
      sOut.reg 12#5 = addr a.slot_range ∧
      sOut.reg 13#5 = addr a.current_time_ms ∧
      sOut.reg srcReg = BitVec.ofNat 64 srcVal ∧
      sOut.reg 14#5 = s0.reg 14#5 ∧
      sOut.reg 15#5 = BitVec.ofNat 64 (c1_satWithDisp srcVal disp) ∧
      sOut.reg 2#5 = spVal ∧
      sOut.reg 1#5 = raRet ∧
      (∀ r ∈ lp64dPreservedRegs, sOut.reg (BitVec.ofNat 5 r) = presReg r) ∧
      (∀ ev ∈ seg, ev.sp = spVal ∧ ev.target = none) ∧
      seg.flatMap Event.accesses = [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      seg.length = (if srcVal + disp < 2 ^ 64 then 3 else 4) ∧
      ScalarBoard mOut ∧
      StateAgrees canRead mOut sOut ∧
      (∀ ms ss evs, SailDWalk canRead 1 mOut sOut ms ss evs →
        SailDWalk canRead 1 m0 s0 ms ss (seg ++ evs)) := by
  intro disp
  have hWin := hplaced.1
  have hfit : Fits a.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED := ent.2.1
  have hfit_nat : a.store + Lantern.Reference.IsWithinSlotRange.STORE_FIXED ≤ 2 ^ 64 := hfit
  have hal_store : a.store % 8 = 0 := ent.1
  have hdisp_lt : disp < 2 ^ 64 := Lantern.Reference.IsWithinSlotRange.disparity_lt m a
  have hdisp_off : Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY = 640 := rfl
  have hsf : Lantern.Reference.IsWithinSlotRange.STORE_FIXED = 2224 := rfl
  have hdisp_fit : Fits (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by unfold Fits; omega
  have hdisp_al : (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) % 8 = 0 := by omega
  have hdisp_perm : ∀ j < 8, canRead (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j) 1 = true :=
    c1_field_perm (canReadFn := (canRead · 1)) ent hReadPerm Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY (by omega)
  have hsrc_ne_15 : srcReg ≠ 15#5 := by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide
  have hsrc_ne_16 : srcReg ≠ 16#5 := by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide
  have hpres_ne : ∀ r ∈ lp64dPreservedRegs, ∀ d : Nat, d ∈ [15, 16] → BitVec.ofNat 5 r ≠ BitVec.ofNat 5 d := by
    decide
  have hadd_disp : s0.reg 10#5 + (640#12 : BitVec 12).signExtend 64 = addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    rw [ha0, show (640#12 : BitVec 12).signExtend 64 = 640#64 from by decide, hdisp_off]
    exact addr_add_nat a.store 640 (by omega)
  have hadd_disp' : s0.reg 10#5 + 640#64 = addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [show (640#12 : BitVec 12).signExtend 64 = 640#64 from by decide] using hadd_disp
  have hread_disp : read64Mem s0.mem (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) = BitVec.ofNat 64 disp := by
    rw [read64Mem_eq_of_within (mem2 := m) (by change 640 + 8 ≤ 2224; omega) hfit (fun q hq => by rw [hmem0]; exact hMemStore q hq)]
    exact read64Mem_eq_ofNat_u64At m _ hdisp_fit
  -- Step 0: ld a6, 640(a0)
  have hld_w : c1Word off = 0x28053803#32 := by rcases hoff with rfl | rfl; exact c1_lw_1c; exact c1_lw_58
  have hld_nrvc : isRVC (c1Half off) = false := by rcases hoff with rfl | rfl; exact c1_not_rvc_1c; exact c1_not_rvc_58
  obtain ⟨m1, hm1, hb1, hag1⟩ := c1_step_ld_field m0 s0 c1Base off (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x28053803#32 hld_w hld_nrvc 640#12 c1_i_ld_disp rfl
    (c1_dec_ld_disp m0 hboard0) (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) hdisp_fit hdisp_al hadd_disp
    hagree0 hboard0 hplaced hImgRead hPad114 hPad115 hrw hpc0 hdisp_perm
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 c1_i_ld_disp := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 16#5 (read64Mem s0.mem (addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))) := by
    rw [hs1, cpuStep_c1_ld_disp, hadd_disp']
  have hag1' : StateAgrees canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = c1Base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs1_mem : s1.mem = mem0 := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_pl : C1Placed c1Base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.slot := by rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = addr a.slot_range := by rw [hs1_def, cpuPut_reg]; simp [ha2]
  have hs1_a3 : s1.reg 13#5 = addr a.current_time_ms := by rw [hs1_def, cpuPut_reg]; simp [ha3]
  have hs1_src : s1.reg srcReg = BitVec.ofNat 64 srcVal := by
    rw [hs1_def, c1_cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide) hsrc_ne_16, cpuAdvance_reg, hsrc]
  have hs1_a4 : s1.reg 14#5 = s0.reg 14#5 := by rw [hs1_def, cpuPut_reg]; simp
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 disp := by
    rw [hs1_def, cpuPut_reg]; simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hread_disp]
  have hs1_sp : s1.reg 2#5 = spVal := by rw [hs1_def, cpuPut_reg]; simp [hsp]
  have hs1_ra : s1.reg 1#5 = raRet := by rw [hs1_def, cpuPut_reg]; simp [hra]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = presReg r := by
    intro r hr; rw [hs1_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
      (hpres_ne r hr 16 (by simp)), cpuAdvance_reg, hpres r hr]
  -- Step 1: add a5, srcReg, a6
  let inst_add := if off = 0x1c then c1_i_add_15_13 else c1_i_add_15_14
  have hadd_w : c1Word (off + 4) = if off = 0x1c then 0x010687b3#32 else 0x010707b3#32 := by
    rcases hoff with rfl | rfl; exact c1_lw_20; exact c1_lw_5c
  have hadd_nrvc : isRVC (c1Half (off + 4)) = false := by
    rcases hoff with rfl | rfl; exact c1_not_rvc_20; exact c1_not_rvc_5c
  have hadd_inst : inst_add = .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx srcReg, .Regidx 15#5, .ADD)) := by
    rcases hoff with rfl | rfl <;> simp [inst_add, hsrcReg]
  have hadd_dec : (ext_decode (if off = 0x1c then 0x010687b3#32 else 0x010707b3#32)).run m1 = .ok inst_add m1 := by
    rcases hoff with rfl | rfl; exact c1_dec_add_15_13 m1 hb1; exact c1_dec_add_15_14 m1 hb1
  obtain ⟨m2, hm2, hb2, hag2⟩ := c1_step_add m1 s1 c1Base (off + 4) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) _ hadd_w hadd_nrvc 16#5 srcReg 15#5 inst_add hadd_inst hadd_dec
    hag1' hb1 hs1_pl hImgRead hPad114 hPad115 hpc1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 inst_add := ⟨_, rfl⟩
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 15#5 (s1.reg srcReg + s1.reg 16#5) := by
    rcases hoff with rfl | rfl
    · rw [hs2]; simp [inst_add, hsrcReg, cpuStep_c1_add_15_13]
    · rw [hs2]; simp [inst_add, hsrcReg, cpuStep_c1_add_15_14]
  have hag2' : StateAgrees canRead m2 s2 := by rw [hs2_def]; exact hag2
  have hpc2 : s2.pc = c1Base + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hpc1]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
  have hs2_mem : s2.mem = mem0 := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : C1Placed c1Base s2 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs2_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_def, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.slot := by rw [hs2_def, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = addr a.slot_range := by rw [hs2_def, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = addr a.current_time_ms := by rw [hs2_def, cpuPut_reg]; simp [hs1_a3]
  have hs2_src : s2.reg srcReg = BitVec.ofNat 64 srcVal := by
    rw [hs2_def, c1_cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide) hsrc_ne_15, cpuAdvance_reg, hs1_src]
  have hs2_a4 : s2.reg 14#5 = s0.reg 14#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_a4]
  have hs2_a5 : s2.reg 15#5 = BitVec.ofNat 64 (srcVal + disp) := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((15#5 : Reg) = 0) by decide, ↓reduceIte, hs1_src, hs1_a6, ← BitVec.ofNat_add]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 disp := by rw [hs2_def, cpuPut_reg]; simp [hs1_a6]
  have hs2_sp : s2.reg 2#5 = spVal := by rw [hs2_def, cpuPut_reg]; simp [hs1_sp]
  have hs2_ra : s2.reg 1#5 = raRet := by rw [hs2_def, cpuPut_reg]; simp [hs1_ra]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = presReg r := by
    intro r hr; rw [hs2_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
      (hpres_ne r hr 15 (by simp)), cpuAdvance_reg, hs1_pres r hr]
  -- Step 2: bgeu a5, a6, +6
  have hbge_w : c1Word (off + 8) = 0x0107f363#32 := by rcases hoff with rfl | rfl; exact c1_lw_24; exact c1_lw_60
  have hbge_nrvc : isRVC (c1Half (off + 8)) = false := by rcases hoff with rfl | rfl; exact c1_not_rvc_24; exact c1_not_rvc_60
  obtain ⟨m3, hm3, hb3, hag3⟩ := c1_step_bgeu m2 s2 c1Base (off + 8) (by rcases hoff with rfl | rfl <;> decide)
    (by rcases hoff with rfl | rfl <;> decide) 0x0107f363#32 hbge_w hbge_nrvc 15#5 c1_i_bgeu_15 rfl
    (c1_dec_bgeu_15 m2 hb2) hag2' hb2 hs2_pl hImgRead hPad114 hPad115 hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 c1_i_bgeu_15 := ⟨_, rfl⟩
  have hag3' : StateAgrees canRead m3 s3 := by rw [hs3, cpuStep_c1_bgeu_15]; exact hag3
  have hev0_acc : dataAccessesAt s0 c1_i_ld_disp = [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    simp [dataAccessesAt, hadd_disp']
  have hev1_acc : dataAccessesAt s1 inst_add = [] := by
    rcases hoff with rfl | rfl <;> simp [inst_add, dataAccessesAt]
  have hev2_acc : dataAccessesAt s2 c1_i_bgeu_15 = [] := rfl
  by_cases hno : srcVal + disp < 2 ^ 64
  · have hge : (s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat := by
      rw [hs2_a6, hs2_a5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdisp_lt, Nat.mod_eq_of_lt hno]; omega
    have hs3_eq : s3 = { s2 with pc := s2.pc + 6#64 } := by rw [hs3, cpuStep_c1_bgeu_15]; simp only [hge, ↓reduceIte]
    have hpc3 : s3.pc = c1Base + BitVec.ofNat 64 (off + 14) := by
      rw [hs3_eq, hpc2]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs3_mem : s3.mem = mem0 := by rw [hs3_eq, hs2_mem]
    have hsat : c1_satWithDisp srcVal disp = srcVal + disp := by unfold c1_satWithDisp; omega
    let seg : List Event :=
      [mkEvent s0 c1_i_ld_disp,
       mkEvent s1 inst_add,
       mkEvent s2 c1_i_bgeu_15]
    refine ⟨m3, s3, seg, hpc3, hs3_mem, by rw [hs3_eq]; exact hs2_a0, by rw [hs3_eq]; exact hs2_a1,
      by rw [hs3_eq]; exact hs2_a2, by rw [hs3_eq]; exact hs2_a3,
      by rw [hs3_eq]; exact hs2_src, by rw [hs3_eq]; exact hs2_a4, by rw [hs3_eq]; change s2.reg 15#5 = _; rw [hs2_a5, hsat],
      by rw [hs3_eq]; exact hs2_sp, by rw [hs3_eq]; exact hs2_ra,
      fun r hr => by rw [hs3_eq]; exact hs2_pres r hr,
      fun ev hev => by
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl <;> rcases hoff with rfl | rfl <;> simp [mkEvent, targetAt, inst_add, hsp, hs1_sp, hs2_sp],
      by simp [seg, mkEvent, hev0_acc, hev1_acc, hev2_acc],
      by simp [seg, mkEvent, hno], hb3, hag3', fun ms ss evs hwalk => ?_⟩
    simp only [seg, List.cons_append, List.nil_append]
    exact SailDWalk.step rfl rfl hm1 hs1 hag1' (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2' (SailDWalk.step rfl rfl hm3 hs3 hag3' hwalk))
  · have hlt : ¬((s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat) := by
      rw [hs2_a6, hs2_a5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
      have heq_m : (srcVal + disp) % 2 ^ 64 = srcVal + disp - 2 ^ 64 := by omega
      rw [heq_m]; omega
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3, cpuStep_c1_bgeu_15]; simp only [hlt, ↓reduceIte]
    have hpc3 : s3.pc = c1Base + BitVec.ofNat 64 (off + 12) := by
      rw [hs3_eq, cpuAdvance_pc, hpc2]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs3_mem : s3.mem = mem0 := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_pl : C1Placed c1Base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuAdvance_reg, hs2_a0]
    have hs3_a1 : s3.reg 11#5 = addr a.slot := by rw [hs3_eq, cpuAdvance_reg, hs2_a1]
    have hs3_a2 : s3.reg 12#5 = addr a.slot_range := by rw [hs3_eq, cpuAdvance_reg, hs2_a2]
    have hs3_a3 : s3.reg 13#5 = addr a.current_time_ms := by rw [hs3_eq, cpuAdvance_reg, hs2_a3]
    have hs3_src : s3.reg srcReg = BitVec.ofNat 64 srcVal := by rw [hs3_eq, cpuAdvance_reg, hs2_src]
    have hs3_a4 : s3.reg 14#5 = s0.reg 14#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_a4]
    have hs3_sp : s3.reg 2#5 = spVal := by rw [hs3_eq, cpuAdvance_reg, hs2_sp]
    have hs3_ra : s3.reg 1#5 = raRet := by rw [hs3_eq, cpuAdvance_reg, hs2_ra]
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs3_eq, cpuAdvance_reg, hs2_pres r hr]
    -- Step 3: c.li a5, -1
    have hcli_h : c1Half (off + 12) = 0x57fd#16 := by rcases hoff with rfl | rfl; exact c1_lh_28; exact c1_lh_64
    obtain ⟨m4, hm4, hb4, hag4⟩ := c1_step_cli_neg1 m3 s3 c1Base (off + 12) (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) 0x57fd#16 hcli_h c1_rvc_28 15#5 c1_i_cli_15 rfl
      (c1_dec_cli_15 m3 hb3) hag3' hb3 hs3_pl hImgRead hPad114 hPad115 hpc3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 c1_i_cli_15 := ⟨_, rfl⟩
    have hag4' : StateAgrees canRead m4 s4 := hs4 ▸ hag4
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 15#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by rw [hs4, cpuStep_c1_cli_15]
    have hpc4 : s4.pc = c1Base + BitVec.ofNat 64 (off + 14) := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hpc3]; exact c1_pc_add_off hWin (by rcases hoff with rfl | rfl <;> decide)
    have hs4_mem : s4.mem = mem0 := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_def, cpuPut_reg]; simp [hs3_a2]
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_def, cpuPut_reg]; simp [hs3_a3]
    have hs4_src : s4.reg srcReg = BitVec.ofNat 64 srcVal := by
      rw [hs4_def, c1_cpuPut_reg_ne _ (by rcases hoff with rfl | rfl <;> rw [hsrcReg] <;> decide) hsrc_ne_15, cpuAdvance_reg, hs3_src]
    have hs4_a4 : s4.reg 14#5 = s0.reg 14#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_a4]
    have hs4_a5 : s4.reg 15#5 = BitVec.ofNat 64 (c1_satWithDisp srcVal disp) := by
      have hsat : c1_satWithDisp srcVal disp = 2 ^ 64 - 1 := by unfold c1_satWithDisp; omega
      rw [hs4_def, cpuPut_reg, hsat]; rfl
    have hs4_sp : s4.reg 2#5 = spVal := by rw [hs4_def, cpuPut_reg]; simp [hs3_sp]
    have hs4_ra : s4.reg 1#5 = raRet := by rw [hs4_def, cpuPut_reg]; simp [hs3_ra]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs4_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
        (hpres_ne r hr 15 (by simp)), cpuAdvance_reg, hs3_pres r hr]
    have hev3_acc : dataAccessesAt s3 c1_i_cli_15 = [] := rfl
    let seg : List Event :=
      [mkEvent s0 c1_i_ld_disp,
       mkEvent s1 inst_add,
       mkEvent s2 c1_i_bgeu_15,
       mkEvent s3 c1_i_cli_15]
    refine ⟨m4, s4, seg, hpc4, hs4_mem, hs4_a0, hs4_a1, hs4_a2, hs4_a3, hs4_src, hs4_a4, hs4_a5, hs4_sp, hs4_ra, hs4_pres,
      fun ev hev => by
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl <;> rcases hoff with rfl | rfl <;> simp [mkEvent, targetAt, inst_add, hsp, hs1_sp, hs2_sp, hs3_sp],
      by simp [seg, mkEvent, hev0_acc, hev1_acc, hev2_acc, hev3_acc],
      by simp [seg, mkEvent, hno], hb4, hag4', fun ms ss evs hwalk => ?_⟩
    simp only [seg, List.cons_append, List.nil_append]
    exact SailDWalk.step rfl rfl hm1 hs1 hag1' (SailDWalk.step (by rcases hoff with rfl | rfl <;> rfl) (by rcases hoff with rfl | rfl <;> rfl) hm2 hs2 hag2' (SailDWalk.step rfl rfl hm3 hs3 hag3'
      (SailDWalk.step rfl rfl hm4 hs4 hag4' hwalk)))

private theorem c1_ret_exec
    (canRead : Addr → Nat → Bool) (c1Base raRet spVal : Addr) (mem0 : Lantern.Reference.Memory)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args)
    (retVal : BitVec 64) (offMov : Nat)
    (hw : retVal = 1#64 ∧ offMov = 0x6a ∨ retVal = 0#64 ∧ offMov = 0x6e)
    (s0 : CPU) (m0 : SailMachine)
    (_hReadPerm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m a p → canRead p 1 = true)
    (_hMemStore : ∀ p, Within a.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED p → mem0 p = m p)
    (hplaced : C1Placed c1Base s0)
    (hImgRead : ∀ q, Within c1Base.toNat 114 q → canRead q 1 = true)
    (hPad114 : canRead (c1Base + 114#64) 1 = true)
    (hPad115 : canRead (c1Base + 115#64) 1 = true)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = c1Base + BitVec.ofNat 64 offMov)
    (hmem0 : s0.mem = mem0)
    (hsp : s0.reg 2#5 = spVal)
    (hra : s0.reg 1#5 = raRet) (hraEven : raRet.toNat % 2 = 0)
    (presReg : Nat → Addr) (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = presReg r) :
    ∃ mf sf evs,
      (∀ mFinal sFinal evPost,
        SailDWalk canRead 0 mf sf mFinal sFinal evPost →
        SailDWalk canRead 1 m0 s0 mFinal sFinal (evs ++ evPost)) ∧
      ScalarBoard mf ∧
      StateAgrees canRead mf sf ∧
      sf.pc = raRet ∧
      sf.mem = mem0 ∧
      (sf.reg 10#5).toNat = retVal.toNat ∧
      sf.reg 2#5 = spVal ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = presReg r) ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.sp = spVal ∧ ev.target = none) := by
  have hWin := hplaced.1
  let imm6 : BitVec 6 := if offMov = 0x6a then 1#6 else 0#6
  let imm12 : BitVec 12 := if offMov = 0x6a then 1#12 else 0#12
  let hw16 : BitVec 16 := if offMov = 0x6a then 0x4505#16 else 0x4501#16
  let inst_li := if offMov = 0x6a then c1_i_cli_10_1 else c1_i_cli_10_0
  have hlh : c1Half offMov = hw16 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact c1_lh_6a; exact c1_lh_6e
  have hrvc : isRVC hw16 = true := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact c1_rvc_6a; exact c1_rvc_6e
  have himm_eq : imm6.signExtend 12 = imm12 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hv : imm12.signExtend 64 = retVal := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hinst : inst_li = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)) := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hdec : (ext_decode_compressed hw16).run m0 = .ok inst_li m0 := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact c1_dec_cli_10_1 m0 hboard0; exact c1_dec_cli_10_0 m0 hboard0
  obtain ⟨m1, hm1, hb1, hag1⟩ := c1_step_cli_10 m0 s0 c1Base offMov
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    hw16 hlh hrvc imm6 imm12 retVal himm_eq hv inst_li hinst hdec hagree0 hboard0 hplaced
    hImgRead hPad114 hPad115 hpc0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 inst_li := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 10#5 retVal := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hs1]; rfl
    · rw [hs1]; rfl
  have hag1' : StateAgrees canRead m1 s1 := by rw [hs1_def]; exact hag1
  have hpc1 : s1.pc = c1Base + BitVec.ofNat 64 (offMov + 2) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0]; exact c1_pc_add_off hWin (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hs1_mem : s1.mem = mem0 := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_pl : C1Placed c1Base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = retVal := by rw [hs1_def, cpuPut_reg]; rfl
  have hs1_sp : s1.reg 2#5 = spVal := by rw [hs1_def, cpuPut_reg]; simp [hsp]
  have hs1_ra : s1.reg 1#5 = raRet := by rw [hs1_def, cpuPut_reg]; simp [hra]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact hraEven
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = presReg r := by
    intro r hr; rw [hs1_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
      (c1_lp64d_ne_10 r hr),
      cpuAdvance_reg, hpres r hr]
  -- Step: c.jr ra
  have hjr_h : c1Half (offMov + 2) = 0x8082#16 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact c1_lh_6c; exact c1_lh_70
  obtain ⟨mf, hm2, hb2, hag2⟩ := c1_step_jr m1 s1 c1Base (offMov + 2)
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    hjr_h hag1' hb1 hs1_pl hImgRead hPad114 hPad115 hpc1 hs1_ra_even
  obtain ⟨sf, hsf⟩ : ∃ sf, sf = cpuStep s1 c1_i_jr := ⟨_, rfl⟩
  have hag2' : StateAgrees canRead mf sf := hsf ▸ hag2
  have hsf_def : sf = { s1 with pc := s1.reg 1#5 } := by rw [hsf, cpuStep_c1_jr]
  have hev1_acc : dataAccessesAt s0 inst_li = [] := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hev2_acc : dataAccessesAt s1 c1_i_jr = [] := rfl
  let evs : List Event :=
    [mkEvent s0 inst_li, mkEvent s1 c1_i_jr]
  have hnc_li : isCall inst_li = false := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hnr_li : isRet inst_li = false := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine ⟨mf, sf, evs, ?_, hb2, hag2', by rw [hsf_def, hs1_ra], by rw [hsf_def, hs1_mem],
    by rw [hsf_def]; change (s1.reg 10#5).toNat = _; rw [hs1_a0], by rw [hsf_def]; exact hs1_sp, ?_, ?_, rfl, ?_⟩
  · intro mFinal sFinal evPost hPost
    exact SailDWalk.step hnc_li hnr_li hm1 hs1 hag1' (SailDWalk.ret rfl hm2 hsf hag2' hPost)
  · intro r hr; rw [hsf_def]; exact hs1_pres r hr
  · simp [evs, mkEvent, hev1_acc, hev2_acc]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp [mkEvent, hsp, hs1_sp, targetAt] <;>
      (try rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

private def c1SlotTimeAcc (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) (sVal : Nat) : List DataAccess :=
  if sVal * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a < 2 ^ 64 then
    [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS), 8⟩,
     ⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_GENESIS_TIME_MS), 8⟩]
  else
    [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_SLOT_DURATION_MS), 8⟩]

private def c1SlotTimeLen (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) (sVal : Nat) : Nat :=
  if sVal * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a < 2 ^ 64 then
    if sVal * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a < 2 ^ 64 then 7 else 8
  else 5

private def c1Accesses (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) : List DataAccess :=
  let dur := Lantern.Reference.IsWithinSlotRange.slotDurationMs m a
  let gen := Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a
  let disp := Lantern.Reference.IsWithinSlotRange.disparity m a
  if a.current_time_ms + disp < a.slot * dur + gen ∨
      2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then
    c1SlotTimeAcc m a a.slot ++
      [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]
  else
    c1SlotTimeAcc m a a.slot ++
      [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
      c1SlotTimeAcc m a (a.slot + a.slot_range + 1) ++
      [⟨false, addr (a.store + Lantern.Reference.IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]

private def c1Steps (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) : Nat :=
  let dur := Lantern.Reference.IsWithinSlotRange.slotDurationMs m a
  let gen := Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a
  let disp := Lantern.Reference.IsWithinSlotRange.disparity m a
  if a.current_time_ms + disp < a.slot * dur + gen then
    c1SlotTimeLen m a a.slot + 3 + 1 + 2
  else if 2 ^ 64 ≤ a.slot + a.slot_range then
    c1SlotTimeLen m a a.slot + 3 + 3 + 2
  else if 2 ^ 64 ≤ a.slot + a.slot_range + 1 then
    c1SlotTimeLen m a a.slot + 3 + 5 + 2
  else
    c1SlotTimeLen m a a.slot + 3 + 5 + c1SlotTimeLen m a (a.slot + a.slot_range + 1) +
      (if c1_satSlotTime m a (a.slot + a.slot_range + 1) + disp < 2 ^ 64 then 3 else 4) + 3

private theorem c1SlotTimeLen_le (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) (sVal : Nat) :
    c1SlotTimeLen m a sVal ≤ 8 := by
  unfold c1SlotTimeLen
  split
  · split <;> omega
  · omega

private theorem c1Steps_le (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args) :
    c1Steps m a ≤ 31 := by
  unfold c1Steps
  dsimp only
  have h1 := c1SlotTimeLen_le m a a.slot
  have h2 := c1SlotTimeLen_le m a (a.slot + a.slot_range + 1)
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem c1_exec
    (canRead : Addr → Nat → Bool) (c1Base raRet spVal : Addr) (mem0 : Lantern.Reference.Memory)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.IsWithinSlotRange.Args)
    (s0 : CPU) (m0 : SailMachine)
    (ent : Lantern.Reference.IsWithinSlotRange.spec.entry m a)
    (hReadPerm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m a p → canRead p 1 = true)
    (hMemStore : ∀ p, Within a.store Lantern.Reference.IsWithinSlotRange.STORE_FIXED p → mem0 p = m p)
    (hplaced : C1Placed c1Base s0)
    (hImgRead : ∀ q, Within c1Base.toNat 114 q → canRead q 1 = true)
    (hPad114 : canRead (c1Base + 114#64) 1 = true)
    (hPad115 : canRead (c1Base + 115#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = c1Base) (hmem0 : s0.mem = mem0)
    (ha0 : s0.reg 10#5 = addr a.store)
    (ha1 : s0.reg 11#5 = addr a.slot)
    (ha2 : s0.reg 12#5 = addr a.slot_range)
    (ha3 : s0.reg 13#5 = addr a.current_time_ms)
    (hsp : s0.reg 2#5 = spVal)
    (hra : s0.reg 1#5 = raRet) (hraEven : raRet.toNat % 2 = 0)
    (presReg : Nat → Addr) (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = presReg r) :
    ∃ mf sf evs,
      (∀ mFinal sFinal evPost,
        SailDWalk canRead 0 mf sf mFinal sFinal evPost →
        SailDWalk canRead 1 m0 s0 mFinal sFinal (evs ++ evPost)) ∧
      ScalarBoard mf ∧
      StateAgrees canRead mf sf ∧
      sf.pc = raRet ∧
      sf.mem = mem0 ∧
      (sf.reg 10#5).toNat = Lantern.Reference.IsWithinSlotRange.expectedFlag m a ∧
      sf.reg 2#5 = spVal ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = presReg r) ∧
      evs.flatMap Event.accesses = c1Accesses m a ∧
      evs.length = c1Steps m a ∧
      (∀ ev ∈ evs, ev.sp = spVal ∧ ev.target = none) := by
  let dur := Lantern.Reference.IsWithinSlotRange.slotDurationMs m a
  let gen := Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a
  let disp := Lantern.Reference.IsWithinSlotRange.disparity m a
  obtain ⟨_, _hfit, hslot_lt, hrange_lt, hcur_lt, hdur_pos, hclk_lt⟩ := id ent
  have hWin := hplaced.1
  have hexp_eq : Lantern.Reference.IsWithinSlotRange.expectedFlag m a =
      if Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat m a then 1 else 0 :=
    Lantern.Reference.IsWithinSlotRange.expectedFlag_eq m a hslot_lt hrange_lt hcur_lt
  have hpc0' : s0.pc = c1Base + BitVec.ofNat 64 0 := by rw [hpc0, BitVec.add_zero]
  -- Phase 1: slotTime(slot)
  obtain ⟨m1, s1, seg1, hpc1, hs1_mem, hs1_a0, hs1_a1, hs1_a2, hs1_a3, hs1_a4, hs1_sp, hs1_ra, hs1_pres,
    hev1, hacc1, hlen1, hb1, hag1, hlift1⟩ :=
    c1_slotTime_exec canRead c1Base raRet spVal mem0 m a 0 (Or.inl rfl) 11#5 rfl a.slot hslot_lt s0 m0
      ent hReadPerm hMemStore hplaced hImgRead hPad114 hPad115 hrw hboard0 hagree0 hpc0' hmem0
      ha0 ha1 ha1 ha2 ha3 hsp hra hraEven presReg hpres
  have hs1_pl : C1Placed c1Base s1 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs1_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  -- Phase 2: withDisp(current_time_ms)
  obtain ⟨m2, s2, seg2, hpc2, hs2_mem, hs2_a0, hs2_a1, hs2_a2, hs2_a3, _, hs2_a4_eq, hs2_a5, hs2_sp, hs2_ra, hs2_pres,
    hev2, hacc2, hlen2, hb2, hag2, hlift2⟩ :=
    c1_withDisp_exec canRead c1Base raRet spVal mem0 m a 0x1c (Or.inl rfl) 13#5 rfl a.current_time_ms hcur_lt s1 m1
      ent hReadPerm hMemStore hs1_pl hImgRead hPad114 hPad115 hrw hb1 hag1 hpc1 hs1_mem
      hs1_a0 hs1_a1 hs1_a2 hs1_a3 hs1_a3 hs1_sp hs1_ra hraEven presReg hs1_pres
  have hs2_a4 : s2.reg 14#5 = BitVec.ofNat 64 (c1_satSlotTime m a a.slot) := by rw [hs2_a4_eq, hs1_a4]
  have hs2_pl : C1Placed c1Base s2 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs2_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
  have hclk64 : a.current_time_ms + disp < 2 ^ 64 := by omega
  have hclk64' : a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a < 2 ^ 64 := hclk64
  have hlen2_3 : seg2.length = 3 := by rw [hlen2]; simp only [eq_true hclk64', ↓reduceIte]
  have hs2_a5_val : s2.reg 15#5 = BitVec.ofNat 64 (a.current_time_ms + disp) := by
    rw [hs2_a5, show c1_satWithDisp a.current_time_ms disp = a.current_time_ms + disp by unfold c1_satWithDisp; omega]
  -- Step 0x2a: bltu a5, a4, 0x6e (+68)
  obtain ⟨m3, hm3, hb3, hag3⟩ := c1_step_bltu m2 s2 c1Base 0x2a (by decide) (by decide)
    0x04e7e263#32 c1_lw_2a c1_not_rvc_2a 68#13 14#5 15#5 c1_i_bltu_15_14 rfl (by decide)
    (c1_dec_bltu_15_14 m2 hb2) hag2 hb2 hs2_pl hImgRead hPad114 hPad115 hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 c1_i_bltu_15_14 := ⟨_, rfl⟩
  have hag3' : StateAgrees canRead m3 s3 := by rw [hs3, cpuStep_c1_bltu_15_14]; exact hag3
  have hev2a_acc : dataAccessesAt s2 c1_i_bltu_15_14 = [] := rfl
  have hcmp1_iff : (s2.reg 15#5).toNat < (s2.reg 14#5).toNat ↔ a.current_time_ms + disp < a.slot * dur + gen := by
    rw [hs2_a5_val, hs2_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hclk64, Nat.mod_eq_of_lt (c1_satSlotTime_lt m a a.slot)]
    dsimp only [dur, gen]; unfold c1_satSlotTime
    omega
  by_cases hfut : a.current_time_ms + disp < a.slot * dur + gen
  · have hlt : (s2.reg 15#5).toNat < (s2.reg 14#5).toNat := hcmp1_iff.mpr hfut
    have hs3_eq : s3 = { s2 with pc := s2.pc + 68#64 } := by rw [hs3, cpuStep_c1_bltu_15_14]; simp only [hlt, ↓reduceIte]
    have hpc3 : s3.pc = c1Base + BitVec.ofNat 64 0x6e := by
      rw [hs3_eq, hpc2]; exact c1_pc_add_off hWin (by decide)
    have hs3_mem : s3.mem = mem0 := by rw [hs3_eq, hs2_mem]
    have hs3_pl : C1Placed c1Base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs3_sp : s3.reg 2#5 = spVal := by rw [hs3_eq]; exact hs2_sp
    have hs3_ra : s3.reg 1#5 = raRet := by rw [hs3_eq]; exact hs2_ra
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs3_eq]; exact hs2_pres r hr
    obtain ⟨mf, sf, evsR, hwalkR, hbR, hagR, hpcR, hmemR, ha0R, hspR, hpresR, haccR, hlenR, hevR⟩ :=
      c1_ret_exec canRead c1Base raRet spVal mem0 m a 0#64 0x6e (Or.inr ⟨rfl, rfl⟩) s3 m3 hReadPerm hMemStore
        hs3_pl hImgRead hPad114 hPad115 hb3 hag3' hpc3 hs3_mem hs3_sp hs3_ra hraEven presReg hs3_pres
    let ev2a : Event := mkEvent s2 c1_i_bltu_15_14
    let evs := seg1 ++ seg2 ++ [ev2a] ++ evsR
    have hfut' : a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
        a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a := hfut
    have hexp0 : Lantern.Reference.IsWithinSlotRange.expectedFlag m a = 0 := by
      rw [hexp_eq]
      have hnw : Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat m a = false := by
        unfold Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat; simp only [decide_eq_false_iff_not]; omega
      rw [hnw]; rfl
    refine ⟨mf, sf, evs, ?_, hbR, hagR, hpcR, hmemR, by rw [ha0R, hexp0]; rfl, hspR, hpresR, ?_, ?_, ?_⟩
    · intro mFinal sFinal evPost hPost
      rw [show evs ++ evPost = seg1 ++ (seg2 ++ (ev2a :: (evsR ++ evPost))) by simp [evs, List.append_assoc]]
      exact hlift1 _ _ _ (hlift2 _ _ _ (SailDWalk.step rfl rfl hm3 hs3 hag3' (hwalkR _ _ _ hPost)))
    · unfold c1Accesses c1SlotTimeAcc
      simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ev2a, mkEvent, hev2a_acc, hacc1, hacc2, haccR, eq_true (Or.inl hfut'), ↓reduceIte]
    · unfold c1Steps c1SlotTimeLen
      simp [evs, hlen1, hlen2_3, hlenR, hfut']
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with ((hev | hev) | rfl) | hev
      · exact hev1 ev hev
      · exact hev2 ev hev
      · exact ⟨hs2_sp, rfl⟩
      · exact hevR ev hev
  · have hnlt : ¬((s2.reg 15#5).toNat < (s2.reg 14#5).toNat) := fun h => hfut (hcmp1_iff.mp h)
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3, cpuStep_c1_bltu_15_14]; simp only [hnlt, ↓reduceIte]
    have hpc3 : s3.pc = c1Base + BitVec.ofNat 64 0x2e := by
      rw [hs3_eq, cpuAdvance_pc, hpc2]; exact c1_pc_add_off hWin (by decide)
    have hs3_mem : s3.mem = mem0 := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_pl : C1Placed c1Base s3 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs3_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuAdvance_reg, hs2_a0]
    have hs3_a1 : s3.reg 11#5 = addr a.slot := by rw [hs3_eq, cpuAdvance_reg, hs2_a1]
    have hs3_a2 : s3.reg 12#5 = addr a.slot_range := by rw [hs3_eq, cpuAdvance_reg, hs2_a2]
    have hs3_a3 : s3.reg 13#5 = addr a.current_time_ms := by rw [hs3_eq, cpuAdvance_reg, hs2_a3]
    have hs3_sp : s3.reg 2#5 = spVal := by rw [hs3_eq, cpuAdvance_reg, hs2_sp]
    have hs3_ra : s3.reg 1#5 = raRet := by rw [hs3_eq, cpuAdvance_reg, hs2_ra]
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs3_eq, cpuAdvance_reg, hs2_pres r hr]
    -- Step 0x2e: add t0, a1, a2
    obtain ⟨m4, hm4, hb4, hag4⟩ := c1_step_add m3 s3 c1Base 0x2e (by decide) (by decide)
      0x00c582b3#32 c1_lw_2e c1_not_rvc_2e 12#5 11#5 5#5 c1_i_add_5 rfl (c1_dec_add_5 m3 hb3)
      hag3' hb3 hs3_pl hImgRead hPad114 hPad115 hpc3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 c1_i_add_5 := ⟨_, rfl⟩
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 5#5 (s3.reg 11#5 + s3.reg 12#5) := by rw [hs4, cpuStep_c1_add_5]
    have hag4' : StateAgrees canRead m4 s4 := by rw [hs4_def]; exact hag4
    have hpc4 : s4.pc = c1Base + BitVec.ofNat 64 0x32 := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hpc3]; exact c1_pc_add_off hWin (by decide)
    have hs4_mem : s4.mem = mem0 := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : C1Placed c1Base s4 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs4_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.slot := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr a.slot_range := by rw [hs4_def, cpuPut_reg]; simp [hs3_a2]
    have hs4_a3 : s4.reg 13#5 = addr a.current_time_ms := by rw [hs4_def, cpuPut_reg]; simp [hs3_a3]
    have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range) := by
      rw [hs4_def, cpuPut_reg]
      simp only [show ¬((5#5 : Reg) = 0) by decide, ↓reduceIte, hs3_a1, hs3_a2, addr, ← BitVec.ofNat_add]
    have hs4_sp : s4.reg 2#5 = spVal := by rw [hs4_def, cpuPut_reg]; simp [hs3_sp]
    have hs4_ra : s4.reg 1#5 = raRet := by rw [hs4_def, cpuPut_reg]; simp [hs3_ra]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = presReg r := by
      intro r hr; rw [hs4_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
        (c1_lp64d_ne_5 r hr), cpuAdvance_reg, hs3_pres r hr]
    have hev2e_acc : dataAccessesAt s3 c1_i_add_5 = [] := rfl
    -- Step 0x32: bltu t0, a1, 0x6a (+56)
    obtain ⟨m5, hm5, hb5, hag5⟩ := c1_step_bltu m4 s4 c1Base 0x32 (by decide) (by decide)
      0x02b2ec63#32 c1_lw_32 c1_not_rvc_32 56#13 11#5 5#5 c1_i_bltu_5_11 rfl (by decide)
      (c1_dec_bltu_5_11 m4 hb4) hag4' hb4 hs4_pl hImgRead hPad114 hPad115 hpc4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 c1_i_bltu_5_11 := ⟨_, rfl⟩
    have hag5' : StateAgrees canRead m5 s5 := by rw [hs5, cpuStep_c1_bltu_5_11]; exact hag5
    have hev32_acc : dataAccessesAt s4 c1_i_bltu_5_11 = [] := rfl
    by_cases hov_sr : 2 ^ 64 ≤ a.slot + a.slot_range
    · have hlt : (s4.reg 5#5).toNat < (s4.reg 11#5).toNat := by
        rw [hs4_t0, hs4_a1, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]
        have hmod : (a.slot + a.slot_range) % 2 ^ 64 = a.slot + a.slot_range - 2 ^ 64 := by omega
        rw [hmod]; omega
      have hs5_eq : s5 = { s4 with pc := s4.pc + 56#64 } := by rw [hs5, cpuStep_c1_bltu_5_11]; simp only [hlt, ↓reduceIte]
      have hpc5 : s5.pc = c1Base + BitVec.ofNat 64 0x6a := by
        rw [hs5_eq, hpc4]; exact c1_pc_add_off hWin (by decide)
      have hs5_mem : s5.mem = mem0 := by rw [hs5_eq, hs4_mem]
      have hs5_pl : C1Placed c1Base s5 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs5_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
      have hs5_sp : s5.reg 2#5 = spVal := by rw [hs5_eq]; exact hs4_sp
      have hs5_ra : s5.reg 1#5 = raRet := by rw [hs5_eq]; exact hs4_ra
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = presReg r := by
        intro r hr; rw [hs5_eq]; exact hs4_pres r hr
      obtain ⟨mf, sf, evsR, hwalkR, hbR, hagR, hpcR, hmemR, ha0R, hspR, hpresR, haccR, hlenR, hevR⟩ :=
        c1_ret_exec canRead c1Base raRet spVal mem0 m a 1#64 0x6a (Or.inl ⟨rfl, rfl⟩) s5 m5 hReadPerm hMemStore
          hs5_pl hImgRead hPad114 hPad115 hb5 hag5' hpc5 hs5_mem hs5_sp hs5_ra hraEven presReg hs5_pres
      let ev2a : Event := mkEvent s2 c1_i_bltu_15_14
      let ev2e : Event := mkEvent s3 c1_i_add_5
      let ev32 : Event := mkEvent s4 c1_i_bltu_5_11
      let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32] ++ evsR
      have hfut' : ¬(a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
          a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a) := hfut
      have hexp1 : Lantern.Reference.IsWithinSlotRange.expectedFlag m a = 1 := by
        rw [hexp_eq]
        have hmul_ge : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hdur_pos)
        have hw : Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat m a = true := by
          unfold Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat; simp only [decide_eq_true_eq]
          exact ⟨by dsimp only [dur, gen, disp] at hfut; omega, by omega⟩
        rw [hw]; rfl
      refine ⟨mf, sf, evs, ?_, hbR, hagR, hpcR, hmemR, by rw [ha0R, hexp1]; rfl, hspR, hpresR, ?_, ?_, ?_⟩
      · intro mFinal sFinal evPost hPost
        rw [show evs ++ evPost = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: (evsR ++ evPost))) by simp [evs, List.append_assoc]]
        exact hlift1 _ _ _ (hlift2 _ _ _ (SailDWalk.step rfl rfl hm3 hs3 hag3'
          (SailDWalk.step rfl rfl hm4 hs4 hag4' (SailDWalk.step rfl rfl hm5 hs5 hag5' (hwalkR _ _ _ hPost)))))
      · unfold c1Accesses c1SlotTimeAcc
        simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ev2a, ev2e, ev32, mkEvent, hev2a_acc, hev2e_acc, hev32_acc, hacc1, hacc2, haccR,
          eq_true (Or.inr (Or.inl hov_sr)), ↓reduceIte]
      · unfold c1Steps c1SlotTimeLen
        simp [evs, hlen1, hlen2_3, hlenR, hfut', hov_sr]
      · intro ev hev
        simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with ((hev | hev) | rfl | rfl | rfl) | hev
        · exact hev1 ev hev
        · exact hev2 ev hev
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact hevR ev hev
    · have hn_sr : a.slot + a.slot_range < 2 ^ 64 := by omega
      have hnlt : ¬((s4.reg 5#5).toNat < (s4.reg 11#5).toNat) := by
        rw [hs4_t0, hs4_a1, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn_sr, Nat.mod_eq_of_lt hslot_lt]; omega
      have hs5_eq : s5 = cpuAdvance s4 4 := by rw [hs5, cpuStep_c1_bltu_5_11]; simp only [hnlt, ↓reduceIte]
      have hpc5 : s5.pc = c1Base + BitVec.ofNat 64 0x36 := by
        rw [hs5_eq, cpuAdvance_pc, hpc4]; exact c1_pc_add_off hWin (by decide)
      have hs5_mem : s5.mem = mem0 := by rw [hs5_eq, cpuAdvance_mem, hs4_mem]
      have hs5_pl : C1Placed c1Base s5 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs5_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
      have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_eq, cpuAdvance_reg, hs4_a0]
      have hs5_a1 : s5.reg 11#5 = addr a.slot := by rw [hs5_eq, cpuAdvance_reg, hs4_a1]
      have hs5_a2 : s5.reg 12#5 = addr a.slot_range := by rw [hs5_eq, cpuAdvance_reg, hs4_a2]
      have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_eq, cpuAdvance_reg, hs4_a3]
      have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range) := by rw [hs5_eq, cpuAdvance_reg, hs4_t0]
      have hs5_sp : s5.reg 2#5 = spVal := by rw [hs5_eq, cpuAdvance_reg, hs4_sp]
      have hs5_ra : s5.reg 1#5 = raRet := by rw [hs5_eq, cpuAdvance_reg, hs4_ra]
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = presReg r := by
        intro r hr; rw [hs5_eq, cpuAdvance_reg, hs4_pres r hr]
      -- Step 0x36: c.addi t0, 1
      obtain ⟨m6, hm6, hb6, hag6⟩ := c1_step_c_addi_5 m5 s5 c1Base hag5' hb5 hs5_pl hImgRead hPad114 hPad115 hpc5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 c1_i_c_addi_5 := ⟨_, rfl⟩
      have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 5#5 (s5.reg 5#5 + 1#64) := by rw [hs6, cpuStep_c1_c_addi_5]
      have hag6' : StateAgrees canRead m6 s6 := by rw [hs6_def]; exact hag6
      have hpc6 : s6.pc = c1Base + BitVec.ofNat 64 0x38 := by
        rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hpc5]; exact c1_pc_add_off hWin (by decide)
      have hs6_mem : s6.mem = mem0 := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
      have hs6_pl : C1Placed c1Base s6 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs6_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
      have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
      have hs6_a1 : s6.reg 11#5 = addr a.slot := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
      have hs6_a2 : s6.reg 12#5 = addr a.slot_range := by rw [hs6_def, cpuPut_reg]; simp [hs5_a2]
      have hs6_a3 : s6.reg 13#5 = addr a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_a3]
      have hs6_t0 : s6.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by
        rw [hs6_def, cpuPut_reg]
        simp only [show ¬((5#5 : Reg) = 0) by decide, ↓reduceIte, hs5_t0, ← BitVec.ofNat_add]
      have hs6_sp : s6.reg 2#5 = spVal := by rw [hs6_def, cpuPut_reg]; simp [hs5_sp]
      have hs6_ra : s6.reg 1#5 = raRet := by rw [hs6_def, cpuPut_reg]; simp [hs5_ra]
      have hs6_r0 : s6.reg 0#5 = 0#64 := rfl
      have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = presReg r := by
        intro r hr; rw [hs6_def, c1_cpuPut_reg_ne _ (c1_lp64d_ne_0 r hr)
          (c1_lp64d_ne_5 r hr), cpuAdvance_reg, hs5_pres r hr]
      have hev36_acc : dataAccessesAt s5 c1_i_c_addi_5 = [] := rfl
      -- Step 0x38: beqz t0, 0x6a (+50)
      obtain ⟨m7, hm7, hb7, hag7⟩ := c1_step_beq_5 m6 s6 c1Base hag6' hb6 hs6_pl hImgRead hPad114 hPad115 hpc6
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 c1_i_beq_5 := ⟨_, rfl⟩
      have hag7' : StateAgrees canRead m7 s7 := by rw [hs7, cpuStep_c1_beq_5]; exact hag7
      have hev38_acc : dataAccessesAt s6 c1_i_beq_5 = [] := rfl
      by_cases hov_after : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · have heq0 : s6.reg 5#5 = s6.reg 0#5 := by
          have h264 : a.slot + a.slot_range + 1 = 2 ^ 64 := by omega
          rw [hs6_t0, hs6_r0, h264]; decide
        have hs7_eq : s7 = { s6 with pc := s6.pc + 50#64 } := by rw [hs7, cpuStep_c1_beq_5]; simp only [heq0, ↓reduceIte]
        have hpc7 : s7.pc = c1Base + BitVec.ofNat 64 0x6a := by
          rw [hs7_eq, hpc6]; exact c1_pc_add_off hWin (by decide)
        have hs7_mem : s7.mem = mem0 := by rw [hs7_eq, hs6_mem]
        have hs7_pl : C1Placed c1Base s7 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs7_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
        have hs7_sp : s7.reg 2#5 = spVal := by rw [hs7_eq]; exact hs6_sp
        have hs7_ra : s7.reg 1#5 = raRet := by rw [hs7_eq]; exact hs6_ra
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = presReg r := by
          intro r hr; rw [hs7_eq]; exact hs6_pres r hr
        obtain ⟨mf, sf, evsR, hwalkR, hbR, hagR, hpcR, hmemR, ha0R, hspR, hpresR, haccR, hlenR, hevR⟩ :=
          c1_ret_exec canRead c1Base raRet spVal mem0 m a 1#64 0x6a (Or.inl ⟨rfl, rfl⟩) s7 m7 hReadPerm hMemStore
            hs7_pl hImgRead hPad114 hPad115 hb7 hag7' hpc7 hs7_mem hs7_sp hs7_ra hraEven presReg hs7_pres
        let ev2a : Event := mkEvent s2 c1_i_bltu_15_14
        let ev2e : Event := mkEvent s3 c1_i_add_5
        let ev32 : Event := mkEvent s4 c1_i_bltu_5_11
        let ev36 : Event := mkEvent s5 c1_i_c_addi_5
        let ev38 : Event := mkEvent s6 c1_i_beq_5
        let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32, ev36, ev38] ++ evsR
        have hfut' : ¬(a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
            a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a) := hfut
        have hexp1 : Lantern.Reference.IsWithinSlotRange.expectedFlag m a = 1 := by
          rw [hexp_eq]
          have hmul_ge : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hdur_pos)
          have hw : Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat m a = true := by
            unfold Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat; simp only [decide_eq_true_eq]
            exact ⟨by dsimp only [dur, gen, disp] at hfut; omega, by omega⟩
          rw [hw]; rfl
        refine ⟨mf, sf, evs, ?_, hbR, hagR, hpcR, hmemR, by rw [ha0R, hexp1]; rfl, hspR, hpresR, ?_, ?_, ?_⟩
        · intro mFinal sFinal evPost hPost
          rw [show evs ++ evPost = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: ev36 :: ev38 :: (evsR ++ evPost))) by simp [evs, List.append_assoc]]
          exact hlift1 _ _ _ (hlift2 _ _ _ (SailDWalk.step rfl rfl hm3 hs3 hag3' (SailDWalk.step rfl rfl hm4 hs4 hag4'
            (SailDWalk.step rfl rfl hm5 hs5 hag5' (SailDWalk.step rfl rfl hm6 hs6 hag6'
              (SailDWalk.step rfl rfl hm7 hs7 hag7' (hwalkR _ _ _ hPost)))))))
        · unfold c1Accesses c1SlotTimeAcc
          simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ev2a, ev2e, ev32, ev36, ev38, mkEvent, hev2a_acc, hev2e_acc, hev32_acc, hev36_acc, hev38_acc,
            hacc1, hacc2, haccR, eq_true (Or.inr (Or.inr hov_after)), ↓reduceIte]
        · unfold c1Steps c1SlotTimeLen
          simp [evs, hlen1, hlen2_3, hlenR, hfut', hov_sr, hov_after]
        · intro ev hev
          simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with ((hev | hev) | rfl | rfl | rfl | rfl | rfl) | hev
          · exact hev1 ev hev
          · exact hev2 ev hev
          · exact ⟨hs2_sp, rfl⟩
          · exact ⟨hs3_sp, rfl⟩
          · exact ⟨hs4_sp, rfl⟩
          · exact ⟨hs5_sp, rfl⟩
          · exact ⟨hs6_sp, rfl⟩
          · exact hevR ev hev
      · have hn_after : a.slot + a.slot_range + 1 < 2 ^ 64 := by omega
        have hne0 : s6.reg 5#5 ≠ s6.reg 0#5 := by
          intro heq
          have hval := congrArg BitVec.toNat heq
          rw [hs6_t0, hs6_r0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_after] at hval
          simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hval
          omega
        have hs7_eq : s7 = cpuAdvance s6 4 := by rw [hs7, cpuStep_c1_beq_5]; simp only [hne0, ↓reduceIte]
        have hpc7 : s7.pc = c1Base + BitVec.ofNat 64 0x3c := by
          rw [hs7_eq, cpuAdvance_pc, hpc6]; exact c1_pc_add_off hWin (by decide)
        have hs7_mem : s7.mem = mem0 := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
        have hs7_pl : C1Placed c1Base s7 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs7_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
        have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_eq, cpuAdvance_reg, hs6_a0]
        have hs7_a1 : s7.reg 11#5 = addr a.slot := by rw [hs7_eq, cpuAdvance_reg, hs6_a1]
        have hs7_a2 : s7.reg 12#5 = addr a.slot_range := by rw [hs7_eq, cpuAdvance_reg, hs6_a2]
        have hs7_a3 : s7.reg 13#5 = addr a.current_time_ms := by rw [hs7_eq, cpuAdvance_reg, hs6_a3]
        have hs7_t0 : s7.reg 5#5 = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by rw [hs7_eq, cpuAdvance_reg, hs6_t0]
        have hs7_sp : s7.reg 2#5 = spVal := by rw [hs7_eq, cpuAdvance_reg, hs6_sp]
        have hs7_ra : s7.reg 1#5 = raRet := by rw [hs7_eq, cpuAdvance_reg, hs6_ra]
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = presReg r := by
          intro r hr; rw [hs7_eq, cpuAdvance_reg, hs6_pres r hr]
        -- Phase 4: slotTime(slot + slot_range + 1)
        obtain ⟨m8, s8, seg4, hpc8, hs8_mem, hs8_a0, hs8_a1, hs8_a2, hs8_a3, hs8_a4, hs8_sp, hs8_ra, hs8_pres,
          hev4, hacc4, hlen4, hb8, hag8, hlift4⟩ :=
          c1_slotTime_exec canRead c1Base raRet spVal mem0 m a 0x3c (Or.inr rfl) 5#5 rfl (a.slot + a.slot_range + 1) hn_after s7 m7
            ent hReadPerm hMemStore hs7_pl hImgRead hPad114 hPad115 hrw hb7 hag7' hpc7 hs7_mem
            hs7_a0 hs7_t0 hs7_a1 hs7_a2 hs7_a3 hs7_sp hs7_ra hraEven presReg hs7_pres
        have hs8_pl : C1Placed c1Base s8 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs8_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
        -- Phase 5: withDisp(satSlotTime (slot + slot_range + 1))
        obtain ⟨m9, s9, seg5, hpc9, hs9_mem, hs9_a0, hs9_a1, hs9_a2, hs9_a3, _, _, hs9_a5, hs9_sp, hs9_ra, hs9_pres,
          hev5, hacc5, hlen5, hb9, hag9, hlift5⟩ :=
          c1_withDisp_exec canRead c1Base raRet spVal mem0 m a 0x58 (Or.inr rfl) 14#5 rfl
            (c1_satSlotTime m a (a.slot + a.slot_range + 1)) (c1_satSlotTime_lt m a _)
            s8 m8 ent hReadPerm hMemStore hs8_pl hImgRead hPad114 hPad115 hrw hb8 hag8 hpc8 hs8_mem
            hs8_a0 hs8_a1 hs8_a2 hs8_a3 hs8_a4 hs8_sp hs8_ra hraEven presReg hs8_pres
        have hs9_pl : C1Placed c1Base s9 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs9_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
        -- Step 0x66: bltu a5, a3, 0x6e (+8)
        obtain ⟨m10, hm10, hb10, hag10⟩ := c1_step_bltu m9 s9 c1Base 0x66 (by decide) (by decide)
          0x00d7e463#32 c1_lw_66 c1_not_rvc_66 8#13 13#5 15#5 c1_i_bltu_15_13 rfl (by decide)
          (c1_dec_bltu_15_13 m9 hb9) hag9 hb9 hs9_pl hImgRead hPad114 hPad115 hpc9
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 c1_i_bltu_15_13 := ⟨_, rfl⟩
        have hag10' : StateAgrees canRead m10 s10 := by rw [hs10, cpuStep_c1_bltu_15_13]; exact hag10
        have hev66_acc : dataAccessesAt s9 c1_i_bltu_15_13 = [] := rfl
        have hcmp2_iff : (s9.reg 15#5).toNat < (s9.reg 13#5).toNat ↔
            (a.slot + a.slot_range + 1) * dur + gen + disp < a.current_time_ms := by
          rw [hs9_a5, hs9_a3, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (c1_satWithDisp_lt _ _), Nat.mod_eq_of_lt hcur_lt]
          dsimp only [dur, gen, disp]; unfold c1_satWithDisp c1_satSlotTime
          omega
        let ev2a : Event := mkEvent s2 c1_i_bltu_15_14
        let ev2e : Event := mkEvent s3 c1_i_add_5
        let ev32 : Event := mkEvent s4 c1_i_bltu_5_11
        let ev36 : Event := mkEvent s5 c1_i_c_addi_5
        let ev38 : Event := mkEvent s6 c1_i_beq_5
        let ev66 : Event := mkEvent s9 c1_i_bltu_15_13
        by_cases hpast : (a.slot + a.slot_range + 1) * dur + gen + disp < a.current_time_ms
        · have hlt : (s9.reg 15#5).toNat < (s9.reg 13#5).toNat := hcmp2_iff.mpr hpast
          have hs10_eq : s10 = { s9 with pc := s9.pc + 8#64 } := by rw [hs10, cpuStep_c1_bltu_15_13]; simp only [hlt, ↓reduceIte]
          have hpc10 : s10.pc = c1Base + BitVec.ofNat 64 0x6e := by
            rw [hs10_eq, hpc9]; exact c1_pc_add_off hWin (by decide)
          have hs10_mem : s10.mem = mem0 := by rw [hs10_eq, hs9_mem]
          have hs10_pl : C1Placed c1Base s10 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs10_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
          have hs10_sp : s10.reg 2#5 = spVal := by rw [hs10_eq]; exact hs9_sp
          have hs10_ra : s10.reg 1#5 = raRet := by rw [hs10_eq]; exact hs9_ra
          have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = presReg r := by
            intro r hr; rw [hs10_eq]; exact hs9_pres r hr
          obtain ⟨mf, sf, evsR, hwalkR, hbR, hagR, hpcR, hmemR, ha0R, hspR, hpresR, haccR, hlenR, hevR⟩ :=
            c1_ret_exec canRead c1Base raRet spVal mem0 m a 0#64 0x6e (Or.inr ⟨rfl, rfl⟩) s10 m10 hReadPerm hMemStore
              hs10_pl hImgRead hPad114 hPad115 hb10 hag10' hpc10 hs10_mem hs10_sp hs10_ra hraEven presReg hs10_pres
          let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32, ev36, ev38] ++ seg4 ++ seg5 ++ [ev66] ++ evsR
          have hfut' : ¬(a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
              a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a) := hfut
          have hexp0 : Lantern.Reference.IsWithinSlotRange.expectedFlag m a = 0 := by
            rw [hexp_eq]
            have hw : Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat m a = false := by
              unfold Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat; simp only [decide_eq_false_iff_not]
              dsimp only [dur, gen, disp] at hpast; omega
            rw [hw]; rfl
          refine ⟨mf, sf, evs, ?_, hbR, hagR, hpcR, hmemR, by rw [ha0R, hexp0]; rfl, hspR, hpresR, ?_, ?_, ?_⟩
          · intro mFinal sFinal evPost hPost
            rw [show evs ++ evPost = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: ev36 :: ev38 :: (seg4 ++ (seg5 ++ (ev66 :: (evsR ++ evPost)))))) by
              simp [evs, List.append_assoc]]
            exact hlift1 _ _ _ (hlift2 _ _ _ (SailDWalk.step rfl rfl hm3 hs3 hag3' (SailDWalk.step rfl rfl hm4 hs4 hag4'
              (SailDWalk.step rfl rfl hm5 hs5 hag5' (SailDWalk.step rfl rfl hm6 hs6 hag6' (SailDWalk.step rfl rfl hm7 hs7 hag7'
                (hlift4 _ _ _ (hlift5 _ _ _ (SailDWalk.step rfl rfl hm10 hs10 hag10' (hwalkR _ _ _ hPost))))))))))
          · unfold c1Accesses c1SlotTimeAcc
            have hnot : ¬(a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
                a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a ∨
                2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
              rintro (h | h | h)
              · exact hfut' h
              · exact hov_sr h
              · exact hov_after h
            simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              ev2a, ev2e, ev32, ev36, ev38, ev66, mkEvent, hev2a_acc, hev2e_acc, hev32_acc, hev36_acc, hev38_acc, hev66_acc,
              hacc1, hacc2, hacc4, hacc5, haccR, eq_false hnot, ↓reduceIte]

          · unfold c1Steps c1SlotTimeLen
            simp [evs, hlen1, hlen2_3, hlen4, hlen5, hlenR, hfut', hov_sr, hov_after]
            omega
          · intro ev hev
            simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (((((hev | hev) | rfl | rfl | rfl | rfl | rfl) | hev) | hev) | rfl) | hev
            · exact hev1 ev hev
            · exact hev2 ev hev
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨hs3_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · exact ⟨hs5_sp, rfl⟩
            · exact ⟨hs6_sp, rfl⟩
            · exact hev4 ev hev
            · exact hev5 ev hev
            · exact ⟨hs9_sp, rfl⟩
            · exact hevR ev hev
        · have hnlt : ¬((s9.reg 15#5).toNat < (s9.reg 13#5).toNat) := fun h => hpast (hcmp2_iff.mp h)
          have hs10_eq : s10 = cpuAdvance s9 4 := by rw [hs10, cpuStep_c1_bltu_15_13]; simp only [hnlt, ↓reduceIte]
          have hpc10 : s10.pc = c1Base + BitVec.ofNat 64 0x6a := by
            rw [hs10_eq, cpuAdvance_pc, hpc9]; exact c1_pc_add_off hWin (by decide)
          have hs10_mem : s10.mem = mem0 := by rw [hs10_eq, cpuAdvance_mem, hs9_mem]
          have hs10_pl : C1Placed c1Base s10 := ⟨hWin, hplaced.2.1, fun i hi => by rw [hs10_mem, ← hmem0]; exact hplaced.2.2 i hi⟩
          have hs10_sp : s10.reg 2#5 = spVal := by rw [hs10_eq, cpuAdvance_reg, hs9_sp]
          have hs10_ra : s10.reg 1#5 = raRet := by rw [hs10_eq, cpuAdvance_reg, hs9_ra]
          have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = presReg r := by
            intro r hr; rw [hs10_eq, cpuAdvance_reg, hs9_pres r hr]
          obtain ⟨mf, sf, evsR, hwalkR, hbR, hagR, hpcR, hmemR, ha0R, hspR, hpresR, haccR, hlenR, hevR⟩ :=
            c1_ret_exec canRead c1Base raRet spVal mem0 m a 1#64 0x6a (Or.inl ⟨rfl, rfl⟩) s10 m10 hReadPerm hMemStore
              hs10_pl hImgRead hPad114 hPad115 hb10 hag10' hpc10 hs10_mem hs10_sp hs10_ra hraEven presReg hs10_pres
          let evs := seg1 ++ seg2 ++ [ev2a, ev2e, ev32, ev36, ev38] ++ seg4 ++ seg5 ++ [ev66] ++ evsR
          have hfut' : ¬(a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
              a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a) := hfut
          have hexp1 : Lantern.Reference.IsWithinSlotRange.expectedFlag m a = 1 := by
            rw [hexp_eq]
            have hw : Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat m a = true := by
              unfold Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat; simp only [decide_eq_true_eq]
              dsimp only [dur, gen, disp] at hfut hpast; omega
            rw [hw]; rfl
          refine ⟨mf, sf, evs, ?_, hbR, hagR, hpcR, hmemR, by rw [ha0R, hexp1]; rfl, hspR, hpresR, ?_, ?_, ?_⟩
          · intro mFinal sFinal evPost hPost
            rw [show evs ++ evPost = seg1 ++ (seg2 ++ (ev2a :: ev2e :: ev32 :: ev36 :: ev38 :: (seg4 ++ (seg5 ++ (ev66 :: (evsR ++ evPost)))))) by
              simp [evs, List.append_assoc]]
            exact hlift1 _ _ _ (hlift2 _ _ _ (SailDWalk.step rfl rfl hm3 hs3 hag3' (SailDWalk.step rfl rfl hm4 hs4 hag4'
              (SailDWalk.step rfl rfl hm5 hs5 hag5' (SailDWalk.step rfl rfl hm6 hs6 hag6' (SailDWalk.step rfl rfl hm7 hs7 hag7'
                (hlift4 _ _ _ (hlift5 _ _ _ (SailDWalk.step rfl rfl hm10 hs10 hag10' (hwalkR _ _ _ hPost))))))))))
          · unfold c1Accesses c1SlotTimeAcc
            have hnot : ¬(a.current_time_ms + Lantern.Reference.IsWithinSlotRange.disparity m a <
                a.slot * Lantern.Reference.IsWithinSlotRange.slotDurationMs m a + Lantern.Reference.IsWithinSlotRange.genesisTimeMs m a ∨
                2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
              rintro (h | h | h)
              · exact hfut' h
              · exact hov_sr h
              · exact hov_after h
            simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              ev2a, ev2e, ev32, ev36, ev38, ev66, mkEvent, hev2a_acc, hev2e_acc, hev32_acc, hev36_acc, hev38_acc, hev66_acc,
              hacc1, hacc2, hacc4, hacc5, haccR, eq_false hnot, ↓reduceIte]

          · unfold c1Steps c1SlotTimeLen
            simp [evs, hlen1, hlen2_3, hlen4, hlen5, hlenR, hfut', hov_sr, hov_after]
            omega
          · intro ev hev
            simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (((((hev | hev) | rfl | rfl | rfl | rfl | rfl) | hev) | hev) | rfl) | hev
            · exact hev1 ev hev
            · exact hev2 ev hev
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨hs3_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · exact ⟨hs5_sp, rfl⟩
            · exact ⟨hs6_sp, rfl⟩
            · exact hev4 ev hev
            · exact hev5 ev hev
            · exact ⟨hs9_sp, rfl⟩
            · exact hevR ev hev

/-! ## Linked Caller Bytes, Decode, & Step Helpers -/

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) : ({ s with pc := p } : CPU).mem = s.mem := rfl
private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) : ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem cpuPut_reg_self (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := reg_writeRegCpu_self s hd v

private theorem cpuPut_reg_ne (s : CPU) {d r : Reg} (hr : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := reg_writeRegCpu_other s hr v

private theorem addr_toNat (a : Addr) : addr a.toNat = a := by
  apply BitVec.eq_of_toNat_eq; simp [addr]

private theorem addr_add_toNat_8 {b : Addr} (hf : Fits b.toNat 8) (j : Nat) (hj : j < 8) :
    (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
  unfold Fits at hf
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem linkedByte_nonreloc (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat)
    (hi_range : i < 0x22 ∨ (0x26 ≤ i ∧ i < 0x2e) ∨ (0x38 ≤ i ∧ i < 0x3c) ∨
      (0x40 ≤ i ∧ i < 0x44) ∨ (0x48 ≤ i ∧ i < 0x52) ∨ 0x5c ≤ i) :
    linkedByte p hi1 lo1 hi2 lo2 i = (if p = .mainnet then bytes0 else bytes1)[i]!.toBitVec := by
  unfold linkedByte
  have h0 : i ≠ 0x22 ∧ i ≠ 0x23 ∧ i ≠ 0x24 ∧ i ≠ 0x25 ∧ i ≠ 0x2e ∧ i ≠ 0x2f ∧ i ≠ 0x30 ∧ i ≠ 0x31 ∧
      i ≠ 0x32 ∧ i ≠ 0x33 ∧ i ≠ 0x34 ∧ i ≠ 0x35 ∧ i ≠ 0x36 ∧ i ≠ 0x37 ∧ i ≠ 0x3c ∧ i ≠ 0x3d ∧
      i ≠ 0x3e ∧ i ≠ 0x3f ∧ i ≠ 0x44 ∧ i ≠ 0x45 ∧ i ≠ 0x46 ∧ i ≠ 0x47 ∧ i ≠ 0x52 ∧ i ≠ 0x53 ∧
      i ≠ 0x54 ∧ i ≠ 0x55 ∧ i ≠ 0x56 ∧ i ≠ 0x57 ∧ i ≠ 0x58 ∧ i ≠ 0x59 ∧ i ≠ 0x5a ∧ i ≠ 0x5b := by omega
  simp [h0]

private theorem lHalf_nonreloc (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat)
    (h0 : off < 0x22 ∨ (0x26 ≤ off ∧ off < 0x2e) ∨ (0x38 ≤ off ∧ off < 0x3c) ∨
      (0x40 ≤ off ∧ off < 0x44) ∨ (0x48 ≤ off ∧ off < 0x52) ∨ 0x5c ≤ off)
    (h1 : off + 1 < 0x22 ∨ (0x26 ≤ off + 1 ∧ off + 1 < 0x2e) ∨ (0x38 ≤ off + 1 ∧ off + 1 < 0x3c) ∨
      (0x40 ≤ off + 1 ∧ off + 1 < 0x44) ∨ (0x48 ≤ off + 1 ∧ off + 1 < 0x52) ∨ 0x5c ≤ off + 1) :
    lHalf p hi1 lo1 hi2 lo2 off =
      ((if p = .mainnet then bytes0 else bytes1)[off + 1]!.toBitVec).append
        ((if p = .mainnet then bytes0 else bytes1)[off]!.toBitVec) := by
  unfold lHalf
  rw [linkedByte_nonreloc p hi1 lo1 hi2 lo2 (off + 1) h1,
      linkedByte_nonreloc p hi1 lo1 hi2 lo2 off h0]

private theorem lWord_nonreloc (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat)
    (h0 : off < 0x22 ∨ (0x26 ≤ off ∧ off < 0x2e) ∨ (0x38 ≤ off ∧ off < 0x3c) ∨
      (0x40 ≤ off ∧ off < 0x44) ∨ (0x48 ≤ off ∧ off < 0x52) ∨ 0x5c ≤ off)
    (h1 : off + 1 < 0x22 ∨ (0x26 ≤ off + 1 ∧ off + 1 < 0x2e) ∨ (0x38 ≤ off + 1 ∧ off + 1 < 0x3c) ∨
      (0x40 ≤ off + 1 ∧ off + 1 < 0x44) ∨ (0x48 ≤ off + 1 ∧ off + 1 < 0x52) ∨ 0x5c ≤ off + 1)
    (h2 : off + 2 < 0x22 ∨ (0x26 ≤ off + 2 ∧ off + 2 < 0x2e) ∨ (0x38 ≤ off + 2 ∧ off + 2 < 0x3c) ∨
      (0x40 ≤ off + 2 ∧ off + 2 < 0x44) ∨ (0x48 ≤ off + 2 ∧ off + 2 < 0x52) ∨ 0x5c ≤ off + 2)
    (h3 : off + 3 < 0x22 ∨ (0x26 ≤ off + 3 ∧ off + 3 < 0x2e) ∨ (0x38 ≤ off + 3 ∧ off + 3 < 0x3c) ∨
      (0x40 ≤ off + 3 ∧ off + 3 < 0x44) ∨ (0x48 ≤ off + 3 ∧ off + 3 < 0x52) ∨ 0x5c ≤ off + 3) :
    lWord p hi1 lo1 hi2 lo2 off =
      ((((if p = .mainnet then bytes0 else bytes1)[off + 3]!.toBitVec).append
        ((if p = .mainnet then bytes0 else bytes1)[off + 2]!.toBitVec)).append
        ((if p = .mainnet then bytes0 else bytes1)[off + 1]!.toBitVec)).append
        ((if p = .mainnet then bytes0 else bytes1)[off]!.toBitVec) := by
  unfold lWord
  rw [linkedByte_nonreloc p hi1 lo1 hi2 lo2 (off + 3) h3,
      linkedByte_nonreloc p hi1 lo1 hi2 lo2 (off + 2) h2,
      linkedByte_nonreloc p hi1 lo1 hi2 lo2 (off + 1) h1,
      linkedByte_nonreloc p hi1 lo1 hi2 lo2 off h0]

private theorem word32_of_bytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with hc | hc | hc | hc
  · simp [show i < 8 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬(i < 8) by omega,
      show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19
    rw [getLsbD_bvAppend]; simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.signExtend 64 (hi20.append 0#12)).getLsbD k =
    (BitVec.signExtend 64 hi20 <<< 12).getLsbD k
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, getLsbD_bvAppend]
  by_cases h12 : k < 12
  · have hlt32 : k < 32 := by omega
    simp [hk, h12, hlt32]
  · by_cases h32 : k < 32
    · have hsub : k - 12 < 20 := by omega
      have hk64 : k - 12 < 64 := by omega
      simp [hk, h12, h32, hsub, hk64]
    · have hge20 : ¬(k - 12 < 20) := by omega
      have hk64 : k - 12 < 64 := by omega
      have hnot32 : ¬(k < 20 + 12) := by omega
      simp [hk, h12, hnot32, hge20, hk64, hmsb]

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  rw [auipcWord, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    or_add_of_lt (k := 12) (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  rw [jalrWord, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    or_add_of_lt (k := 20) (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x97 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo =
      hi20.toNat * 2 ^ (12 - lo) + (0x97 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (4096 : Nat) = 2 ^ (12 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (hi20.toNat * 2 ^ (12 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (12 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem auipc_extract_31_12 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 31 12 = hi20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  have : (hi20.toNat * 4096 + 0x97) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 20) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x80e7 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x80e7) >>> lo =
      lo12.toNat * 2 ^ (20 - lo) + (0x80e7 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (1048576 : Nat) = 2 ^ (20 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (lo12.toNat * 2 ^ (20 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (20 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem jalr_extract_31_20 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 31 20 = lo12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  have : (lo12.toNat * 1048576 + 0x80e7) / 2 ^ 20 = lo12.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_24595 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 14 0 == 24595#15) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 24595 % 2 ^ (14 - 0 + 1) % 4096 = 19 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (14 - 0 + 1) = 4096 * 8 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]
    omega
  rw [h1, h2] at h; omega

private theorem auipc_ne_32 (hi20 : BitVec 20) :
    (auipcWord hi20 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 4096 = 0xF := rfl
  rw [auipcWord_toNat, h0] at h; omega

private theorem auipc_ne_ntl (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 19 0 == 0x00033#20) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 0x00033 % 2 ^ (19 - 0 + 1) % 4096 = 0x33 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]
    omega
  rw [h1, h2] at h; omega

private theorem auipc_reg1 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 11 7 = 1#5 := by
  rw [auipc_extract_lt12 hi20 11 7 (by omega) (by omega)]; rfl

private theorem auipc_op (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 6 0 = 0b0010111#7 := by
  rw [auipc_extract_lt12 hi20 6 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_pause (lo12 : BitVec 12) :
    (jalrWord lo12 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 1048576) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 1048576 = 0xF := rfl
  rw [jalrWord_toNat, h0] at h; omega

private theorem jalr_ne_lpad (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 11 0 == 0x017#12) = false := by
  rw [jalr_extract_lt20 lo12 11 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_24595 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 14 0 == 24595#15) = false := by
  rw [jalr_extract_lt20 lo12 14 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_19_0 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_rs1 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 1#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_funct3 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_rd (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 1#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_op (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0x67#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_auipc (hi20 : BitVec 20) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (auipcWord hi20)).run s = .ok (.Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_jalr (lo12 : BitVec 12) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (jalrWord lo12)).run s = .ok (.Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hpc0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hpc0

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmask : (18446744073709551614#64 : BitVec 64)[i] = true := by
      have h1 : (18446744073709551614#64 : BitVec 64) = ~~~(1#64 : BitVec 64) := by decide
      rw [h1, BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      have htb : Nat.testBit 1 i = false := by
        cases i with
        | zero => contradiction
        | succ n => simp [Nat.testBit_succ]
      change Nat.testBit 1 i = false at htb
      simp [htb]
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmask]

private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2_local hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x d : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let link := (cpuAdvance s bytes).pc
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s d link with pc := target } := by
  intro link target
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x d link hlink hx2
  let written := writeGpr (setNextPC next target) d link
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]
    exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsNT : RegistersAgree (setNextPC next target) s := hregsNext.next target
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Helpers.RegistersAgree.writeGpr hregsNT d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢
    simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]
    rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · rw [cpu_with_pc_mem, cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]
      simp only [setPC, setNextPC, writeGpr]
      split <;> rfl
    exact agree.ram.of_mem_eq hmem

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s bytes with mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem mod2_of_base_even {base : Addr} (_h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
  omega

private theorem mod4_eq2_of_base_local {base : Addr} (h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 4 = 2) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 2 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
  omega

private theorem is_aligned4_false_of_mod4_eq2 {a : Addr} (h : a.toNat % 4 = 2) :
    is_aligned_vaddr (.Virtaddr a) 4 = false := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_eq_false_iff_ne]
  change (↑a.toNat : Int).tmod (↑(4 : Nat) : Int) ≠ 0
  rw [← Int.ofNat_tmod, h]
  decide

private theorem caller_span {canRead : Addr → Nat → Bool}
    (base : Addr) (hImg : ∀ q, Within base.toNat 120 q → canRead q 1 = true)
    (hWrap : base.toNat + 120 ≤ 2 ^ 64)
    (off n : Nat) (hle : off + n ≤ 120) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply c1_canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply hImg
  unfold Within
  have hsum : off + j < 2 ^ 64 := by omega
  have htot : base.toNat + (off + j) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt htot]
  omega

private theorem caller_win4 {base : Addr} {textLen : Nat}
    (hWin : RAMWindow base textLen) (_h4 : base.toNat % 4 = 0)
    (off : Nat) (_ho2 : off % 2 = 0) (pc : Addr) (hPc : pc = base + BitVec.ofNat 64 off)
    (hoff : off ≤ textLen) (hOk4 : off % 4 = 0 → off + 4 ≤ textLen) :
    is_aligned_vaddr (.Virtaddr pc) 4 = true → RAMWindow pc 4 := by
  intro h
  have hpc4 : pc.toNat % 4 = 0 := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
    have h0 := (Int.ofNat_tmod pc.toNat 4).symm
    change (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h
    rw [h0] at h
    exact Int.ofNat.inj h
  have hNat : pc.toNat = base.toNat + off := by
    have := hWin.noWrap
    unfold Fits at this
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRem : off % 4 = 0 := by omega
  have hle : off + 4 ≤ textLen := hOk4 hRem
  rw [hPc]; exact hWin.offset hle

private theorem step_rvc_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst exp : instruction) (rd : Reg) (val : Addr)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd val))
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd val) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 := caller_win4 hWin hBase4 off ho2 s.pc hPc (by omega) hOk4
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_store8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (src sbase : Reg) (imm : BitVec 12)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx sbase, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinS : RAMWindow (s.reg sbase + imm.signExtend 64) 8)
    (hAlignS : (s.reg sbase + imm.signExtend 64).toNat % 8 = 0)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg sbase + imm.signExtend 64) (s.reg src) } := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 := caller_win4 hWin hBase4 off ho2 s.pc hPc (by omega) hOk4
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src sbase imm hWinS hAlignS hexpand
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (lbase rd : Reg) (imm : BitVec 12)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx lbase, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinL : RAMWindow (s.reg lbase + imm.signExtend 64) 8)
    (hAlignL : (s.reg lbase + imm.signExtend 64).toNat % 8 = 0)
    (hCanL : canReadSpan canRead (s.reg lbase + imm.signExtend 64) 8 = true)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg lbase + imm.signExtend 64))) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 := caller_win4 hWin hBase4 off ho2 s.pc hPc (by omega) hOk4
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off hoff hCode, hbytes]
  let exp := instruction.Make_instruction_L (.LOAD (imm, .Regidx lbase, .Regidx rd, false, 8))
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 2).pc) s
    lbase rd imm hboardNext (hAgree.regs.next _) hramNext hWinL hAlignL hCanL
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd _ hexpand hex
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_branch {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst exp : instruction) (cond : Bool) (target : Addr)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 2).pc) target
         else setNextPC m (cpuAdvance s 2).pc))
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    let nextPC := if cond then target else (cpuAdvance s 2).pc
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 := caller_win4 hWin hBase4 off ho2 s.pc hPc (by omega) hOk4
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 inst exp cond target hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_j {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (imm21 : BitVec 21)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_J (.JAL (imm21, .Regidx 0#5))))
        (setNextPC m (cpuAdvance s 2).pc))
    (himm2 : (imm21.signExtend 64).toNat % 2 = 0)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.pc + imm21.signExtend 64 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 := caller_win4 hWin hBase4 off ho2 s.pc hPc (by omega) hOk4
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off hoff hCode, hbytes]
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hex := run_JAL (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) hboardNext
    0#5 imm21 (cpuAdvance s 2).pc (lookup_setNextPC m _) himm2 hm2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst _ (s.pc + imm21.signExtend 64) hexpand hex
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0x8082#16)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_JR (.Regidx 1#5)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.reg 1#5 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 := caller_win4 hWin hBase4 off ho2 s.pc hPc (by omega) hOk4
  have hread : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off hoff hCode, hbytes]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := c1_dec_jr m hBoard
  have hexpand : (executeSupported (.Make_instruction_C (.C_JR (.Regidx 1#5)))).run
      (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar]; rfl
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hex := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) hboardNext
    1#5 0#5 (cpuAdvance s 2).pc (lookup_setNextPC m _) hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 _ _ (s.reg 1#5) hexpand hex
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    0x8082#16 hread hrvc _ hdec hret, hboard', hagree'⟩

private theorem step_base_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32) (hw32 : (((byteAt (off + 3)).append (byteAt (off + 2))).append
      (byteAt (off + 1))).append (byteAt off) = w32)
    (hrvc : isRVC ((byteAt (off + 1)).append (byteAt off)) = false)
    (inst : instruction) (rd : Reg) (val : Addr)
    (hdec : (ext_decode w32).run m = .ok inst m)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd val) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hPc, readValue_code_4 s base textLen byteAt off hoff hCode, hw32]
  have hread2 : readValue s.mem s.pc 2 = (byteAt (off + 1)).append (byteAt off) := by
    rw [hPc, readValue_code_2 s base textLen byteAt off (by omega) hCode]
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hAgree hBoard 4 inst rd val hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    w32 hread4 (hread2 ▸ hrvc) inst hdec hret, hboard', hagree'⟩

private theorem step_base_branch {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32) (hw32 : (((byteAt (off + 3)).append (byteAt (off + 2))).append
      (byteAt (off + 1))).append (byteAt off) = w32)
    (hrvc : isRVC ((byteAt (off + 1)).append (byteAt off)) = false)
    (inst : instruction) (cond : Bool) (target : Addr)
    (hdec : (ext_decode w32).run m = .ok inst m)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc)) :
    let nextPC := if cond then target else (cpuAdvance s 4).pc
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hPc, readValue_code_4 s base textLen byteAt off hoff hCode, hw32]
  have hread2 : readValue s.mem s.pc 2 = (byteAt (off + 1)).append (byteAt off) := by
    rw [hPc, readValue_code_2 s base textLen byteAt off (by omega) hCode]
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_branch m s hAgree hBoard 4 inst cond target hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    w32 hread4 (hread2 ▸ hrvc) inst hdec hret, hboard', hagree'⟩

private theorem step_base_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hi20 : BitVec 20)
    (hb0 : byteAt off = (auipcWord hi20).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (auipcWord hi20).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (auipcWord hi20).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (auipcWord hi20).extractLsb' 24 8) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = auipcWord hi20 := by
    rw [hPc, readValue_code_4 s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (auipcWord hi20).extractLsb' 0 16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hread2]
    change (((auipcWord hi20).extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
    have h01 : ((auipcWord hi20).extractLsb' 0 16).extractLsb' 0 2 = (auipcWord hi20).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
    have hop : (auipcWord hi20).extractLsb' 0 2 = 3#2 := by
      simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using auipc_extract_lt12 hi20 1 0 (by omega) (by omega)
    simp [h01, hop]
  let inst : instruction := .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi20
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    (auipcWord hi20) hread4 hrvc inst (dec_auipc hi20 m hBoard) hret, hboard', hagree'⟩

private theorem step_base_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (lo12 : BitVec 12)
    (hb0 : byteAt off = (jalrWord lo12).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (jalrWord lo12).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (jalrWord lo12).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (jalrWord lo12).extractLsb' 24 8)
    (hx2 : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)))) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := s.reg 1#5 + lo12.signExtend 64 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_of_base_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = jalrWord lo12 := by
    rw [hPc, readValue_code_4 s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (jalrWord lo12).extractLsb' 0 16 := by
    rw [hPc, readValue_code_2 s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hread2]
    change (((jalrWord lo12).extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
    have h01 : ((jalrWord lo12).extractLsb' 0 16).extractLsb' 0 2 = (jalrWord lo12).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
    have hop : (jalrWord lo12).extractLsb' 0 2 = 3#2 := by
      simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using jalr_extract_lt20 lo12 1 0 (by omega) (by omega)
    simp [h01, hop]
  let inst : instruction := .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jalr m s hAgree hBoard 4 lo12 1#5 1#5 hx2
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    (jalrWord lo12) hread4 hrvc inst (dec_jalr lo12 m hBoard) hret, hboard', hagree'⟩

/-! ## Caller Decode Lemmas (`ext_decode*`) -/

private theorem dec_rvc_addi16sp_neg96 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x711d#16).run m = .ok (.Make_instruction_C (.C_ADDI16SP 58#6)) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_rvc_addi16sp_pos96 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6125#16).run m = .ok (.Make_instruction_C (.C_ADDI16SP 6#6)) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe006#16).run m = .ok (.Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe426#16).run m = .ok (.Make_instruction_C (.C_SDSP (1#6, .Regidx 9#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe84a#16).run m = .ok (.Make_instruction_C (.C_SDSP (2#6, .Regidx 18#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xec4e#16).run m = .ok (.Make_instruction_C (.C_SDSP (3#6, .Regidx 19#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf052#16).run m = .ok (.Make_instruction_C (.C_SDSP (4#6, .Regidx 20#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf456#16).run m = .ok (.Make_instruction_C (.C_SDSP (5#6, .Regidx 21#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf85a#16).run m = .ok (.Make_instruction_C (.C_SDSP (6#6, .Regidx 22#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xfc5e#16).run m = .ok (.Make_instruction_C (.C_SDSP (7#6, .Regidx 23#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe0e2#16).run m = .ok (.Make_instruction_C (.C_SDSP (8#6, .Regidx 24#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe4e6#16).run m = .ok (.Make_instruction_C (.C_SDSP (9#6, .Regidx 25#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_sdsp_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe8ea#16).run m = .ok (.Make_instruction_C (.C_SDSP (10#6, .Regidx 26#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6082#16).run m = .ok (.Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x64a2#16).run m = .ok (.Make_instruction_C (.C_LDSP (1#6, .Regidx 9#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6942#16).run m = .ok (.Make_instruction_C (.C_LDSP (2#6, .Regidx 18#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x69e2#16).run m = .ok (.Make_instruction_C (.C_LDSP (3#6, .Regidx 19#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7a02#16).run m = .ok (.Make_instruction_C (.C_LDSP (4#6, .Regidx 20#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7aa2#16).run m = .ok (.Make_instruction_C (.C_LDSP (5#6, .Regidx 21#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7b42#16).run m = .ok (.Make_instruction_C (.C_LDSP (6#6, .Regidx 22#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7be2#16).run m = .ok (.Make_instruction_C (.C_LDSP (7#6, .Regidx 23#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6c06#16).run m = .ok (.Make_instruction_C (.C_LDSP (8#6, .Regidx 24#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6ca6#16).run m = .ok (.Make_instruction_C (.C_LDSP (9#6, .Regidx 25#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_ldsp_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6d46#16).run m = .ok (.Make_instruction_C (.C_LDSP (10#6, .Regidx 26#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_mv_9_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x84aa#16).run m = .ok (.Make_instruction_C (.C_MV (.Regidx 9#5, .Regidx 10#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_mv_18_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x892e#16).run m = .ok (.Make_instruction_C (.C_MV (.Regidx 18#5, .Regidx 11#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_mv_19_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x89b2#16).run m = .ok (.Make_instruction_C (.C_MV (.Regidx 19#5, .Regidx 12#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_mv_13_19 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x86ce#16).run m = .ok (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 19#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]
private theorem dec_mv_10_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8526#16).run m = .ok (.Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 9#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_cli_31 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x467d#16).run m = .ok (.Make_instruction_C (.C_LI (31#6, .Regidx 12#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_cli_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x461d#16).run m = .ok (.Make_instruction_C (.C_LI (7#6, .Regidx 12#5))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_bnez_a0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe505#16).run m = .ok (.Make_instruction_C (.C_BNEZ (20#8, .Cregidx 2#3))) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb,
    show encdec_creg_backwards 2#3 = .Cregidx 2#3 from rfl]

private theorem dec_cj_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xa011#16).run m = .ok (.Make_instruction_C (.C_J 2#11)) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli_59_18_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03b95293#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (59#6, .Regidx 18#5, .Regidx 5#5, .SRLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli_61_18_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03d95293#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (61#6, .Regidx 18#5, .Regidx 5#5, .SRLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli_59_5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03b2d313#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (59#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli_61_5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03d2d313#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (61#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli_5_18_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00591593#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (5#6, .Regidx 18#5, .Regidx 11#5, .SLLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli_3_18_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00391593#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (3#6, .Regidx 18#5, .Regidx 11#5, .SLLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli_5_5_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00529593#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (5#6, .Regidx 5#5, .Regidx 11#5, .SLLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli_3_5_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00329593#32).run m = .ok (.Make_instruction_S (.SHIFTIOP (3#6, .Regidx 5#5, .Regidx 11#5, .SLLI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_1_18_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00190293#32).run m = .ok (.Make_instruction_I (.ITYPE (1#12, .Regidx 18#5, .Regidx 5#5, .ADDI))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne_5_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00029b63#32).run m = .ok (.Make_instruction_B (.BTYPE (22#13, .Regidx 0#5, .Regidx 5#5, .BNE))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beq_5_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02028063#32).run m = .ok (.Make_instruction_B (.BTYPE (32#13, .Regidx 0#5, .Regidx 5#5, .BEQ))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne_6_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00031c63#32).run m = .ok (.Make_instruction_B (.BTYPE (24#13, .Regidx 0#5, .Regidx 6#5, .BNE))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

/-! ## Stack Save/Restore Memory Helpers & Caller Prologue / Epilogue -/

private theorem read64Mem_store64Mem_self (mem : Lantern.Reference.Memory) (a : Addr) (v : Addr)
    (hfit : Fits a.toNat 8) :
    read64Mem (store64Mem mem a v) a = v := by
  have ha : addr a.toNat = a := addr_toNat a
  have hu := u64At_store64Mem mem a.toNat v hfit
  rw [ha] at hu
  have hr := read64Mem_eq_ofNat_u64At (store64Mem mem a v) a.toNat hfit
  rw [ha, hu] at hr
  exact hr.trans (addr_toNat v)

private theorem read64Mem_store64Mem_ne (mem : Lantern.Reference.Memory) (a b : Addr) (v : Addr)
    (hfitB : Fits b.toNat 8)
    (hdisj : ∀ j < 8, ¬Within b.toNat 8 (a + BitVec.ofNat 64 j)) :
    read64Mem (store64Mem mem b v) a = read64Mem mem a := by
  have hb : addr b.toNat = b := addr_toNat b
  have hbyte (j : Nat) (hj : j < 8) :
      store64Mem mem b v (a + BitVec.ofNat 64 j) = mem (a + BitVec.ofNat 64 j) := by
    rw [← hb]
    exact store64Mem_outside mem b.toNat v hfitB _ (hdisj j hj)
  have h0 : store64Mem mem b v a = mem a := by simpa [BitVec.add_zero] using hbyte 0 (by omega)
  unfold read64Mem
  rw [hbyte 7 (by omega), hbyte 6 (by omega), hbyte 5 (by omega), hbyte 4 (by omega),
      hbyte 3 (by omega), hbyte 2 (by omega), hbyte 1 (by omega), h0]

private theorem store64Mem_outside_stack (e : Env) (mem : Lantern.Reference.Memory)
    (base : Nat) (v : Addr) (hfit : Fits base 8)
    (hin : ∀ j < 8, stack e (addr base + BitVec.ofNat 64 j))
    (q : Lantern.Reference.Address) (hq : ¬stack e q) :
    store64Mem mem (addr base) v q = mem q := by
  apply store64Mem_outside mem base v hfit q
  intro hw
  unfold Within at hw
  have hlt : q.toNat - base < 8 := by omega
  have hadd : addr base + BitVec.ofNat 64 (q.toNat - base) = q := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    rw [addr_add_nat base (q.toNat - base) (by omega), addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  exact hq (hadd ▸ hin (q.toNat - base) hlt)

private theorem caller_stack_slot_props (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    let sp0 := e.cpu.reg 2#5
    let sp1 := sp0 - 96#64
    (e.bound = 96) ∧
    (0x80000000 + 96 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000) ∧
    (sp1.toNat = sp0.toNat - 96) ∧
    (∀ k ≤ 80, RAMWindow (sp1 + BitVec.ofNat 64 k) 8) ∧
    (∀ k ≤ 80, k % 8 = 0 → (sp1 + BitVec.ofNat 64 k).toNat % 8 = 0) ∧
    (∀ k ≤ 80, ∀ j < 8, stack e (sp1 + BitVec.ofNat 64 k + BitVec.ofNat 64 j)) ∧
    (∀ k ≤ 80, canReadSpan e.canRead (sp1 + BitVec.ofNat 64 k) 8 = true) ∧
    (∀ k ≤ 80, Fits (sp1 + BitVec.ofNat 64 k).toNat 8) ∧
    (∀ k1 k2, k1 ≤ 80 → k2 ≤ 80 → (k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) →
      ∀ j < 8, ¬Within (sp1 + BitVec.ofNat 64 k1).toNat 8 (sp1 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j)) := by
  intro sp0 sp1
  have hSb : e.bound = 96 := hadm.stackBound
  have hRam : 0x80000000 + 96 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000 := by
    simpa [sp0, CPU.reg, spec, IsCurrentOrPreviousEpoch.spec, IsCurrentOrPreviousEpoch.stackBytes] using hadm.stackRAM
  have hSp16 : sp0.toNat % 16 = 0 := by simpa [sp0, CPU.reg] using hadm.spAligned
  have hsp1_nat : sp1.toNat = sp0.toNat - 96 := by
    have hlt := sp0.isLt
    rw [show sp1 = sp0 - 96#64 from rfl,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd (k : Nat) (hk : k ≤ 80) : (sp1 + BitVec.ofNat 64 k).toNat = sp1.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwin (k : Nat) (hk : k ≤ 80) : RAMWindow (sp1 + BitVec.ofNat 64 k) 8 :=
    ⟨by rw [hadd k hk]; omega, by rw [hadd k hk]; omega⟩
  have hal (k : Nat) (hk : k ≤ 80) (hm8 : k % 8 = 0) : (sp1 + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    rw [hadd k hk, hsp1_nat]; omega
  have hin (k : Nat) (hk : k ≤ 80) (j : Nat) (hj : j < 8) : stack e (sp1 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    unfold stack
    have hw := hwin k hk
    rw [show (2 : Reg) = 2#5 from rfl, hSb]
    rw [addr_add_toNat_8 hw.noWrap j hj, hadd k hk, hsp1_nat]
    dsimp only [sp0] at hRam ⊢
    omega
  have hcr (k : Nat) (hk : k ≤ 80) : canReadSpan e.canRead (sp1 + BitVec.ofNat 64 k) 8 = true :=
    c1_canReadSpan_of 8 fun j hj => (hadm.stackPerm _ (hin k hk j hj)).1
  have hfit (k : Nat) (hk : k ≤ 80) : Fits (sp1 + BitVec.ofNat 64 k).toNat 8 := (hwin k hk).noWrap
  have hdisj (k1 k2 : Nat) (hk1 : k1 ≤ 80) (hk2 : k2 ≤ 80) (hne : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1)
      (j : Nat) (hj : j < 8) : ¬Within (sp1 + BitVec.ofNat 64 k1).toNat 8 (sp1 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) := by
    unfold Within
    have hw2 := hwin k2 hk2
    rw [addr_add_toNat_8 hw2.noWrap j hj, hadd k1 hk1, hadd k2 hk2]
    omega
  exact ⟨hSb, hRam, hsp1_nat, hwin, hal, hin, hcr, hfit, hdisj⟩

private theorem caller_placed_code (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (s : CPU) (hs_mem : ∀ p, ¬stack e p → s.mem p = m p) :
    ∀ i < 120, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i := by
  intro i hi
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, _, hCodeMain⟩
  have hns : ¬stack e (e.base + BitVec.ofNat 64 i) := by
    intro hst
    apply (hadm.stackApart _ hst).1
    unfold image Within
    have := hWinMain.noWrap
    rw [hText, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hs_mem _ hns, ← hadm.memory _]
  exact hCodeMain i hi

private theorem caller_access_in_stack (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (k : Nat) (hk : k ≤ 80) (w : Bool) :
    (DataAccess.addresses ⟨w, e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 k, 8⟩).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
  obtain ⟨_, _, _, _, _, hin, _, _, _⟩ := caller_stack_slot_props e m a hadm
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  simp [hin k hk j hj]

private def SavedStackInv (e : Env) (m : Lantern.Reference.Memory) (mem : Lantern.Reference.Memory) : Prop :=
  let sp1 := e.cpu.reg 2#5 - 96#64
  (∀ p, ¬stack e p → mem p = m p) ∧
  read64Mem mem (sp1 + 0#64) = e.cpu.reg 1#5 ∧
  read64Mem mem (sp1 + 8#64) = e.cpu.reg 9#5 ∧
  read64Mem mem (sp1 + 16#64) = e.cpu.reg 18#5 ∧
  read64Mem mem (sp1 + 24#64) = e.cpu.reg 19#5 ∧
  read64Mem mem (sp1 + 32#64) = e.cpu.reg 20#5 ∧
  read64Mem mem (sp1 + 40#64) = e.cpu.reg 21#5 ∧
  read64Mem mem (sp1 + 48#64) = e.cpu.reg 22#5 ∧
  read64Mem mem (sp1 + 56#64) = e.cpu.reg 23#5 ∧
  read64Mem mem (sp1 + 64#64) = e.cpu.reg 24#5 ∧
  read64Mem mem (sp1 + 72#64) = e.cpu.reg 25#5 ∧
  read64Mem mem (sp1 + 80#64) = e.cpu.reg 26#5

private theorem step_one_sdsp (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (off : Nat) (hoff : off + 3 ≤ 120) (ho2 : off % 2 = 0)
    (u : BitVec 6) (rs : Reg) (hw16 : BitVec 16)
    (k : Nat) (hk : k ≤ 80) (hkm8 : k % 8 = 0) (hk_eq : (u.zeroExtend 64 <<< 3) = BitVec.ofNat 64 k)
    (imm12 : BitVec 12) (himm : imm12.signExtend 64 = BitVec.ofNat 64 k)
    (hu12 : (zero_extend (m := 12) (u +++ 0#3)) = imm12)
    (hlh : lHalf a.preset hi1 lo1 hi2 lo2 off = hw16)
    (hrvc : isRVC hw16 = true)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (ha0 : StateAgrees e.canRead m0 s0)
    (hdec : (ext_decode_compressed hw16).run m0 = .ok (.Make_instruction_C (.C_SDSP (u, .Regidx rs))) m0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 off)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 96#64)
    (hout0 : ∀ q, ¬stack e q → s0.mem q = m q) :
    let inst : instruction := .Make_instruction_C (.C_SDSP (u, .Regidx rs))
    let sp1 := e.cpu.reg 2#5 - 96#64
    let s1 : CPU := { cpuAdvance s0 2 with mem := store64Mem s0.mem (sp1 + BitVec.ofNat 64 k) (s0.reg rs) }
    ∃ m1, stepScalar.run m0 = .ok (some inst) m1 ∧
      s1 = cpuStep s0 inst ∧
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 s1 ∧
      s1.pc = e.base + BitVec.ofNat 64 (off + 2) ∧
      (∀ r : Reg, s1.reg r = s0.reg r) ∧
      (∀ q, ¬stack e q → s1.mem q = m q) ∧
      read64Mem s1.mem (sp1 + BitVec.ofNat 64 k) = s0.reg rs ∧
      (∀ k2 ≤ 80, k2 + 8 ≤ k ∨ k + 8 ≤ k2 →
        read64Mem s1.mem (sp1 + BitVec.ofNat 64 k2) = read64Mem s0.mem (sp1 + BitVec.ofNat 64 k2)) ∧
      dataAccessesAt s0 inst = [⟨true, sp1 + BitVec.ofNat 64 k, 8⟩] ∧
      targetAt s0 inst = none := by
  intro inst sp1 s1
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  obtain ⟨_, _, _, hwin, hal, hin, _, hfit, hdisj⟩ := caller_stack_slot_props e m a hadm
  have hcode := caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s0 hout0
  have haddr : s0.reg 2#5 + imm12.signExtend 64 = sp1 + BitVec.ofNat 64 k := by rw [hsp0, himm]
  have hwinS : RAMWindow (s0.reg 2#5 + imm12.signExtend 64) 8 := by rw [haddr]; exact hwin k hk
  have halS : (s0.reg 2#5 + imm12.signExtend 64).toNat % 8 = 0 := by rw [haddr]; exact hal k hk hkm8
  have hbytes : ((linkedByte a.preset hi1 lo1 hi2 lo2 (off + 1)).append
      (linkedByte a.preset hi1 lo1 hi2 lo2 off)) = hw16 := hlh
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_rvc_store8 m0 s0 hb0 ha0 e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) off (by omega) hWinMain hAlignMain ho2
    (by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap off 2 (by omega))
    (fun _ => by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap off 4 (by omega))
    hcode hpc0 hw16 hbytes hrvc inst rs 2#5 imm12 hdec
    (by dsimp only [executeSupported, executeScalar, inst]; rw [hu12]; rfl) hwinS halS (by omega)
  have hs1_step : s1 = cpuStep s0 inst := by
    dsimp only [s1, cpuStep, inst]; rw [hk_eq, hsp0]
  have hag1' : StateAgrees e.canRead m1 s1 := by
    dsimp only [s1]; rwa [← haddr]
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 (off + 2) := by
    dsimp only [s1, cpuAdvance]; rw [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hreg1 : ∀ r : Reg, s1.reg r = s0.reg r := fun _ => rfl
  have hout1 : ∀ q, ¬stack e q → s1.mem q = m q := fun q hq => by
    dsimp only [s1, cpuAdvance]
    have ha_eq : addr (sp1 + BitVec.ofNat 64 k).toNat = sp1 + BitVec.ofNat 64 k := addr_toNat _
    rw [← ha_eq, store64Mem_outside_stack e s0.mem (sp1 + BitVec.ofNat 64 k).toNat (s0.reg rs)
      (hfit k hk) (fun j hj => by rw [ha_eq]; exact hin k hk j hj) q hq]
    exact hout0 q hq
  have hself : read64Mem s1.mem (sp1 + BitVec.ofNat 64 k) = s0.reg rs :=
    read64Mem_store64Mem_self s0.mem (sp1 + BitVec.ofNat 64 k) (s0.reg rs) (hfit k hk)
  have hne : ∀ k2 ≤ 80, k2 + 8 ≤ k ∨ k + 8 ≤ k2 →
      read64Mem s1.mem (sp1 + BitVec.ofNat 64 k2) = read64Mem s0.mem (sp1 + BitVec.ofNat 64 k2) :=
    fun k2 hk2 hdis => read64Mem_store64Mem_ne s0.mem (sp1 + BitVec.ofNat 64 k2)
      (sp1 + BitVec.ofNat 64 k) (s0.reg rs) (hfit k hk) (fun j hj => hdisj k k2 hk hk2 (Or.symm hdis) j hj)
  have hacc : dataAccessesAt s0 inst = [⟨true, sp1 + BitVec.ofNat 64 k, 8⟩] := by
    change ([⟨true, s0.reg 2#5 + (u.zeroExtend 64 <<< 3), 8⟩] : List DataAccess) = _
    rw [hk_eq, hsp0]
  exact ⟨m1, hm1, hs1_step, hb1, hag1', hpc1, hreg1, hout1, hself, hne, hacc, rfl⟩

set_option maxHeartbeats 8000000 in
private theorem caller_prologue_stores (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (s0 : CPU) (m0 : SailMachine)
    (hb0 : ScalarBoard m0) (ha0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 2)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 96#64)
    (hmem0 : s0.mem = m)
    (hregs0 : ∀ r : Reg, s0.reg r = if r = 2#5 then e.cpu.reg 2#5 - 96#64 else e.cpu.reg r) :
    ∃ mf sf evs,
      (∀ mFinal sFinal evPost,
        SailDWalk e.canRead 0 mf sf mFinal sFinal evPost →
        SailDWalk e.canRead 0 m0 s0 mFinal sFinal (evs ++ evPost)) ∧
      ScalarBoard mf ∧
      StateAgrees e.canRead mf sf ∧
      sf.pc = e.base + BitVec.ofNat 64 0x18 ∧
      (∀ r : Reg, sf.reg r = s0.reg r) ∧
      SavedStackInv e m sf.mem ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      evs.length = 11 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 96#64) := by
  have hout0 : ∀ q, ¬stack e q → s0.mem q = m q := fun q _ => by rw [hmem0]
  obtain ⟨m1, hm1, hs1_step, hb1, ha1, hpc1, hreg1, hout1, hself0, hne0, hacc0, htar0⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 2 (by omega) (by decide)
      0#6 1#5 0xe006#16 0 (by omega) (by decide) rfl 0#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 2 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 2 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m0 s0 hb0 ha0 (dec_sdsp_0 m0 hb0) hpc0 hsp0 hout0
  let s1 : CPU := { cpuAdvance s0 2 with mem := store64Mem s0.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 0) (s0.reg 1#5) }
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg1 2#5, hsp0]
  obtain ⟨m2, hm2, hs2_step, hb2, ha2, hpc2, hreg2, hout2, hself1, hne1, hacc1, htar1⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 4 (by omega) (by decide)
      1#6 9#5 0xe426#16 8 (by omega) (by decide) rfl 8#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 4 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 4 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m1 s1 hb1 ha1 (dec_sdsp_1 m1 hb1) hpc1 hsp1 hout1
  let s2 : CPU := { cpuAdvance s1 2 with mem := store64Mem s1.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 8) (s1.reg 9#5) }
  have hsp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg2 2#5, hsp1]
  obtain ⟨m3, hm3, hs3_step, hb3, ha3, hpc3, hreg3, hout3, hself2, hne2, hacc2, htar2⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 6 (by omega) (by decide)
      2#6 18#5 0xe84a#16 16 (by omega) (by decide) rfl 16#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 6 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 6 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m2 s2 hb2 ha2 (dec_sdsp_2 m2 hb2) hpc2 hsp2 hout2
  let s3 : CPU := { cpuAdvance s2 2 with mem := store64Mem s2.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 16) (s2.reg 18#5) }
  have hsp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg3 2#5, hsp2]
  obtain ⟨m4, hm4, hs4_step, hb4, ha4, hpc4, hreg4, hout4, hself3, hne3, hacc3, htar3⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 8 (by omega) (by decide)
      3#6 19#5 0xec4e#16 24 (by omega) (by decide) rfl 24#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 8 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 8 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m3 s3 hb3 ha3 (dec_sdsp_3 m3 hb3) hpc3 hsp3 hout3
  let s4 : CPU := { cpuAdvance s3 2 with mem := store64Mem s3.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 24) (s3.reg 19#5) }
  have hsp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg4 2#5, hsp3]
  obtain ⟨m5, hm5, hs5_step, hb5, ha5, hpc5, hreg5, hout5, hself4, hne4, hacc4, htar4⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 10 (by omega) (by decide)
      4#6 20#5 0xf052#16 32 (by omega) (by decide) rfl 32#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 10 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 10 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m4 s4 hb4 ha4 (dec_sdsp_4 m4 hb4) hpc4 hsp4 hout4
  let s5 : CPU := { cpuAdvance s4 2 with mem := store64Mem s4.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 32) (s4.reg 20#5) }
  have hsp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg5 2#5, hsp4]
  obtain ⟨m6, hm6, hs6_step, hb6, ha6, hpc6, hreg6, hout6, hself5, hne5, hacc5, htar5⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 12 (by omega) (by decide)
      5#6 21#5 0xf456#16 40 (by omega) (by decide) rfl 40#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 12 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 12 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m5 s5 hb5 ha5 (dec_sdsp_5 m5 hb5) hpc5 hsp5 hout5
  let s6 : CPU := { cpuAdvance s5 2 with mem := store64Mem s5.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 40) (s5.reg 21#5) }
  have hsp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg6 2#5, hsp5]
  obtain ⟨m7, hm7, hs7_step, hb7, ha7, hpc7, hreg7, hout7, hself6, hne6, hacc6, htar6⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 14 (by omega) (by decide)
      6#6 22#5 0xf85a#16 48 (by omega) (by decide) rfl 48#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 14 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 14 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m6 s6 hb6 ha6 (dec_sdsp_6 m6 hb6) hpc6 hsp6 hout6
  let s7 : CPU := { cpuAdvance s6 2 with mem := store64Mem s6.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 48) (s6.reg 22#5) }
  have hsp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg7 2#5, hsp6]
  obtain ⟨m8, hm8, hs8_step, hb8, ha8, hpc8, hreg8, hout8, hself7, hne7, hacc7, htar7⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 16 (by omega) (by decide)
      7#6 23#5 0xfc5e#16 56 (by omega) (by decide) rfl 56#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 16 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 16 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m7 s7 hb7 ha7 (dec_sdsp_7 m7 hb7) hpc7 hsp7 hout7
  let s8 : CPU := { cpuAdvance s7 2 with mem := store64Mem s7.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 56) (s7.reg 23#5) }
  have hsp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg8 2#5, hsp7]
  obtain ⟨m9, hm9, hs9_step, hb9, ha9, hpc9, hreg9, hout9, hself8, hne8, hacc8, htar8⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 18 (by omega) (by decide)
      8#6 24#5 0xe0e2#16 64 (by omega) (by decide) rfl 64#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 18 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 18 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m8 s8 hb8 ha8 (dec_sdsp_8 m8 hb8) hpc8 hsp8 hout8
  let s9 : CPU := { cpuAdvance s8 2 with mem := store64Mem s8.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 64) (s8.reg 24#5) }
  have hsp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg9 2#5, hsp8]
  obtain ⟨m10, hm10, hs10_step, hb10, ha10, hpc10, hreg10, hout10, hself9, hne9, hacc9, htar9⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 20 (by omega) (by decide)
      9#6 25#5 0xe4e6#16 72 (by omega) (by decide) rfl 72#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 20 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 20 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m9 s9 hb9 ha9 (dec_sdsp_9 m9 hb9) hpc9 hsp9 hout9
  let s10 : CPU := { cpuAdvance s9 2 with mem := store64Mem s9.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 72) (s9.reg 25#5) }
  have hsp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg10 2#5, hsp9]
  obtain ⟨m11, hm11, hs11_step, hb11, ha11, hpc11, hreg11, hout11, hself10, hne10, hacc10, htar10⟩ :=
    step_one_sdsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 22 (by omega) (by decide)
      10#6 26#5 0xe8ea#16 80 (by omega) (by decide) rfl 80#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 22 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 22 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
      (by decide) m10 s10 hb10 ha10 (dec_sdsp_10 m10 hb10) hpc10 hsp10 hout10
  let s11 : CPU := { cpuAdvance s10 2 with mem := store64Mem s10.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 80) (s10.reg 26#5) }
  have hsp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hreg11 2#5, hsp10]
  have hreg_all : ∀ r : Reg, s11.reg r = s0.reg r := fun r => by
    rw [hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]
  have hinv : SavedStackInv e m s11.mem := by
    refine ⟨hout11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 0) = e.cpu.reg 1#5
      rw [hne10 0 (by omega) (Or.inl (by omega))]; rw [hne9 0 (by omega) (Or.inl (by omega))]; rw [hne8 0 (by omega) (Or.inl (by omega))]; rw [hne7 0 (by omega) (Or.inl (by omega))]; rw [hne6 0 (by omega) (Or.inl (by omega))]; rw [hne5 0 (by omega) (Or.inl (by omega))]; rw [hne4 0 (by omega) (Or.inl (by omega))]; rw [hne3 0 (by omega) (Or.inl (by omega))]; rw [hne2 0 (by omega) (Or.inl (by omega))]; rw [hne1 0 (by omega) (Or.inl (by omega))]; rw [hself0]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 8) = e.cpu.reg 9#5
      rw [hne10 8 (by omega) (Or.inl (by omega))]; rw [hne9 8 (by omega) (Or.inl (by omega))]; rw [hne8 8 (by omega) (Or.inl (by omega))]; rw [hne7 8 (by omega) (Or.inl (by omega))]; rw [hne6 8 (by omega) (Or.inl (by omega))]; rw [hne5 8 (by omega) (Or.inl (by omega))]; rw [hne4 8 (by omega) (Or.inl (by omega))]; rw [hne3 8 (by omega) (Or.inl (by omega))]; rw [hne2 8 (by omega) (Or.inl (by omega))]; rw [hself1]; rw [hreg1 9#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 16) = e.cpu.reg 18#5
      rw [hne10 16 (by omega) (Or.inl (by omega))]; rw [hne9 16 (by omega) (Or.inl (by omega))]; rw [hne8 16 (by omega) (Or.inl (by omega))]; rw [hne7 16 (by omega) (Or.inl (by omega))]; rw [hne6 16 (by omega) (Or.inl (by omega))]; rw [hne5 16 (by omega) (Or.inl (by omega))]; rw [hne4 16 (by omega) (Or.inl (by omega))]; rw [hne3 16 (by omega) (Or.inl (by omega))]; rw [hself2]; rw [hreg2 18#5]; rw [hreg1 18#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 24) = e.cpu.reg 19#5
      rw [hne10 24 (by omega) (Or.inl (by omega))]; rw [hne9 24 (by omega) (Or.inl (by omega))]; rw [hne8 24 (by omega) (Or.inl (by omega))]; rw [hne7 24 (by omega) (Or.inl (by omega))]; rw [hne6 24 (by omega) (Or.inl (by omega))]; rw [hne5 24 (by omega) (Or.inl (by omega))]; rw [hne4 24 (by omega) (Or.inl (by omega))]; rw [hself3]; rw [hreg3 19#5]; rw [hreg2 19#5]; rw [hreg1 19#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 32) = e.cpu.reg 20#5
      rw [hne10 32 (by omega) (Or.inl (by omega))]; rw [hne9 32 (by omega) (Or.inl (by omega))]; rw [hne8 32 (by omega) (Or.inl (by omega))]; rw [hne7 32 (by omega) (Or.inl (by omega))]; rw [hne6 32 (by omega) (Or.inl (by omega))]; rw [hne5 32 (by omega) (Or.inl (by omega))]; rw [hself4]; rw [hreg4 20#5]; rw [hreg3 20#5]; rw [hreg2 20#5]; rw [hreg1 20#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 40) = e.cpu.reg 21#5
      rw [hne10 40 (by omega) (Or.inl (by omega))]; rw [hne9 40 (by omega) (Or.inl (by omega))]; rw [hne8 40 (by omega) (Or.inl (by omega))]; rw [hne7 40 (by omega) (Or.inl (by omega))]; rw [hne6 40 (by omega) (Or.inl (by omega))]; rw [hself5]; rw [hreg5 21#5]; rw [hreg4 21#5]; rw [hreg3 21#5]; rw [hreg2 21#5]; rw [hreg1 21#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 48) = e.cpu.reg 22#5
      rw [hne10 48 (by omega) (Or.inl (by omega))]; rw [hne9 48 (by omega) (Or.inl (by omega))]; rw [hne8 48 (by omega) (Or.inl (by omega))]; rw [hne7 48 (by omega) (Or.inl (by omega))]; rw [hself6]; rw [hreg6 22#5]; rw [hreg5 22#5]; rw [hreg4 22#5]; rw [hreg3 22#5]; rw [hreg2 22#5]; rw [hreg1 22#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 56) = e.cpu.reg 23#5
      rw [hne10 56 (by omega) (Or.inl (by omega))]; rw [hne9 56 (by omega) (Or.inl (by omega))]; rw [hne8 56 (by omega) (Or.inl (by omega))]; rw [hself7]; rw [hreg7 23#5]; rw [hreg6 23#5]; rw [hreg5 23#5]; rw [hreg4 23#5]; rw [hreg3 23#5]; rw [hreg2 23#5]; rw [hreg1 23#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 64) = e.cpu.reg 24#5
      rw [hne10 64 (by omega) (Or.inl (by omega))]; rw [hne9 64 (by omega) (Or.inl (by omega))]; rw [hself8]; rw [hreg8 24#5]; rw [hreg7 24#5]; rw [hreg6 24#5]; rw [hreg5 24#5]; rw [hreg4 24#5]; rw [hreg3 24#5]; rw [hreg2 24#5]; rw [hreg1 24#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 72) = e.cpu.reg 25#5
      rw [hne10 72 (by omega) (Or.inl (by omega))]; rw [hself9]; rw [hreg9 25#5]; rw [hreg8 25#5]; rw [hreg7 25#5]; rw [hreg6 25#5]; rw [hreg5 25#5]; rw [hreg4 25#5]; rw [hreg3 25#5]; rw [hreg2 25#5]; rw [hreg1 25#5]; simp [hregs0]
    · change read64Mem s11.mem (e.cpu.reg 2#5 - 96#64 + BitVec.ofNat 64 80) = e.cpu.reg 26#5
      rw [hself10]; rw [hreg10 26#5]; rw [hreg9 26#5]; rw [hreg8 26#5]; rw [hreg7 26#5]; rw [hreg6 26#5]; rw [hreg5 26#5]; rw [hreg4 26#5]; rw [hreg3 26#5]; rw [hreg2 26#5]; rw [hreg1 26#5]; simp [hregs0]
  let evs : List Event :=
    [mkEvent s0 (.Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))),
     mkEvent s1 (.Make_instruction_C (.C_SDSP (1#6, .Regidx 9#5))),
     mkEvent s2 (.Make_instruction_C (.C_SDSP (2#6, .Regidx 18#5))),
     mkEvent s3 (.Make_instruction_C (.C_SDSP (3#6, .Regidx 19#5))),
     mkEvent s4 (.Make_instruction_C (.C_SDSP (4#6, .Regidx 20#5))),
     mkEvent s5 (.Make_instruction_C (.C_SDSP (5#6, .Regidx 21#5))),
     mkEvent s6 (.Make_instruction_C (.C_SDSP (6#6, .Regidx 22#5))),
     mkEvent s7 (.Make_instruction_C (.C_SDSP (7#6, .Regidx 23#5))),
     mkEvent s8 (.Make_instruction_C (.C_SDSP (8#6, .Regidx 24#5))),
     mkEvent s9 (.Make_instruction_C (.C_SDSP (9#6, .Regidx 25#5))),
     mkEvent s10 (.Make_instruction_C (.C_SDSP (10#6, .Regidx 26#5)))]
  refine ⟨m11, s11, evs, ?_, hb11, ha11, hpc11, hreg_all, hinv, ?_, ?_, ?_, rfl, ?_⟩
  · intro mFinal sFinal evPost hPost
    exact SailDWalk.step rfl rfl hm1 hs1_step ha1 (SailDWalk.step rfl rfl hm2 hs2_step ha2
      (SailDWalk.step rfl rfl hm3 hs3_step ha3 (SailDWalk.step rfl rfl hm4 hs4_step ha4
      (SailDWalk.step rfl rfl hm5 hs5_step ha5 (SailDWalk.step rfl rfl hm6 hs6_step ha6
      (SailDWalk.step rfl rfl hm7 hs7_step ha7 (SailDWalk.step rfl rfl hm8 hs8_step ha8
      (SailDWalk.step rfl rfl hm9 hs9_step ha9 (SailDWalk.step rfl rfl hm10 hs10_step ha10
      (SailDWalk.step rfl rfl hm11 hs11_step ha11 hPost))))))))))
  · simp [evs, dataBytes, mkEvent, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9, hacc10]
  · have hstk0 : (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 96#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      simpa using caller_access_in_stack e m a hadm 0 (by omega) true
    simp [evs, dataBytes, mkEvent, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9, hacc10,
      hstk0, caller_access_in_stack e m a hadm]
  · simp [evs, calls, mkEvent, htar0, htar1, htar2, htar3, htar4, htar5, htar6, htar7, htar8, htar9, htar10]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEvent, hsp0, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9, hsp10]

private theorem caller_prologue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hEo : e.entryOffset = 0)
    (hBoard : e.board = ScalarBoard e.sail)
    (hView : e.view = StateAgrees e.canRead e.sail e.cpu)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf sf evs,
      (∀ mFinal sFinal evPost,
        SailDWalk e.canRead 0 mf sf mFinal sFinal evPost →
        SailDWalk e.canRead 0 e.sail e.cpu mFinal sFinal (evs ++ evPost)) ∧
      ScalarBoard mf ∧
      StateAgrees e.canRead mf sf ∧
      sf.pc = e.base + BitVec.ofNat 64 0x1e ∧
      sf.reg 2#5 = e.cpu.reg 2#5 - 96#64 ∧
      sf.reg 9#5 = addr a.store ∧
      sf.reg 18#5 = BitVec.ofNat 64 a.epoch ∧
      sf.reg 19#5 = BitVec.ofNat 64 a.current_time_ms ∧
      sf.reg 10#5 = addr a.store ∧
      (∀ r ∈ ([3, 4, 8, 27] : List Nat), sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      SavedStackInv e m sf.mem ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      evs.length = 15 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 96#64) := by
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  have hboard0 : ScalarBoard e.sail := hBoard ▸ hadm.board
  have ha0 : StateAgrees e.canRead e.sail e.cpu := hView ▸ hadm.view
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEo]
  have hmem0 : e.cpu.mem = m := funext hadm.memory
  have hcode0 := caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm e.cpu (fun q _ => hadm.memory q)
  have h96 : e.cpu.reg 2#5 + (0xfa0#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 - 96#64 := by
    rw [show (0xfa0#12 : BitVec 12).signExtend 64 = (-96#64 : BitVec 64) from by decide, ← BitVec.sub_eq_add_neg]
  let inst0 : instruction := .Make_instruction_C (.C_ADDI16SP 58#6)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_rvc_gpr e.sail e.cpu hboard0 ha0 e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap 0 2 (by omega))
    (fun _ => by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap 0 4 (by omega))
    hcode0 hpc0 0x711d#16
    (by change lHalf a.preset hi1 lo1 hi2 lo2 0 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
    (by decide) inst0 (.Make_instruction_I (.ITYPE (0xfa0#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (e.cpu.reg 2#5 + (0xfa0#12 : BitVec 12).signExtend 64)
    (dec_rvc_addi16sp_neg96 e.sail hboard0)
    (by dsimp only [executeSupported, executeScalar, inst0]; rfl)
    (exec_ITYPE (setNextPC e.sail (cpuAdvance e.cpu 2).pc) e.cpu (ha0.regs.next _) 0xfa0#12 2#5 2#5 .ADDI)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu inst0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0xfa0#12 : BitVec 12).signExtend 64) := by
    rw [hs1]; rfl
  have ha1' : StateAgrees e.canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by
    rw [hs1_def, cpuPut_reg_self _ (by decide), h96]
  have hs1_mem : s1.mem = m := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_regs : ∀ r : Reg, s1.reg r = if r = 2#5 then e.cpu.reg 2#5 - 96#64 else e.cpu.reg r := fun r => by
    rw [hs1_def]
    by_cases hr : r = 2#5
    · subst hr; simp only [↓reduceIte]; rw [cpuPut_reg_self _ (by decide), h96]
    · simp only [hr, ↓reduceIte]; rw [cpuPut_reg_ne _ hr, cpuAdvance_reg]
  obtain ⟨m2, s2, evsS, hwalkS, hb2, ha2, hpc2, hregs2, hinv2, hSrd, hSwr, hScal, hSlen, hSsp⟩ :=
    caller_prologue_stores e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm s1 m1 hb1 ha1' hpc1 hsp1 hs1_mem hs1_regs
  have ha0_s2 : s2.reg 10#5 = addr a.store := by
    rw [hregs2 10#5, hs1_regs 10#5]; simp only [show ¬((10#5 : Reg) = 2#5) by decide, ↓reduceIte]
    have h := hadm.argRegs 0 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, addr] using h
  have ha1_s2 : s2.reg 11#5 = BitVec.ofNat 64 a.epoch := by
    rw [hregs2 11#5, hs1_regs 11#5]; simp only [show ¬((11#5 : Reg) = 2#5) by decide, ↓reduceIte]
    have h := hadm.argRegs 1 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList] using h
  have ha2_s2 : s2.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := by
    rw [hregs2 12#5, hs1_regs 12#5]; simp only [show ¬((12#5 : Reg) = 2#5) by decide, ↓reduceIte]
    have h := hadm.argRegs 2 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList] using h
  have hsp_s2 : s2.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hregs2 2#5, hsp1]
  have hkeep_s2 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hregs2 _, hs1_regs _]
    have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
      rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
    simp only [hne2, ↓reduceIte]
  let inst1 : instruction := .Make_instruction_C (.C_MV (.Regidx 9#5, .Regidx 10#5))
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_rvc_gpr m2 s2 hb2 ha2 e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x18 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hpc2]; exact caller_span e.base hImg hWinMain.noWrap 0x18 2 (by omega))
    (fun _ => by rw [hpc2]; exact caller_span e.base hImg hWinMain.noWrap 0x18 4 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s2 hinv2.1) hpc2 0x84aa#16
    (by change lHalf a.preset hi1 lo1 hi2 lo2 0x18 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x18 (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
    (by decide) inst1 (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 0#5, .Regidx 9#5, .ADD)))
    9#5 (s2.reg 0#5 + s2.reg 10#5) (dec_mv_9_10 m2 hb2)
    (by dsimp only [executeSupported, executeScalar, inst1]; rfl)
    (exec_RTYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (ha2.regs.next _) 10#5 0#5 9#5 .ADD)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 inst1 := ⟨_, rfl⟩
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 9#5 (s2.reg 10#5) := by rw [hs3]; rfl
  have ha3' : StateAgrees e.canRead m3 s3 := by rw [hs3_def]; simpa [CPU.reg] using hag3
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 0x1a := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
  let inst2 : instruction := .Make_instruction_C (.C_MV (.Regidx 18#5, .Regidx 11#5))
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_rvc_gpr m3 s3 hb3 ha3' e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x1a (by omega) hWinMain hAlignMain (by decide)
    (by rw [hpc3]; exact caller_span e.base hImg hWinMain.noWrap 0x1a 2 (by omega))
    (fun _ => by rw [hpc3]; exact caller_span e.base hImg hWinMain.noWrap 0x1a 4 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s3 (by rw [hs3_def]; exact hinv2.1)) hpc3 0x892e#16
    (by change lHalf a.preset hi1 lo1 hi2 lo2 0x1a = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x1a (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
    (by decide) inst2 (.Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 0#5, .Regidx 18#5, .ADD)))
    18#5 (s3.reg 0#5 + s3.reg 11#5) (dec_mv_18_11 m3 hb3)
    (by dsimp only [executeSupported, executeScalar, inst2]; rfl)
    (exec_RTYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (ha3'.regs.next _) 11#5 0#5 18#5 .ADD)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 inst2 := ⟨_, rfl⟩
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 18#5 (s3.reg 11#5) := by rw [hs4]; rfl
  have ha4' : StateAgrees e.canRead m4 s4 := by rw [hs4_def]; simpa [CPU.reg] using hag4
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 0x1c := by
    rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hpc3, BitVec.add_assoc]; rfl
  let inst3 : instruction := .Make_instruction_C (.C_MV (.Regidx 19#5, .Regidx 12#5))
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_rvc_gpr m4 s4 hb4 ha4' e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x1c (by omega) hWinMain hAlignMain (by decide)
    (by rw [hpc4]; exact caller_span e.base hImg hWinMain.noWrap 0x1c 2 (by omega))
    (fun _ => by rw [hpc4]; exact caller_span e.base hImg hWinMain.noWrap 0x1c 4 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s4 (by rw [hs4_def, hs3_def]; exact hinv2.1)) hpc4 0x89b2#16
    (by change lHalf a.preset hi1 lo1 hi2 lo2 0x1c = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x1c (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
    (by decide) inst3 (.Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 0#5, .Regidx 19#5, .ADD)))
    19#5 (s4.reg 0#5 + s4.reg 12#5) (dec_mv_19_12 m4 hb4)
    (by dsimp only [executeSupported, executeScalar, inst3]; rfl)
    (exec_RTYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (ha4'.regs.next _) 12#5 0#5 19#5 .ADD)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 inst3 := ⟨_, rfl⟩
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 19#5 (s4.reg 12#5) := by rw [hs5]; rfl
  have ha5' : StateAgrees e.canRead m5 s5 := by rw [hs5_def]; simpa [CPU.reg] using hag5
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x1e := by
    rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4, BitVec.add_assoc]; rfl
  have hmem_eq : s5.mem = s2.mem := by rw [hs5_def, hs4_def, hs3_def]; rfl
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hs3_def, cpuPut_reg]; simp [hsp_s2]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hs4_def, cpuPut_reg]; simp [hs3_sp]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hs5_def, cpuPut_reg]; simp [hs4_sp]
  have hs5_s1 : s5.reg 9#5 = addr a.store := by
    rw [hs5_def, cpuPut_reg]; simp [hs4_def, cpuPut_reg, hs3_def, ha0_s2]
  have hs5_s2 : s5.reg 18#5 = BitVec.ofNat 64 a.epoch := by
    rw [hs5_def, cpuPut_reg]; simp [hs4_def, cpuPut_reg, hs3_def, ha1_s2]
  have hs5_s3 : s5.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by
    rw [hs5_def, cpuPut_reg]; simp [hs4_def, cpuPut_reg, hs3_def, ha2_s2]
  have hs5_a0 : s5.reg 10#5 = addr a.store := by
    rw [hs5_def, cpuPut_reg]; simp [hs4_def, cpuPut_reg, hs3_def, ha0_s2]
  have hs5_keep : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have h4 : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27 := by simpa using hr
    have hne9 : BitVec.ofNat 5 r ≠ 9#5 := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
    have hne18 : BitVec.ofNat 5 r ≠ 18#5 := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
    have hne19 : BitVec.ofNat 5 r ≠ 19#5 := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
    rw [hs5_def, cpuPut_reg_ne _ hne19, cpuAdvance_reg]
    rw [hs4_def, cpuPut_reg_ne _ hne18, cpuAdvance_reg]
    rw [hs3_def, cpuPut_reg_ne _ hne9, cpuAdvance_reg]
    exact hkeep_s2 r hr
  let evs := [mkEvent e.cpu inst0] ++ evsS ++ [mkEvent s2 inst1, mkEvent s3 inst2, mkEvent s4 inst3]
  refine ⟨m5, s5, evs, ?_, hb5, ha5', hpc5, hs5_sp, hs5_s1, hs5_s2, hs5_s3, hs5_a0, hs5_keep,
    hmem_eq ▸ hinv2, ?_, ?_, ?_, ?_, ?_⟩
  · intro mFinal sFinal evPost hPost
    rw [show evs ++ evPost = mkEvent e.cpu inst0 :: (evsS ++ (mkEvent s2 inst1 :: mkEvent s3 inst2 :: mkEvent s4 inst3 :: evPost)) by
      simp [evs, List.append_assoc]]
    exact SailDWalk.step rfl rfl hm1 hs1 ha1' (hwalkS _ _ _
      (SailDWalk.step rfl rfl hm3 hs3 ha3' (SailDWalk.step rfl rfl hm4 hs4 ha4'
        (SailDWalk.step rfl rfl hm5 hs5 ha5' hPost))))
  · have hSrd' : dataBytes e false evsS = [] := hSrd
    unfold dataBytes at hSrd' ⊢
    simp only [evs, List.flatMap_append, List.filter_append]
    simp only [mkEvent, dataAccessesAt, inst0, inst1, inst2, inst3, List.flatMap_cons,
      List.flatMap_nil, List.filter_nil, List.append_nil]
    exact hSrd'
  · have hSwr' : dataBytes e true evsS = [] := hSwr
    unfold dataBytes at hSwr' ⊢
    simp only [evs, List.flatMap_append, List.filter_append]
    simp only [mkEvent, dataAccessesAt, inst0, inst1, inst2, inst3, List.flatMap_cons,
      List.flatMap_nil, List.filter_nil, List.append_nil]
    exact hSwr'
  · simpa [evs, calls, mkEvent, targetAt, inst0, inst1, inst2, inst3] using hScal
  · simp [evs, hSlen]
  · intro ev hev
    simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ((rfl | hev) | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (hSsp ev hev)
    · exact Or.inr hsp_s2
    · exact Or.inr hs3_sp
    · exact Or.inr hs4_sp

private theorem step_one_ldsp (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (off : Nat) (hoff : off + 3 ≤ 120) (ho2 : off % 2 = 0)
    (u : BitVec 6) (rd : Reg) (hrd0 : rd ≠ 0#5) (hw16 : BitVec 16)
    (k : Nat) (hk : k ≤ 80) (hkm8 : k % 8 = 0) (hk_eq : (u.zeroExtend 64 <<< 3) = BitVec.ofNat 64 k)
    (imm12 : BitVec 12) (himm : imm12.signExtend 64 = BitVec.ofNat 64 k)
    (hu12 : (zero_extend (m := 12) (u +++ 0#3)) = imm12)
    (hlh : lHalf a.preset hi1 lo1 hi2 lo2 off = hw16)
    (hrvc : isRVC hw16 = true)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (ha0 : StateAgrees e.canRead m0 s0)
    (hdec : (ext_decode_compressed hw16).run m0 = .ok (.Make_instruction_C (.C_LDSP (u, .Regidx rd))) m0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 off)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 96#64)
    (hout0 : ∀ q, ¬stack e q → s0.mem q = m q) :
    let inst : instruction := .Make_instruction_C (.C_LDSP (u, .Regidx rd))
    let sp1 := e.cpu.reg 2#5 - 96#64
    let s1 : CPU := cpuPut (cpuAdvance s0 2) rd (read64Mem s0.mem (sp1 + BitVec.ofNat 64 k))
    ∃ m1, stepScalar.run m0 = .ok (some inst) m1 ∧
      s1 = cpuStep s0 inst ∧
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 s1 ∧
      s1.pc = e.base + BitVec.ofNat 64 (off + 2) ∧
      s1.mem = s0.mem ∧
      s1.reg rd = read64Mem s0.mem (sp1 + BitVec.ofNat 64 k) ∧
      (∀ r : Reg, r ≠ rd → s1.reg r = s0.reg r) ∧
      dataAccessesAt s0 inst = [⟨false, sp1 + BitVec.ofNat 64 k, 8⟩] ∧
      targetAt s0 inst = none := by
  intro inst sp1 s1
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  obtain ⟨_, _, _, hwin, hal, _, hcr, _, _⟩ := caller_stack_slot_props e m a hadm
  have hcode := caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s0 hout0
  have haddr : s0.reg 2#5 + imm12.signExtend 64 = sp1 + BitVec.ofNat 64 k := by rw [hsp0, himm]
  have hwinL : RAMWindow (s0.reg 2#5 + imm12.signExtend 64) 8 := by rw [haddr]; exact hwin k hk
  have halL : (s0.reg 2#5 + imm12.signExtend 64).toNat % 8 = 0 := by rw [haddr]; exact hal k hk hkm8
  have hcanL : canReadSpan e.canRead (s0.reg 2#5 + imm12.signExtend 64) 8 = true := by rw [haddr]; exact hcr k hk
  have hbytes : ((linkedByte a.preset hi1 lo1 hi2 lo2 (off + 1)).append
      (linkedByte a.preset hi1 lo1 hi2 lo2 off)) = hw16 := hlh
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_rvc_load8 m0 s0 hb0 ha0 e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) off (by omega) hWinMain hAlignMain ho2
    (by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap off 2 (by omega))
    (fun _ => by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap off 4 (by omega))
    hcode hpc0 hw16 hbytes hrvc inst 2#5 rd imm12 hdec
    (by dsimp only [executeSupported, executeScalar, inst]; rw [hu12]; rfl) hwinL halL hcanL (by omega)
  have hs1_step : s1 = cpuStep s0 inst := by
    dsimp only [s1, cpuStep, inst]; rw [hk_eq, hsp0]
  have hag1' : StateAgrees e.canRead m1 s1 := by dsimp only [s1]; rwa [← haddr]
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 (off + 2) := by
    dsimp only [s1]; rw [cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem1 : s1.mem = s0.mem := by dsimp only [s1]; rw [cpuPut_mem, cpuAdvance_mem]
  have hrd : s1.reg rd = read64Mem s0.mem (sp1 + BitVec.ofNat 64 k) := by
    dsimp only [s1]; exact cpuPut_reg_self _ hrd0 _
  have hother : ∀ r : Reg, r ≠ rd → s1.reg r = s0.reg r := fun r hr => by
    dsimp only [s1]; rw [cpuPut_reg_ne _ hr, cpuAdvance_reg]
  have hacc : dataAccessesAt s0 inst = [⟨false, sp1 + BitVec.ofNat 64 k, 8⟩] := by
    change ([⟨false, s0.reg 2#5 + (u.zeroExtend 64 <<< 3), 8⟩] : List DataAccess) = _
    rw [hk_eq, hsp0]
  exact ⟨m1, hm1, hs1_step, hb1, hag1', hpc1, hmem1, hrd, hother, hacc, rfl⟩

set_option maxHeartbeats 8000000 in
private theorem caller_epilogue_loads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (retVal : Addr) (s0 : CPU) (m0 : SailMachine)
    (hb0 : ScalarBoard m0) (ha0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 0x5e)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 96#64)
    (ha0_val : s0.reg 10#5 = retVal)
    (hkeep0 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hinv0 : SavedStackInv e m s0.mem) :
    ∃ mf sf evs,
      (∀ mFinal sFinal evPost,
        SailDWalk e.canRead 0 mf sf mFinal sFinal evPost →
        SailDWalk e.canRead 0 m0 s0 mFinal sFinal (evs ++ evPost)) ∧
      ScalarBoard mf ∧ StateAgrees e.canRead mf sf ∧
      sf.pc = e.base + BitVec.ofNat 64 0x74 ∧
      sf.mem = s0.mem ∧
      sf.reg 2#5 = e.cpu.reg 2#5 - 96#64 ∧
      sf.reg 10#5 = retVal ∧
      sf.reg 1#5 = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      evs.length = 11 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 96#64) := by
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  have hout0 : ∀ q, ¬stack e q → s0.mem q = m q := hinv0.1
  obtain ⟨m1, hm1, hs1_step, hb1, ha1, hpc1, hmem1, hrd1, hoth1, hacc0, htar0⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 94 (by omega) (by decide)
      0#6 1#5 (by decide) 0x6082#16 0 (by omega) (by decide) rfl 0#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 94 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 94 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m0 s0 hb0 ha0 (dec_ldsp_0 m0 hb0) hpc0 hsp0 hout0
  let s1 : CPU := cpuPut (cpuAdvance s0 2) 1#5 (read64Mem s0.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 0))
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth1 2#5 (by decide), hsp0]
  have hout1 : ∀ q, ¬stack e q → s1.mem q = m q := fun q hq => by rw [hmem1]; exact hout0 q hq
  obtain ⟨m2, hm2, hs2_step, hb2, ha2, hpc2, hmem2, hrd2, hoth2, hacc1, htar1⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 96 (by omega) (by decide)
      1#6 9#5 (by decide) 0x64a2#16 8 (by omega) (by decide) rfl 8#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 96 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 96 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m1 s1 hb1 ha1 (dec_ldsp_1 m1 hb1) hpc1 hsp1 hout1
  let s2 : CPU := cpuPut (cpuAdvance s1 2) 9#5 (read64Mem s1.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 8))
  have hsp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth2 2#5 (by decide), hsp1]
  have hout2 : ∀ q, ¬stack e q → s2.mem q = m q := fun q hq => by rw [hmem2]; exact hout1 q hq
  obtain ⟨m3, hm3, hs3_step, hb3, ha3, hpc3, hmem3, hrd3, hoth3, hacc2, htar2⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 98 (by omega) (by decide)
      2#6 18#5 (by decide) 0x6942#16 16 (by omega) (by decide) rfl 16#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 98 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 98 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m2 s2 hb2 ha2 (dec_ldsp_2 m2 hb2) hpc2 hsp2 hout2
  let s3 : CPU := cpuPut (cpuAdvance s2 2) 18#5 (read64Mem s2.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 16))
  have hsp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth3 2#5 (by decide), hsp2]
  have hout3 : ∀ q, ¬stack e q → s3.mem q = m q := fun q hq => by rw [hmem3]; exact hout2 q hq
  obtain ⟨m4, hm4, hs4_step, hb4, ha4, hpc4, hmem4, hrd4, hoth4, hacc3, htar3⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 100 (by omega) (by decide)
      3#6 19#5 (by decide) 0x69e2#16 24 (by omega) (by decide) rfl 24#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 100 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 100 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m3 s3 hb3 ha3 (dec_ldsp_3 m3 hb3) hpc3 hsp3 hout3
  let s4 : CPU := cpuPut (cpuAdvance s3 2) 19#5 (read64Mem s3.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 24))
  have hsp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth4 2#5 (by decide), hsp3]
  have hout4 : ∀ q, ¬stack e q → s4.mem q = m q := fun q hq => by rw [hmem4]; exact hout3 q hq
  obtain ⟨m5, hm5, hs5_step, hb5, ha5, hpc5, hmem5, hrd5, hoth5, hacc4, htar4⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 102 (by omega) (by decide)
      4#6 20#5 (by decide) 0x7a02#16 32 (by omega) (by decide) rfl 32#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 102 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 102 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m4 s4 hb4 ha4 (dec_ldsp_4 m4 hb4) hpc4 hsp4 hout4
  let s5 : CPU := cpuPut (cpuAdvance s4 2) 20#5 (read64Mem s4.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 32))
  have hsp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth5 2#5 (by decide), hsp4]
  have hout5 : ∀ q, ¬stack e q → s5.mem q = m q := fun q hq => by rw [hmem5]; exact hout4 q hq
  obtain ⟨m6, hm6, hs6_step, hb6, ha6, hpc6, hmem6, hrd6, hoth6, hacc5, htar5⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 104 (by omega) (by decide)
      5#6 21#5 (by decide) 0x7aa2#16 40 (by omega) (by decide) rfl 40#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 104 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 104 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m5 s5 hb5 ha5 (dec_ldsp_5 m5 hb5) hpc5 hsp5 hout5
  let s6 : CPU := cpuPut (cpuAdvance s5 2) 21#5 (read64Mem s5.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 40))
  have hsp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth6 2#5 (by decide), hsp5]
  have hout6 : ∀ q, ¬stack e q → s6.mem q = m q := fun q hq => by rw [hmem6]; exact hout5 q hq
  obtain ⟨m7, hm7, hs7_step, hb7, ha7, hpc7, hmem7, hrd7, hoth7, hacc6, htar6⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 106 (by omega) (by decide)
      6#6 22#5 (by decide) 0x7b42#16 48 (by omega) (by decide) rfl 48#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 106 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 106 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m6 s6 hb6 ha6 (dec_ldsp_6 m6 hb6) hpc6 hsp6 hout6
  let s7 : CPU := cpuPut (cpuAdvance s6 2) 22#5 (read64Mem s6.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 48))
  have hsp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth7 2#5 (by decide), hsp6]
  have hout7 : ∀ q, ¬stack e q → s7.mem q = m q := fun q hq => by rw [hmem7]; exact hout6 q hq
  obtain ⟨m8, hm8, hs8_step, hb8, ha8, hpc8, hmem8, hrd8, hoth8, hacc7, htar7⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 108 (by omega) (by decide)
      7#6 23#5 (by decide) 0x7be2#16 56 (by omega) (by decide) rfl 56#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 108 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 108 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m7 s7 hb7 ha7 (dec_ldsp_7 m7 hb7) hpc7 hsp7 hout7
  let s8 : CPU := cpuPut (cpuAdvance s7 2) 23#5 (read64Mem s7.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 56))
  have hsp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth8 2#5 (by decide), hsp7]
  have hout8 : ∀ q, ¬stack e q → s8.mem q = m q := fun q hq => by rw [hmem8]; exact hout7 q hq
  obtain ⟨m9, hm9, hs9_step, hb9, ha9, hpc9, hmem9, hrd9, hoth9, hacc8, htar8⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 110 (by omega) (by decide)
      8#6 24#5 (by decide) 0x6c06#16 64 (by omega) (by decide) rfl 64#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 110 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 110 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m8 s8 hb8 ha8 (dec_ldsp_8 m8 hb8) hpc8 hsp8 hout8
  let s9 : CPU := cpuPut (cpuAdvance s8 2) 24#5 (read64Mem s8.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 64))
  have hsp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth9 2#5 (by decide), hsp8]
  have hout9 : ∀ q, ¬stack e q → s9.mem q = m q := fun q hq => by rw [hmem9]; exact hout8 q hq
  obtain ⟨m10, hm10, hs10_step, hb10, ha10, hpc10, hmem10, hrd10, hoth10, hacc9, htar9⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 112 (by omega) (by decide)
      9#6 25#5 (by decide) 0x6ca6#16 72 (by omega) (by decide) rfl 72#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 112 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 112 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m9 s9 hb9 ha9 (dec_ldsp_9 m9 hb9) hpc9 hsp9 hout9
  let s10 : CPU := cpuPut (cpuAdvance s9 2) 25#5 (read64Mem s9.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 72))
  have hsp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth10 2#5 (by decide), hsp9]
  have hout10 : ∀ q, ¬stack e q → s10.mem q = m q := fun q hq => by rw [hmem10]; exact hout9 q hq
  obtain ⟨m11, hm11, hs11_step, hb11, ha11, hpc11, hmem11, hrd11, hoth11, hacc10, htar10⟩ :=
    step_one_ldsp e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 114 (by omega) (by decide)
      10#6 26#5 (by decide) 0x6d46#16 80 (by omega) (by decide) rfl 80#12 rfl (by decide)
      (by change lHalf a.preset hi1 lo1 hi2 lo2 114 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 114 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) m10 s10 hb10 ha10 (dec_ldsp_10 m10 hb10) hpc10 hsp10 hout10
  let s11 : CPU := cpuPut (cpuAdvance s10 2) 26#5 (read64Mem s10.mem ((e.cpu.reg 2#5 - 96#64) + BitVec.ofNat 64 80))
  have hsp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 96#64 := by rw [hoth11 2#5 (by decide), hsp10]
  have hout11 : ∀ q, ¬stack e q → s11.mem q = m q := fun q hq => by rw [hmem11]; exact hout10 q hq
  have hmem_s11 : s11.mem = s0.mem := by
    rw [hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hra_s11 : s11.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
        hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
        hoth3 _ (by decide), hoth2 _ (by decide), hrd1]; exact hinv0.2.1
  have ha0_s11 : s11.reg 10#5 = retVal := by
    rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
        hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
        hoth3 _ (by decide), hoth2 _ (by decide), hoth1 _ (by decide), ha0_val]
  have hpres_s11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · contradiction
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
          hoth3 _ (by decide), hoth2 _ (by decide), hoth1 _ (by decide)]; exact hkeep0 3 (by simp)
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
          hoth3 _ (by decide), hoth2 _ (by decide), hoth1 _ (by decide)]; exact hkeep0 4 (by simp)
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
          hoth3 _ (by decide), hoth2 _ (by decide), hoth1 _ (by decide)]; exact hkeep0 8 (by simp)
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
          hoth3 _ (by decide), hrd2, hmem1]; exact hinv0.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
          hrd3, hmem2, hmem1]; exact hinv0.2.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide),
          hrd4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide),
          hrd5, hmem4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide),
          hrd6, hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hrd7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.2.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide),
          hrd8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.2.2.2.2.1
    · rw [hoth11 _ (by decide), hoth10 _ (by decide),
          hrd9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.2.2.2.2.2.1
    · rw [hoth11 _ (by decide),
          hrd10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinv0.2.2.2.2.2.2.2.2.2.2.1
    · rw [hrd11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
      exact hinv0.2.2.2.2.2.2.2.2.2.2.2
    · rw [hoth11 _ (by decide), hoth10 _ (by decide), hoth9 _ (by decide), hoth8 _ (by decide),
          hoth7 _ (by decide), hoth6 _ (by decide), hoth5 _ (by decide), hoth4 _ (by decide),
          hoth3 _ (by decide), hoth2 _ (by decide), hoth1 _ (by decide)]; exact hkeep0 27 (by simp)
  let evs : List Event :=
    [mkEvent s0 (.Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))),
     mkEvent s1 (.Make_instruction_C (.C_LDSP (1#6, .Regidx 9#5))),
     mkEvent s2 (.Make_instruction_C (.C_LDSP (2#6, .Regidx 18#5))),
     mkEvent s3 (.Make_instruction_C (.C_LDSP (3#6, .Regidx 19#5))),
     mkEvent s4 (.Make_instruction_C (.C_LDSP (4#6, .Regidx 20#5))),
     mkEvent s5 (.Make_instruction_C (.C_LDSP (5#6, .Regidx 21#5))),
     mkEvent s6 (.Make_instruction_C (.C_LDSP (6#6, .Regidx 22#5))),
     mkEvent s7 (.Make_instruction_C (.C_LDSP (7#6, .Regidx 23#5))),
     mkEvent s8 (.Make_instruction_C (.C_LDSP (8#6, .Regidx 24#5))),
     mkEvent s9 (.Make_instruction_C (.C_LDSP (9#6, .Regidx 25#5))),
     mkEvent s10 (.Make_instruction_C (.C_LDSP (10#6, .Regidx 26#5)))]
  refine ⟨m11, s11, evs, ?_, hb11, ha11, hpc11, hmem_s11, hsp11, ha0_s11, hra_s11, hpres_s11, ?_, ?_, ?_, rfl, ?_⟩
  · intro mFinal sFinal evPost hPost
    exact SailDWalk.step rfl rfl hm1 hs1_step ha1 (SailDWalk.step rfl rfl hm2 hs2_step ha2
      (SailDWalk.step rfl rfl hm3 hs3_step ha3 (SailDWalk.step rfl rfl hm4 hs4_step ha4
      (SailDWalk.step rfl rfl hm5 hs5_step ha5 (SailDWalk.step rfl rfl hm6 hs6_step ha6
      (SailDWalk.step rfl rfl hm7 hs7_step ha7 (SailDWalk.step rfl rfl hm8 hs8_step ha8
      (SailDWalk.step rfl rfl hm9 hs9_step ha9 (SailDWalk.step rfl rfl hm10 hs10_step ha10
      (SailDWalk.step rfl rfl hm11 hs11_step ha11 hPost))))))))))
  · have hstk0 : (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 96#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      simpa using caller_access_in_stack e m a hadm 0 (by omega) false
    simp [evs, dataBytes, mkEvent, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9, hacc10,
      hstk0, caller_access_in_stack e m a hadm]
  · simp [evs, dataBytes, mkEvent, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9, hacc10]
  · simp [evs, calls, mkEvent, htar0, htar1, htar2, htar3, htar4, htar5, htar6, htar7, htar8, htar9, htar10]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEvent, hsp0, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9, hsp10]

private theorem caller_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (retVal : Addr) (s0 : CPU) (m0 : SailMachine)
    (hb0 : ScalarBoard m0) (ha0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 0x5e)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 96#64)
    (ha0_val : s0.reg 10#5 = retVal)
    (hkeep0 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hinv0 : SavedStackInv e m s0.mem) :
    ∃ mf sf evs,
      SailDWalk e.canRead 0 m0 s0 mf sf evs ∧
      ScalarBoard mf ∧ StateAgrees e.canRead mf sf ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.mem = s0.mem ∧
      sf.reg 10#5 = retVal ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      evs.length = 13 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 96#64) := by
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  obtain ⟨m11, s11, evsL, hwalkL, hb11, ha11, hpc11, hmem_s11, hsp11, ha0_s11, hra_s11, hpres_s11,
      hLrd, hLwr, hLcal, hLlen, hLsp⟩ :=
    caller_epilogue_loads e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm retVal s0 m0
      hb0 ha0 hpc0 hsp0 ha0_val hkeep0 hinv0
  have hout11 : ∀ q, ¬stack e q → s11.mem q = m q := fun q hq => by rw [hmem_s11]; exact hinv0.1 q hq
  -- Step 0x74: c.addi16sp +96
  have hadd96 : (e.cpu.reg 2#5 - 96#64) + (0x060#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 := by
    rw [show (0x060#12 : BitVec 12).signExtend 64 = 96#64 from by decide, BitVec.sub_add_cancel]
  let inst11 : instruction := .Make_instruction_C (.C_ADDI16SP 6#6)
  obtain ⟨m12, hm12, hb12, hag12⟩ := step_rvc_gpr m11 s11 hb11 ha11 e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x74 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hpc11]; exact caller_span e.base hImg hWinMain.noWrap 0x74 2 (by omega))
    (fun _ => by rw [hpc11]; exact caller_span e.base hImg hWinMain.noWrap 0x74 4 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s11 hout11) hpc11 0x6125#16
    (by change lHalf a.preset hi1 lo1 hi2 lo2 0x74 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x74 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
    (by decide) inst11 (.Make_instruction_I (.ITYPE (0x060#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (s11.reg 2#5 + (0x060#12 : BitVec 12).signExtend 64) (dec_rvc_addi16sp_pos96 m11 hb11)
    (by dsimp only [executeSupported, executeScalar, inst11]; rfl)
    (exec_ITYPE (setNextPC m11 (cpuAdvance s11 2).pc) s11 (ha11.regs.next _) 0x060#12 2#5 2#5 .ADDI)
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 inst11 := ⟨_, rfl⟩
  have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 2#5 (s11.reg 2#5 + (0x060#12 : BitVec 12).signExtend 64) := by
    rw [hs12]; rfl
  have ha12' : StateAgrees e.canRead m12 s12 := hs12_def ▸ hag12
  have hpc12 : s12.pc = e.base + BitVec.ofNat 64 0x76 := by
    rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hpc11, BitVec.add_assoc]; rfl
  have hmem12 : s12.mem = s11.mem := by rw [hs12_def]; rfl
  have hout12 : ∀ q, ¬stack e q → s12.mem q = m q := fun q hq => by rw [hmem12]; exact hout11 q hq
  have hsp12 : s12.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs12_def, cpuPut_reg]; simp only [show ¬((2#5 : Reg) = 0) by decide, ↓reduceIte, hsp11, hadd96]
  have hra12 : s12.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs12_def, cpuPut_reg]; simp [hra_s11]
  have hra12_even : (s12.reg 1#5).toNat % 2 = 0 := by rw [hra12]; exact hadm.raEven
  -- Step 0x76: c.jr ra
  let inst12 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
  obtain ⟨mf, hm13, hbf, hagf⟩ := step_rvc_jr m12 s12 hb12 ha12' e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x76 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hpc12]; exact caller_span e.base hImg hWinMain.noWrap 0x76 2 (by omega))
    (fun h => by
      rw [hpc12] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base_local hAlignMain (off := 0x76) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s12 hout12) hpc12
    (by change lHalf a.preset hi1 lo1 hi2 lo2 0x76 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x76 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
    hra12_even
  obtain ⟨sf, hsf⟩ : ∃ sf, sf = cpuStep s12 inst12 := ⟨_, rfl⟩
  have hsf_def : sf = { s12 with pc := s12.reg 1#5 } := by rw [hsf]; rfl
  have haf' : StateAgrees e.canRead mf sf := hsf_def ▸ hagf
  have ha0_f : sf.reg 10#5 = retVal := by
    rw [hsf_def, cpu_with_pc_reg, hs12_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, ha0_s11]
  have hpres_f : ∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hsf_def, cpu_with_pc_reg]
    by_cases hr2 : r = 2
    · subst hr2; exact hsp12
    · rw [hs12_def]
      have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
        have h15 : r ∈ lp64dPreservedRegs := hr
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at h15
        rcases h15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · contradiction
        all_goals decide
      rw [cpuPut_reg_ne _ hne2, cpuAdvance_reg]
      exact hpres_s11 r hr hr2
  let evs : List Event := evsL ++ [mkEvent s11 inst11, mkEvent s12 inst12]
  refine ⟨mf, sf, evs, ?_, hbf, haf', by rw [hsf_def, cpu_with_pc_reg, hra12],
    by rw [hsf_def, cpu_with_pc_mem, hmem12, hmem_s11], ha0_f, hpres_f, ?_, ?_, ?_, ?_, ?_⟩
  · exact hwalkL _ _ _ (SailDWalk.step rfl rfl hm12 hs12 ha12' (SailDWalk.done rfl hm13 hsf haf'))
  · have hLrd' : dataBytes e false evsL = [] := hLrd
    unfold dataBytes at hLrd' ⊢
    simp only [evs, List.flatMap_append, List.filter_append]
    simp only [mkEvent, dataAccessesAt, inst11, inst12, List.flatMap_cons,
      List.flatMap_nil, List.filter_nil, List.append_nil]
    exact hLrd'
  · have hLwr' : dataBytes e true evsL = [] := hLwr
    unfold dataBytes at hLwr' ⊢
    simp only [evs, List.flatMap_append, List.filter_append]
    simp only [mkEvent, dataAccessesAt, inst11, inst12, List.flatMap_cons,
      List.flatMap_nil, List.filter_nil, List.append_nil]
    exact hLwr'
  · have hLcal' : calls e evsL = [] := hLcal
    unfold calls at hLcal' ⊢
    simp only [evs, List.filterMap_append]
    simp only [mkEvent, targetAt, inst11, inst12, Option.map_none, List.filterMap_cons, List.filterMap_nil, List.append_nil]
    exact hLcal'
  · simp [evs, hLlen]
  · intro ev hev
    simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hev | rfl | rfl
    · exact Or.inr (hLsp ev hev)
    · exact Or.inr hsp11
    · exact Or.inl hsp12

/-! ## Pure Observable Trace Summary & Branch 2 (`0x38..0x78`) -/

private def a1Args (a : Args) : Lantern.Reference.IsWithinSlotRange.Args :=
  ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩

private def a2Args (a : Args) : Lantern.Reference.IsWithinSlotRange.Args :=
  ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩

private def check2Reads (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
    c1Accesses m (a2Args a)
  else []

private def check2Calls (a : Args) : List String :=
  if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
    ["lantern_is_within_slot_range"]
  else []

private def check2Steps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.epoch + 1 < 2 ^ 64 then
    if (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
      10 + c1Steps m (a2Args a) + 1 + 13
    else
      4 + 1 + 13
  else
    2 + 1 + 13

private def fnReads (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if a.epoch * slotsPerEpoch a.preset < 2 ^ 64 then
    let f1 := Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a)
    if f1 ≠ 0 then c1Accesses m (a1Args a)
    else c1Accesses m (a1Args a) ++ check2Reads m a
  else check2Reads m a

private def fnCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if a.epoch * slotsPerEpoch a.preset < 2 ^ 64 then
    let f1 := Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a)
    if f1 ≠ 0 then ["lantern_is_within_slot_range"]
    else ["lantern_is_within_slot_range"] ++ check2Calls a
  else check2Calls a

private def fnSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  15 + 2 +
    if a.epoch * slotsPerEpoch a.preset < 2 ^ 64 then
      let f1 := Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a)
      if f1 ≠ 0 then 5 + c1Steps m (a1Args a) + 1 + 13
      else 5 + c1Steps m (a1Args a) + 1 + check2Steps m a
    else check2Steps m a

private theorem fnSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    fnSteps m a ≤ 111 := by
  dsimp only [fnSteps, check2Steps]
  have h1 := c1Steps_le m (a1Args a)
  have h2 := c1Steps_le m (a2Args a)
  repeat (first | split | omega)

private theorem preset_srli_decode (p : Preset) (m : SailMachine) (b : ScalarBoard m)
    (w32 : BitVec 32) (hw : w32 = (if p = .mainnet then 0x03b95293#32 else 0x03d95293#32)) :
    (ext_decode w32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP ((if p = .mainnet then 59#6 else 61#6), .Regidx 18#5, .Regidx 5#5, .SRLI))) m := by
  subst hw; cases p
  · exact dec_srli_59_18_5 m b
  · exact dec_srli_61_18_5 m b

private theorem preset_srli2_decode (p : Preset) (m : SailMachine) (b : ScalarBoard m)
    (w32 : BitVec 32) (hw : w32 = (if p = .mainnet then 0x03b2d313#32 else 0x03d2d313#32)) :
    (ext_decode w32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP ((if p = .mainnet then 59#6 else 61#6), .Regidx 5#5, .Regidx 6#5, .SRLI))) m := by
  subst hw; cases p
  · exact dec_srli_59_5_6 m b
  · exact dec_srli_61_5_6 m b

private theorem preset_slli1_decode (p : Preset) (m : SailMachine) (b : ScalarBoard m)
    (w32 : BitVec 32) (hw : w32 = (if p = .mainnet then 0x00591593#32 else 0x00391593#32)) :
    (ext_decode w32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP ((if p = .mainnet then 5#6 else 3#6), .Regidx 18#5, .Regidx 11#5, .SLLI))) m := by
  subst hw; cases p
  · exact dec_slli_5_18_11 m b
  · exact dec_slli_3_18_11 m b

private theorem preset_slli2_decode (p : Preset) (m : SailMachine) (b : ScalarBoard m)
    (w32 : BitVec 32) (hw : w32 = (if p = .mainnet then 0x00529593#32 else 0x00329593#32)) :
    (ext_decode w32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP ((if p = .mainnet then 5#6 else 3#6), .Regidx 5#5, .Regidx 11#5, .SLLI))) m := by
  subst hw; cases p
  · exact dec_slli_5_5_11 m b
  · exact dec_slli_3_5_11 m b

private theorem preset_cli_decode (p : Preset) (m : SailMachine) (b : ScalarBoard m)
    (hw16 : BitVec 16) (hw : hw16 = (if p = .mainnet then 0x467d#16 else 0x461d#16)) :
    (ext_decode_compressed hw16).run m =
      .ok (.Make_instruction_C (.C_LI ((if p = .mainnet then 31#6 else 7#6), .Regidx 12#5))) m := by
  subst hw; cases p
  · exact dec_cli_31 m b
  · exact dec_cli_7 m b

private theorem shiftRight_ofNat_eq {p : Preset} {ep : Nat} (hep : ep < 2 ^ 64) :
    (BitVec.ofNat 64 ep >>> (if p = .mainnet then 59#6 else 61#6).toNat) =
      BitVec.ofNat 64 (ep >>> (64 - log2SlotsPerEpoch p)) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (if p = .mainnet then 59#6 else 61#6).toNat = 64 - log2SlotsPerEpoch p := by cases p <;> decide
  have hlt : ep >>> (64 - log2SlotsPerEpoch p) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hep
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, hsh]

private theorem shiftLeft_ofNat_eq {p : Preset} {ep : Nat} (hm : ep * slotsPerEpoch p < 2 ^ 64) :
    (BitVec.ofNat 64 ep <<< (if p = .mainnet then 5#6 else 3#6).toNat) =
      BitVec.ofNat 64 (ep * slotsPerEpoch p) := by
  apply BitVec.eq_of_toNat_eq
  have hep : ep < 2 ^ 64 := by
    have hp : 1 ≤ slotsPerEpoch p := slotsPerEpoch_pos p
    calc ep ≤ ep * slotsPerEpoch p := Nat.le_mul_of_pos_right _ hp
      _ < 2 ^ 64 := hm
  have hsh : (if p = .mainnet then 5#6 else 3#6).toNat = log2SlotsPerEpoch p := by cases p <;> decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep, BitVec.toNat_ofNat,
    hsh, Nat.shiftLeft_eq, ← slotsPerEpoch_eq_pow, Nat.mod_eq_of_lt hm]

private theorem shift_zero_iff_bv {p : Preset} {ep : Nat} (hep : ep < 2 ^ 64) :
    (BitVec.ofNat 64 ep >>> (if p = .mainnet then 59#6 else 61#6).toNat) = 0#64 ↔
      ep * slotsPerEpoch p < 2 ^ 64 := by
  rw [shiftRight_ofNat_eq hep, ← shift_zero_iff_mul_lt hep]
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hep)] at h1
    exact h1
  · intro h; rw [h]

private theorem cli_slots_val (p : Preset) :
    (BitVec.signExtend 64 (BitVec.signExtend 12 (if p = .mainnet then 31#6 else 7#6))) =
      BitVec.ofNat 64 (slotsPerEpoch p - 1) := by
  cases p <;> decide

private theorem c1Accesses_within_store (m : Lantern.Reference.Memory) (x : Lantern.Reference.IsWithinSlotRange.Args)
    (hfit : Fits x.store 2224) (da : DataAccess) (hda : da ∈ c1Accesses m x) :
    da.write = false ∧ ∀ q ∈ DataAccess.addresses da, Within x.store 2224 q := by
  have hwithin_field (off : Nat) (hoff : off + 8 ≤ 2224) (q : Lantern.Reference.Address)
      (hq : q ∈ DataAccess.addresses ⟨false, addr (x.store + off), 8⟩) : Within x.store 2224 q := by
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    unfold Within addr at ⊢
    unfold Fits at hfit
    have hsum : x.store + off + j < 2 ^ 64 := by omega
    rw [addr_add_nat (x.store + off) j hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
    omega
  have hslot_acc (sVal : Nat) (da' : DataAccess) (h' : da' ∈ c1SlotTimeAcc m x sVal) :
      da'.write = false ∧ ∀ q ∈ DataAccess.addresses da', Within x.store 2224 q := by
    unfold c1SlotTimeAcc at h'
    split at h'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl
      · exact ⟨rfl, hwithin_field 416 (by omega)⟩
      · exact ⟨rfl, hwithin_field 16 (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      subst h'
      exact ⟨rfl, hwithin_field 416 (by omega)⟩
  unfold c1Accesses at hda
  dsimp only at hda
  split at hda
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with h | rfl
    · exact hslot_acc _ _ h
    · exact ⟨rfl, hwithin_field 640 (by omega)⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with ((h | rfl) | h) | rfl
    · exact hslot_acc _ _ h
    · exact ⟨rfl, hwithin_field 640 (by omega)⟩
    · exact hslot_acc _ _ h
    · exact ⟨rfl, hwithin_field 640 (by omega)⟩

private theorem fnReads_within_store (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.store 2224) (da : DataAccess) (hda : da ∈ fnReads m a) :
    da.write = false ∧ ∀ q ∈ DataAccess.addresses da, spec.readable m a q := by
  have hchk : da ∈ check2Reads m a → da.write = false ∧ ∀ q ∈ DataAccess.addresses da, spec.readable m a q := by
    intro h
    unfold check2Reads at h
    split at h
    · exact c1Accesses_within_store m (a2Args a) hfit da h
    · cases h
  unfold fnReads at hda
  dsimp only at hda
  split at hda
  · split at hda
    · exact c1Accesses_within_store m (a1Args a) hfit da hda
    · rcases List.mem_append.mp hda with h | h
      · exact c1Accesses_within_store m (a1Args a) hfit da h
      · exact hchk h
  · exact hchk hda

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp only [calls, List.filterMap_append]

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp only [dataBytes, List.flatMap_append, List.filter_append]

set_option maxHeartbeats 12000000 in
private theorem check2_and_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c1Base : Addr) (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hText : e.textBytes = 120)
    (hImg : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true)
    (hPlaced : e.placed = (RAMWindow e.base 120 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 120, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 hi2 lo2 i))
    (hReach2 : (e.base + 0x52#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c1Base)
    (hName1 : e.calleeName c1Base = "lantern_is_within_slot_range")
    (hWin1 : RAMWindow c1Base 116) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 116, e.canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hProps1 : ∀ q, Within c1Base.toNat 116 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)
    (hCode1 : ∀ i < 114, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = c1LinkedByte i)
    (hRamWin : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a)
    (s0 : CPU) (m0 : SailMachine)
    (hb0 : ScalarBoard m0) (ha0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 0x38)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 96#64)
    (hs1_0 : s0.reg 9#5 = addr a.store)
    (hs2_0 : s0.reg 18#5 = BitVec.ofNat 64 a.epoch)
    (hs3_0 : s0.reg 19#5 = BitVec.ofNat 64 a.current_time_ms)
    (hkeep0 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hinv0 : SavedStackInv e m s0.mem) :
    let sp1 := e.cpu.reg 2#5 - 96#64
    let retNat :=
      if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
        Lantern.Reference.IsWithinSlotRange.expectedFlag m (a2Args a)
      else 0
    ∃ mf sf evs,
      SailDWalk e.canRead 0 m0 s0 mf sf evs ∧
      ScalarBoard mf ∧ StateAgrees e.canRead mf sf ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.mem = s0.mem ∧
      (sf.reg 10#5).toNat = retNat ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (dataBytes e false evs).length ≥ 0 ∧
      dataBytes e false evs = ((check2Reads m a).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = [] ∧
      calls e evs = check2Calls a ∧
      evs.length = check2Steps m a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = sp1) := by
  intro sp1 retNat
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  obtain ⟨_, _, hep_lt, hcur_lt, hdur_pos, hclk_lt⟩ := id hent
  -- Step 0x38: addi t0, s2, 1
  let inst38 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 18#5, .Regidx 5#5, .ADDI))
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_base_gpr m0 s0 hb0 ha0 e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x38 (by omega) hWinMain hAlignMain (by decide)
    (fun _ => by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap 0x38 4 (by omega))
    (fun _ => by rw [hpc0]; exact caller_span e.base hImg hWinMain.noWrap 0x38 2 (by omega))
    (fun _ => by rw [hpc0, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x3a 2 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s0 hinv0.1) hpc0 0x00190293#32
    (by change lWord a.preset hi1 lo1 hi2 lo2 0x38 = _; rw [lWord_nonreloc a.preset hi1 lo1 hi2 lo2 0x38 (Or.inr (Or.inr (Or.inl (by decide))))
          (Or.inr (Or.inr (Or.inl (by decide)))) (Or.inr (Or.inr (Or.inl (by decide))))
          (Or.inr (Or.inr (Or.inl (by decide))))]; cases a.preset <;> decide)
    (by rw [linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x39 (Or.inr (Or.inr (Or.inl (by decide)))),
          linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x38 (Or.inr (Or.inr (Or.inl (by decide))))]; cases a.preset <;> decide)
    inst38 5#5 (s0.reg 18#5 + 1#64) (dec_addi_1_18_5 m0 hb0)
    (by simpa [inst38, show (1#12 : BitVec 12).signExtend 64 = 1#64 from by decide] using
      exec_ITYPE (setNextPC m0 (cpuAdvance s0 4).pc) s0 (ha0.regs.next _) 1#12 18#5 5#5 .ADDI)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 inst38 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 5#5 (s0.reg 18#5 + 1#64) := by rw [hs1]; rfl
  have ha1' : StateAgrees e.canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 0x3c := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hmem1 : s1.mem = s0.mem := by rw [hs1_def]; rfl
  have hsp1 : s1.reg 2#5 = sp1 := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hsp0]
  have hs1_s1 : s1.reg 9#5 = addr a.store := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hs1_0]
  have hs1_s3 : s1.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hs3_0]
  have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (a.epoch + 1) := by
    rw [hs1_def, cpuPut_reg_self _ (by decide), hs2_0, ← BitVec.ofNat_add]
  have hkeep1 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_def]
    have hne5 : BitVec.ofNat 5 r ≠ 5#5 := by
      rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
    rw [cpuPut_reg_ne _ hne5, cpuAdvance_reg]; exact hkeep0 r hr
  -- Step 0x3c: beq t0, zero, +32 (0x5c)
  let inst3c : instruction := .Make_instruction_B (.BTYPE (32#13, .Regidx 0#5, .Regidx 5#5, .BEQ))
  let target3c := s1.pc + (32#13 : BitVec 13).signExtend 64
  have hbeq_exec := run_BTYPE_BEQ (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _)
    (hb1.of_system (SystemRegistersAgree.setNextPC m1 _)) 5#5 0#5 32#13 (by decide)
    (by rw [hpc1]; exact mod2_of_base_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_base_branch m1 s1 hb1 ha1' e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x3c (by omega) hWinMain hAlignMain (by decide)
    (fun _ => by rw [hpc1]; exact caller_span e.base hImg hWinMain.noWrap 0x3c 4 (by omega))
    (fun _ => by rw [hpc1]; exact caller_span e.base hImg hWinMain.noWrap 0x3c 2 (by omega))
    (fun _ => by rw [hpc1, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x3e 2 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s1 (fun q hq => by rw [hmem1]; exact hinv0.1 q hq))
    hpc1 0x02028063#32 (by simp [linkedByte]) (by simp [linkedByte]; decide)
    inst3c (decide (s1.reg 5#5 = s1.reg 0#5)) target3c (dec_beq_5_32 m1 hb1)
    (by simpa only [decide_eq_true_eq] using hbeq_exec)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 inst3c := ⟨_, rfl⟩
  have ha2' : StateAgrees e.canRead m2 s2 := by
    rw [hs2]; change StateAgrees e.canRead m2 (if s1.reg 5#5 = s1.reg 0#5 then { s1 with pc := s1.pc + 32#64 } else cpuAdvance s1 4)
    by_cases hc : s1.reg 5#5 = s1.reg 0#5
    · simpa [hc, target3c, show (32#13 : BitVec 13).signExtend 64 = 32#64 from by decide] using hag2
    · simpa [hc, cpuAdvance] using hag2
  by_cases hep1 : a.epoch + 1 < 2 ^ 64
  · have hne0 : s1.reg 5#5 ≠ s1.reg 0#5 := by
      rw [hs1_t0, show s1.reg 0#5 = 0#64 from rfl]
      intro h
      have hn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep1] at hn
      simp at hn
    have hs2_eq : s2 = cpuAdvance s1 4 := by rw [hs2]; simp [cpuStep, inst3c, hne0]
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 0x40 := by
      rw [hs2_eq, cpuAdvance_pc, hpc1, BitVec.add_assoc]; rfl
    have hmem2 : s2.mem = s0.mem := by rw [hs2_eq, cpuAdvance_mem, hmem1]
    have hsp2 : s2.reg 2#5 = sp1 := by rw [hs2_eq, cpuAdvance_reg, hsp1]
    have hs2_s1 : s2.reg 9#5 = addr a.store := by rw [hs2_eq, cpuAdvance_reg, hs1_s1]
    have hs2_s3 : s2.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs2_eq, cpuAdvance_reg, hs1_s3]
    have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 (a.epoch + 1) := by rw [hs2_eq, cpuAdvance_reg, hs1_t0]
    have hkeep2 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2_eq, cpuAdvance_reg]; exact hkeep1 r hr
    -- Step 0x40: srli t1, t0, sh
    let sh := if a.preset = .mainnet then 59#6 else 61#6
    let w40 := if a.preset = .mainnet then 0x03b2d313#32 else 0x03d2d313#32
    let inst40 : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx 5#5, .Regidx 6#5, .SRLI))
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_base_gpr m2 s2 hb2 ha2' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x40 (by omega) hWinMain hAlignMain (by decide)
      (fun _ => by rw [hpc2]; exact caller_span e.base hImg hWinMain.noWrap 0x40 4 (by omega))
      (fun _ => by rw [hpc2]; exact caller_span e.base hImg hWinMain.noWrap 0x40 2 (by omega))
      (fun _ => by rw [hpc2, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x42 2 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s2 (fun q hq => by rw [hmem2]; exact hinv0.1 q hq))
      hpc2 w40
      (by dsimp only [w40]; change lWord a.preset hi1 lo1 hi2 lo2 0x40 = _; rw [lWord_nonreloc a.preset hi1 lo1 hi2 lo2 0x40 (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
            (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))) (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
            (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))]
          cases a.preset <;> decide)
      (by rw [linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x41 (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))),
            linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x40 (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))]
          cases a.preset <;> decide)
      inst40 6#5 (s2.reg 5#5 >>> sh.toNat) (preset_srli2_decode a.preset m2 hb2 w40 rfl)
      (exec_SHIFTIOP (setNextPC m2 (cpuAdvance s2 4).pc) s2 (ha2'.regs.next _) sh 5#5 6#5 .SRLI)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 inst40 := ⟨_, rfl⟩
    have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 6#5 (s2.reg 5#5 >>> sh.toNat) := by rw [hs3]; rfl
    have ha3' : StateAgrees e.canRead m3 s3 := hs3_def ▸ hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 0x44 := by
      rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
    have hmem3 : s3.mem = s0.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hmem2]
    have hsp3 : s3.reg 2#5 = sp1 := by rw [hs3_def, cpuPut_reg]; simp [hsp2]
    have hs3_s1 : s3.reg 9#5 = addr a.store := by rw [hs3_def, cpuPut_reg]; simp [hs2_s1]
    have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (a.epoch + 1) := by rw [hs3_def, cpuPut_reg]; simp [hs2_t0]
    have hs3_s3 : s3.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs3_def, cpuPut_reg]; simp [hs2_s3]
    have hs3_t1 : s3.reg 6#5 = BitVec.ofNat 64 ((a.epoch + 1) >>> (64 - log2SlotsPerEpoch a.preset)) := by
      rw [hs3_def, cpuPut_reg]; simp only [show ¬((6#5 : Reg) = 0) by decide, ↓reduceIte, hs2_t0]
      exact shiftRight_ofNat_eq hep1
    have hkeep3 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_def]
      have hne6 : BitVec.ofNat 5 r ≠ 6#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne6, cpuAdvance_reg]; exact hkeep2 r hr
    -- Step 0x44: bne t1, zero, +24 (0x5c)
    let inst44 : instruction := .Make_instruction_B (.BTYPE (24#13, .Regidx 0#5, .Regidx 6#5, .BNE))
    let target44 := s3.pc + (24#13 : BitVec 13).signExtend 64
    have hbne_exec := run_BTYPE_BNE (setNextPC m3 (cpuAdvance s3 4).pc) s3 (ha3'.regs.next _)
      (hb3.of_system (SystemRegistersAgree.setNextPC m3 _)) 6#5 0#5 24#13 (by decide)
      (by rw [hpc3]; exact mod2_of_base_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_base_branch m3 s3 hb3 ha3' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x44 (by omega) hWinMain hAlignMain (by decide)
      (fun _ => by rw [hpc3]; exact caller_span e.base hImg hWinMain.noWrap 0x44 4 (by omega))
      (fun _ => by rw [hpc3]; exact caller_span e.base hImg hWinMain.noWrap 0x44 2 (by omega))
      (fun _ => by rw [hpc3, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x46 2 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s3 (fun q hq => by rw [hmem3]; exact hinv0.1 q hq))
      hpc3 0x00031c63#32 (by simp [linkedByte]) (by simp [linkedByte]; decide)
      inst44 (decide (s3.reg 6#5 ≠ s3.reg 0#5)) target44 (dec_bne_6_24 m3 hb3)
      (by simpa only [decide_eq_true_eq] using hbne_exec)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 inst44 := ⟨_, rfl⟩
    have ha4' : StateAgrees e.canRead m4 s4 := by
      rw [hs4]; change StateAgrees e.canRead m4 (if s3.reg 6#5 ≠ s3.reg 0#5 then { s3 with pc := s3.pc + 24#64 } else cpuAdvance s3 4)
      by_cases hc : s3.reg 6#5 ≠ s3.reg 0#5
      · simpa [hc, target44, show (24#13 : BitVec 13).signExtend 64 = 24#64 from by decide] using hag4
      · simpa [hc, cpuAdvance] using hag4
    have hcmp4 : (s3.reg 6#5 = s3.reg 0#5) ↔ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 := by
      rw [hs3_t1, show s3.reg 0#5 = 0#64 from rfl, ← shiftRight_ofNat_eq hep1]
      exact shift_zero_iff_bv hep1
    by_cases hm2_lt : (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64
    · have heq0 : s3.reg 6#5 = s3.reg 0#5 := hcmp4.mpr hm2_lt
      have hs4_eq : s4 = cpuAdvance s3 4 := by rw [hs4]; simp [cpuStep, inst44, heq0]
      have hpc4 : s4.pc = e.base + BitVec.ofNat 64 0x48 := by
        rw [hs4_eq, cpuAdvance_pc, hpc3, BitVec.add_assoc]; rfl
      have hmem4 : s4.mem = s0.mem := by rw [hs4_eq, cpuAdvance_mem, hmem3]
      have hsp4 : s4.reg 2#5 = sp1 := by rw [hs4_eq, cpuAdvance_reg, hsp3]
      have hs4_s1 : s4.reg 9#5 = addr a.store := by rw [hs4_eq, cpuAdvance_reg, hs3_s1]
      have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (a.epoch + 1) := by rw [hs4_eq, cpuAdvance_reg, hs3_t0]
      have hs4_s3 : s4.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs4_eq, cpuAdvance_reg, hs3_s3]
      have hkeep4 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs4_eq, cpuAdvance_reg]; exact hkeep3 r hr
      -- 0x48: c.mv a0, s1
      let inst48 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 9#5))
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_rvc_gpr m4 s4 hb4 ha4' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x48 (by omega) hWinMain hAlignMain (by decide)
        (by rw [hpc4]; exact caller_span e.base hImg hWinMain.noWrap 0x48 2 (by omega))
        (fun _ => by rw [hpc4]; exact caller_span e.base hImg hWinMain.noWrap 0x48 4 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s4 (fun q hq => by rw [hmem4]; exact hinv0.1 q hq))
        hpc4 0x8526#16
        (by change lHalf a.preset hi1 lo1 hi2 lo2 0x48 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x48 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))]; cases a.preset <;> decide)
        (by decide) inst48 (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 0#5, .Regidx 10#5, .ADD)))
        10#5 (s4.reg 0#5 + s4.reg 9#5) (dec_mv_10_9 m4 hb4)
        (by dsimp only [executeSupported, executeScalar, inst48]; rfl)
        (exec_RTYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (ha4'.regs.next _) 9#5 0#5 10#5 .ADD)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 inst48 := ⟨_, rfl⟩
      have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 10#5 (s4.reg 9#5) := by rw [hs5]; rfl
      have ha5' : StateAgrees e.canRead m5 s5 := by rw [hs5_def]; simpa [CPU.reg] using hag5
      have hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x4a := by
        rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4, BitVec.add_assoc]; rfl
      have hmem5 : s5.mem = s0.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hmem4]
      have hsp5 : s5.reg 2#5 = sp1 := by rw [hs5_def, cpuPut_reg]; simp [hsp4]
      have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_s1]
      have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (a.epoch + 1) := by rw [hs5_def, cpuPut_reg]; simp [hs4_t0]
      have hs5_s3 : s5.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_s3]
      have hkeep5 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs5_def]
        have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
          rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne10, cpuAdvance_reg]; exact hkeep4 r hr
      -- 0x4a: slli a1, t0, sll
      let sll := if a.preset = .mainnet then 5#6 else 3#6
      let w4a := if a.preset = .mainnet then 0x00529593#32 else 0x00329593#32
      let inst4a : instruction := .Make_instruction_S (.SHIFTIOP (sll, .Regidx 5#5, .Regidx 11#5, .SLLI))
      obtain ⟨m6, hm6, hb6, hag6⟩ := step_base_gpr m5 s5 hb5 ha5' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x4a (by omega) hWinMain hAlignMain (by decide)
        (fun _ => by rw [hpc5]; exact caller_span e.base hImg hWinMain.noWrap 0x4a 4 (by omega))
        (fun _ => by rw [hpc5]; exact caller_span e.base hImg hWinMain.noWrap 0x4a 2 (by omega))
        (fun _ => by rw [hpc5, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x4c 2 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s5 (fun q hq => by rw [hmem5]; exact hinv0.1 q hq))
        hpc5 w4a
        (by dsimp only [w4a]; change lWord a.preset hi1 lo1 hi2 lo2 0x4a = _; rw [lWord_nonreloc a.preset hi1 lo1 hi2 lo2 0x4a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))]
            cases a.preset <;> decide)
        (by rw [linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x4b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))),
              linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x4a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))]
            cases a.preset <;> decide)
        inst4a 11#5 (s5.reg 5#5 <<< sll.toNat) (preset_slli2_decode a.preset m5 hb5 w4a rfl)
        (exec_SHIFTIOP (setNextPC m5 (cpuAdvance s5 4).pc) s5 (ha5'.regs.next _) sll 5#5 11#5 .SLLI)
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 inst4a := ⟨_, rfl⟩
      have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 11#5 (s5.reg 5#5 <<< sll.toNat) := by rw [hs6]; rfl
      have ha6' : StateAgrees e.canRead m6 s6 := hs6_def ▸ hag6
      have hpc6 : s6.pc = e.base + BitVec.ofNat 64 0x4e := by
        rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hpc5, BitVec.add_assoc]; rfl
      have hmem6 : s6.mem = s0.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hmem5]
      have hsp6 : s6.reg 2#5 = sp1 := by rw [hs6_def, cpuPut_reg]; simp [hsp5]
      have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
      have hs6_a1 : s6.reg 11#5 = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by
        rw [hs6_def, cpuPut_reg]; simp only [show ¬((11#5 : Reg) = 0) by decide, ↓reduceIte, hs5_t0]
        exact shiftLeft_ofNat_eq hm2_lt
      have hs6_s3 : s6.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_s3]
      have hkeep6 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs6_def]
        have hne11 : BitVec.ofNat 5 r ≠ 11#5 := by
          rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne11, cpuAdvance_reg]; exact hkeep5 r hr
      -- 0x4e: c.li a2, rng
      let imm4e := if a.preset = .mainnet then 31#6 else 7#6
      let hw4e := if a.preset = .mainnet then 0x467d#16 else 0x461d#16
      let inst4e : instruction := .Make_instruction_C (.C_LI (imm4e, .Regidx 12#5))
      obtain ⟨m7, hm7, hb7, hag7⟩ := step_rvc_gpr m6 s6 hb6 ha6' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x4e (by omega) hWinMain hAlignMain (by decide)
        (by rw [hpc6]; exact caller_span e.base hImg hWinMain.noWrap 0x4e 2 (by omega))
        (fun _ => by rw [hpc6]; exact caller_span e.base hImg hWinMain.noWrap 0x4e 4 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s6 (fun q hq => by rw [hmem6]; exact hinv0.1 q hq))
        hpc6 hw4e
        (by dsimp only [hw4e]; change lHalf a.preset hi1 lo1 hi2 lo2 0x4e = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x4e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))]; cases a.preset <;> decide)
        (by dsimp only [hw4e]; cases a.preset <;> decide) inst4e (.Make_instruction_I (.ITYPE (imm4e.signExtend 12, .Regidx 0#5, .Regidx 12#5, .ADDI)))
        12#5 (s6.reg 0#5 + (imm4e.signExtend 12).signExtend 64) (preset_cli_decode a.preset m6 hb6 hw4e rfl)
        (by dsimp only [executeSupported, executeScalar, inst4e]; rfl)
        (exec_ITYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (ha6'.regs.next _) (imm4e.signExtend 12) 0#5 12#5 .ADDI)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 inst4e := ⟨_, rfl⟩
      have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 12#5 (BitVec.ofNat 64 (slotsPerEpoch a.preset - 1)) := by
        rw [hs7]; dsimp only [inst4e, imm4e, cpuStep]; cases a.preset <;> rfl
      have ha7' : StateAgrees e.canRead m7 s7 := by
        rw [hs7_def]; dsimp only [imm4e] at hag7
        simpa [CPU.reg, cli_slots_val a.preset] using hag7
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 0x50 := by
        rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hpc6, BitVec.add_assoc]; rfl
      have hmem7 : s7.mem = s0.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hmem6]
      have hsp7 : s7.reg 2#5 = sp1 := by rw [hs7_def, cpuPut_reg]; simp [hsp6]
      have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_def, cpuPut_reg]; simp [hs6_a0]
      have hs7_a1 : s7.reg 11#5 = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by rw [hs7_def, cpuPut_reg]; simp [hs6_a1]
      have hs7_a2 : s7.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs7_def, cpuPut_reg]; simp
      have hs7_s3 : s7.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs7_def, cpuPut_reg]; simp [hs6_s3]
      have hkeep7 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs7_def]
        have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
          rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne12, cpuAdvance_reg]; exact hkeep6 r hr
      -- 0x50: c.mv a3, s3
      let inst50 : instruction := .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 19#5))
      obtain ⟨m8, hm8, hb8, hag8⟩ := step_rvc_gpr m7 s7 hb7 ha7' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x50 (by omega) hWinMain hAlignMain (by decide)
        (by rw [hpc7]; exact caller_span e.base hImg hWinMain.noWrap 0x50 2 (by omega))
        (fun _ => by rw [hpc7]; exact caller_span e.base hImg hWinMain.noWrap 0x50 4 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s7 (fun q hq => by rw [hmem7]; exact hinv0.1 q hq))
        hpc7 0x86ce#16
        (by change lHalf a.preset hi1 lo1 hi2 lo2 0x50 = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x50 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))]; cases a.preset <;> decide)
        (by decide) inst50 (.Make_instruction_R (.RTYPE (.Regidx 19#5, .Regidx 0#5, .Regidx 13#5, .ADD)))
        13#5 (s7.reg 0#5 + s7.reg 19#5) (dec_mv_13_19 m7 hb7)
        (by dsimp only [executeSupported, executeScalar, inst50]; rfl)
        (exec_RTYPE (setNextPC m7 (cpuAdvance s7 2).pc) s7 (ha7'.regs.next _) 19#5 0#5 13#5 .ADD)
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 inst50 := ⟨_, rfl⟩
      have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 13#5 (s7.reg 19#5) := by rw [hs8]; rfl
      have ha8' : StateAgrees e.canRead m8 s8 := by rw [hs8_def]; simpa [CPU.reg] using hag8
      have hpc8 : s8.pc = e.base + BitVec.ofNat 64 0x52 := by
        rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hpc7, BitVec.add_assoc]; rfl
      have hmem8 : s8.mem = s0.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hmem7]
      have hsp8 : s8.reg 2#5 = sp1 := by rw [hs8_def, cpuPut_reg]; simp [hsp7]
      have hs8_a0 : s8.reg 10#5 = addr a.store := by rw [hs8_def, cpuPut_reg]; simp [hs7_a0]
      have hs8_a1 : s8.reg 11#5 = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by rw [hs8_def, cpuPut_reg]; simp [hs7_a1]
      have hs8_a2 : s8.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs8_def, cpuPut_reg]; simp [hs7_a2]
      have hs8_a3 : s8.reg 13#5 = addr a.current_time_ms := by rw [hs8_def, cpuPut_reg]; simp [hs7_s3, addr]
      have hkeep8 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs8_def]
        have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
          rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne13, cpuAdvance_reg]; exact hkeep7 r hr
      -- 0x52: auipc ra, hi2
      let inst52 : instruction := .Make_instruction_U (.UTYPE (hi2, .Regidx 1#5, .AUIPC))
      obtain ⟨m9, hm9, hb9, hag9⟩ := step_base_auipc m8 s8 hb8 ha8' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x52 (by omega) hWinMain hAlignMain (by decide)
        (fun _ => by rw [hpc8]; exact caller_span e.base hImg hWinMain.noWrap 0x52 4 (by omega))
        (fun _ => by rw [hpc8]; exact caller_span e.base hImg hWinMain.noWrap 0x52 2 (by omega))
        (fun _ => by rw [hpc8, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x54 2 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s8 (fun q hq => by rw [hmem8]; exact hinv0.1 q hq))
        hpc8 hi2 (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte])
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 inst52 := ⟨_, rfl⟩
      have hs9_def : s9 = cpuPut (cpuAdvance s8 4) 1#5 (s8.pc + (hi2 +++ 0#12).signExtend 64) := by
        rw [hs9]; rfl
      have ha9' : StateAgrees e.canRead m9 s9 := hs9_def ▸ hag9
      have hpc9 : s9.pc = e.base + BitVec.ofNat 64 0x56 := by
        rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hpc8, BitVec.add_assoc]; rfl
      have hmem9 : s9.mem = s0.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem, hmem8]
      have hsp9 : s9.reg 2#5 = sp1 := by rw [hs9_def, cpuPut_reg]; simp [hsp8]
      have hs9_a0 : s9.reg 10#5 = addr a.store := by rw [hs9_def, cpuPut_reg]; simp [hs8_a0]
      have hs9_a1 : s9.reg 11#5 = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by rw [hs9_def, cpuPut_reg]; simp [hs8_a1]
      have hs9_a2 : s9.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs9_def, cpuPut_reg]; simp [hs8_a2]
      have hs9_a3 : s9.reg 13#5 = addr a.current_time_ms := by rw [hs9_def, cpuPut_reg]; simp [hs8_a3]
      have hs9_ra : s9.reg 1#5 = e.base + 0x52#64 + (hi2.signExtend 64 <<< 12) := by
        rw [hs9_def, cpuPut_reg]; simp only [show ¬((1#5 : Reg) = 0) by decide, ↓reduceIte, hpc8, signExtend_auipc_shift]
      have hkeep9 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs9_def]
        have hne1 : BitVec.ofNat 5 r ≠ 1#5 := by
          rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne1, cpuAdvance_reg]; exact hkeep8 r hr
      -- 0x56: jalr ra, lo2(ra)
      have hTgt2 : s9.reg 1#5 + lo2.signExtend 64 = c1Base := by rw [hs9_ra]; exact hReach2
      have hTgt2_even : (s9.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by rw [hTgt2]; omega
      let inst56 : instruction := .Make_instruction_J (.JALR (lo2, .Regidx 1#5, .Regidx 1#5))
      obtain ⟨m10, hm10, hb10, hag10⟩ := step_base_jalr m9 s9 hb9 ha9' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x56 (by omega) hWinMain hAlignMain (by decide)
        (fun _ => by rw [hpc9]; exact caller_span e.base hImg hWinMain.noWrap 0x56 4 (by omega))
        (fun _ => by rw [hpc9]; exact caller_span e.base hImg hWinMain.noWrap 0x56 2 (by omega))
        (fun _ => by rw [hpc9, BitVec.add_assoc]; exact caller_span e.base hImg hWinMain.noWrap 0x58 2 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s9 (fun q hq => by rw [hmem9]; exact hinv0.1 q hq))
        hpc9 lo2 (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte]) hTgt2_even
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 inst56 := ⟨_, rfl⟩
      have hs10_def : s10 = { cpuPut s9 1#5 (cpuAdvance s9 4).pc with pc := s9.reg 1#5 + lo2.signExtend 64 } := by
        rw [hs10]
        change { cpuPut s9 1#5 (cpuAdvance s9 4).pc with pc := Sail.BitVec.update (s9.reg 1#5 + lo2.signExtend 64) 0 0#1 } = _
        rw [sail_update_even _ hTgt2_even]
      have ha10' : StateAgrees e.canRead m10 s10 := by
        rw [hs10_def]; exact hag10
      have hpc10 : s10.pc = c1Base := by rw [hs10_def, hTgt2]
      have hmem10 : s10.mem = s0.mem := by rw [hs10_def, cpu_with_pc_mem, cpuPut_mem, hmem9]
      have hsp10 : s10.reg 2#5 = sp1 := by rw [hs10_def, cpu_with_pc_reg, cpuPut_reg]; simp [hsp9]
      have hs10_ra : s10.reg 1#5 = e.base + BitVec.ofNat 64 0x5a := by
        rw [hs10_def, cpu_with_pc_reg, cpuPut_reg]
        simp only [show ¬((1#5 : Reg) = 0) by decide, ↓reduceIte, cpuAdvance_pc, hpc9, BitVec.add_assoc]; rfl
      have hs10_ra_even : (s10.reg 1#5).toNat % 2 = 0 := by
        rw [hs10_ra]; exact mod2_of_base_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide)
      have hs10_a0 : s10.reg 10#5 = addr a.store := by rw [hs10_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs9_a0]
      have hs10_a1 : s10.reg 11#5 = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by rw [hs10_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs9_a1]
      have hs10_a2 : s10.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs10_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs9_a2]
      have hs10_a3 : s10.reg 13#5 = addr a.current_time_ms := by rw [hs10_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs9_a3]
      have hs10_placed : C1Placed c1Base s10 := ⟨hWin1, hAlign1, fun i hi => by
        have hq := (hProps1 (c1Base + BitVec.ofNat 64 i) (by unfold Within; have := hWin1.noWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)).2.1
        rw [hmem10, hinv0.1 _ hq, ← hadm.memory _]; exact hCode1 i hi⟩
      have hImgRead1 : ∀ q, Within c1Base.toNat 114 q → e.canRead q 1 = true := fun q hq =>
        (hProps1 q (by unfold Within at hq ⊢; omega)).1
      have ha2_ent : Lantern.Reference.IsWithinSlotRange.spec.entry m (a2Args a) := by
        refine ⟨hent.1, hent.2.1, hm2_lt, by dsimp only [a2Args]; cases a.preset <;> decide, hcur_lt, hdur_pos, hclk_lt⟩
      have ha2_perm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m (a2Args a) p → e.canRead p 1 = true :=
        fun p hp => hadm.readPerm p hp
      have ha2_mem : ∀ p, Within (a2Args a).store 2224 p → s0.mem p = m p := fun p hp => by
        apply hinv0.1; intro hst; exact (hadm.stackApart p hst).2.1 hp
      -- Call 2: c1_exec
      obtain ⟨m11, s11, evsC2, hwalkC2, hb11, ha11', hpc11, hmem11, ha0C2, hsp11, hpres11, haccC2, hlenC2, hevC2⟩ :=
        c1_exec e.canRead c1Base (e.base + BitVec.ofNat 64 0x5a) sp1 s0.mem m (a2Args a) s10 m10
          ha2_ent ha2_perm ha2_mem hs10_placed hImgRead1 (hCR1 114 (by omega)) (hCR1 115 (by omega)) hRamWin
          hb10 ha10' hpc10 hmem10 hs10_a0 hs10_a1 hs10_a2 hs10_a3 hsp10 hs10_ra (hs10_ra ▸ hs10_ra_even)
          (fun r => s10.reg (BitVec.ofNat 5 r)) (fun _ _ => rfl)
      have hkeep11 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        have h4 : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27 := by simpa using hr
        have hlp : r ∈ lp64dPreservedRegs := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
        rw [hpres11 r hlp, hs10_def, cpu_with_pc_reg]
        have hne1 : BitVec.ofNat 5 r ≠ 1#5 := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne1]; exact hkeep9 r hr
      -- 0x5a: c.j +4 (0x5e)
      let inst5a : instruction := .Make_instruction_C (.C_J 2#11)
      obtain ⟨m12, hm12, hb12, hag12⟩ := step_rvc_j m11 s11 hb11 ha11' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x5a (by omega) hWinMain hAlignMain (by decide)
        (by rw [hpc11]; exact caller_span e.base hImg hWinMain.noWrap 0x5a 2 (by omega))
        (fun _ => by rw [hpc11]; exact caller_span e.base hImg hWinMain.noWrap 0x5a 4 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s11 (fun q hq => by rw [hmem11]; exact hinv0.1 q hq))
        hpc11 0xa011#16 (by simp [linkedByte]) (by decide) inst5a 4#21
        (dec_cj_4 m11 hb11) (by dsimp only [executeSupported, executeScalar, Option.getD, sign_extend, Sail.BitVec.signExtend, zreg, inst5a]; rfl) (by decide)
      obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 inst5a := ⟨_, rfl⟩
      have ha12' : StateAgrees e.canRead m12 s12 := by
        rw [hs12]; change StateAgrees e.canRead m12 { s11 with pc := s11.pc + 4#64 }
        simpa [show (4#21 : BitVec 21).signExtend 64 = 4#64 from by decide] using hag12
      have hs12_def : s12 = { s11 with pc := s11.pc + 4#64 } := by rw [hs12]; rfl
      have hpc12 : s12.pc = e.base + BitVec.ofNat 64 0x5e := by
        rw [hs12_def, hpc11, BitVec.add_assoc]; rfl
      have hmem12 : s12.mem = s0.mem := by rw [hs12_def, cpu_with_pc_mem, hmem11]
      have hsp12 : s12.reg 2#5 = sp1 := by rw [hs12_def, cpu_with_pc_reg, hsp11]
      have hkeep12 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs12_def, cpu_with_pc_reg]; exact hkeep11 r hr
      -- Epilogue
      obtain ⟨mf, sf, evsE, hwalkE, hbf, haf', hpcf, hmemf, ha0f, hpresf, hErd, hEwr, hEcal, hElen, hEsp⟩ :=
        caller_epilogue e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm (s11.reg 10#5) s12 m12 hb12 ha12'
          hpc12 hsp12 (by rw [hs12_def]; rfl) hkeep12 (hmem12 ▸ hinv0)
      let evsPre := [mkEvent s0 inst38, mkEvent s1 inst3c, mkEvent s2 inst40, mkEvent s3 inst44,
        mkEvent s4 inst48, mkEvent s5 inst4a, mkEvent s6 inst4e, mkEvent s7 inst50, mkEvent s8 inst52]
      let ev56 := mkEvent s9 inst56
      let ev5a := mkEvent s11 inst5a
      let evs := evsPre ++ [ev56] ++ evsC2 ++ [ev5a] ++ evsE
      have hret_eq : retNat = Lantern.Reference.IsWithinSlotRange.expectedFlag m (a2Args a) := by
        simp [retNat, hep1, hm2_lt]
      refine ⟨mf, sf, evs, ?_, hbf, haf', hpcf, by rw [hmemf, hmem12], by rw [ha0f, hret_eq, ha0C2], hpresf,
        by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show evs = evsPre ++ (ev56 :: (evsC2 ++ (ev5a :: evsE))) by simp [evs, List.append_assoc]]
        exact SailDWalk.step rfl rfl hm1 hs1 ha1' (SailDWalk.step rfl rfl hm2 hs2 ha2'
          (SailDWalk.step rfl rfl hm3 hs3 ha3' (SailDWalk.step rfl rfl hm4 hs4 ha4'
          (SailDWalk.step rfl rfl hm5 hs5 ha5' (SailDWalk.step rfl rfl hm6 hs6 ha6'
          (SailDWalk.step rfl rfl hm7 hs7 ha7' (SailDWalk.step rfl rfl hm8 hs8 ha8'
          (SailDWalk.step rfl rfl hm9 hs9 ha9'
          (SailDWalk.call rfl hm10 hs10 ha10' (hwalkC2 _ _ _
            (SailDWalk.step rfl rfl hm12 hs12 ha12' hwalkE)))))))))))
      · have hRdPre : dataBytes e false evsPre = [] := by
          simp [evsPre, dataBytes, mkEvent, dataAccessesAt, inst38, inst3c, inst40, inst44, inst48, inst4a, inst4e, inst50, inst52]
        have hRdC2 : dataBytes e false evsC2 = ((c1Accesses m (a2Args a)).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
          unfold dataBytes
          have hall : (evsC2.flatMap Event.accesses).filter (fun da => da.write == false) = c1Accesses m (a2Args a) := by
            rw [haccC2, List.filter_eq_self]
            intro da hda; simp [(c1Accesses_within_store m (a2Args a) hent.2.1 da hda).1]
          rw [hall]
        have hRdE' : dataBytes e false evsE = [] := hErd
        unfold dataBytes at hRdPre hRdC2 hRdE' ⊢
        simp only [evs, List.flatMap_append, List.filter_append]
        simp only [evsPre, ev56, ev5a, mkEvent, dataAccessesAt, inst38, inst3c, inst40, inst44, inst48, inst4a, inst4e, inst50, inst52, inst56, inst5a,
          List.flatMap_cons, List.flatMap_nil, List.filter_nil, List.append_nil, List.nil_append]
        rw [hRdC2, hRdE', List.append_nil]
        simp only [check2Reads, hep1, hm2_lt, and_self, ↓reduceIte]
      · have hWrC2 : dataBytes e true evsC2 = [] := by
          unfold dataBytes
          have hall : (evsC2.flatMap Event.accesses).filter (fun da => da.write == true) = [] := by
            rw [haccC2, List.filter_eq_nil_iff]
            intro da hda; simp [(c1Accesses_within_store m (a2Args a) hent.2.1 da hda).1]
          rw [hall]; rfl
        have hWrE' : dataBytes e true evsE = [] := hEwr
        unfold dataBytes at hWrC2 hWrE' ⊢
        simp only [evs, List.flatMap_append, List.filter_append]
        simp only [evsPre, ev56, ev5a, mkEvent, dataAccessesAt, inst38, inst3c, inst40, inst44, inst48, inst4a, inst4e, inst50, inst52, inst56, inst5a,
          List.flatMap_cons, List.flatMap_nil, List.filter_nil, List.append_nil, List.nil_append]
        rw [hWrC2, hWrE', List.append_nil]
      · have hCalC2 : calls e evsC2 = [] := by
          unfold calls; rw [List.filterMap_eq_nil_iff]
          intro ev hev; simp [(hevC2 ev hev).2]
        have hTgt56 : targetAt s9 inst56 = some c1Base := by
          change some (Sail.BitVec.update (s9.reg 1#5 + lo2.signExtend 64) 0 0#1) = some c1Base
          rw [sail_update_even _ hTgt2_even, hTgt2]
        have hCalPre : calls e evsPre = [] := by
          simp [calls, evsPre, mkEvent, targetAt, inst38, inst3c, inst40, inst44, inst48, inst4a, inst4e, inst50, inst52]
        have hCal56 : calls e [ev56] = ["lantern_is_within_slot_range"] := by
          simp [calls, ev56, mkEvent, hTgt56, hName1]
        have hCal5a : calls e [ev5a] = [] := by
          simp [calls, ev5a, mkEvent, targetAt, inst5a]
        simp only [evs, calls_append, hCalPre, hCal56, hCalC2, hCal5a, hEcal, check2Calls,
          hep1, hm2_lt, and_self, ↓reduceIte, List.nil_append, List.append_nil]
      · simp [evs, evsPre, hlenC2, hElen, check2Steps, hep1, hm2_lt]; omega
      · intro ev hev
        simp only [evs, evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl) | hev) | rfl) | hev)
        · exact Or.inr hsp0
        · exact Or.inr hsp1
        · exact Or.inr hsp2
        · exact Or.inr hsp3
        · exact Or.inr hsp4
        · exact Or.inr hsp5
        · exact Or.inr hsp6
        · exact Or.inr hsp7
        · exact Or.inr hsp8
        · exact Or.inr hsp9
        · exact Or.inr (hevC2 ev hev).1
        · exact Or.inr hsp11
        · exact hEsp ev hev
    · have hne0 : s3.reg 6#5 ≠ s3.reg 0#5 := fun heq => hm2_lt (hcmp4.mp heq)
      have hs4_eq : s4 = { s3 with pc := s3.pc + 24#64 } := by
        rw [hs4]; simp [cpuStep, inst44, hne0, show (24#13 : BitVec 13).signExtend 64 = 24#64 from by decide]
      have hpc4 : s4.pc = e.base + BitVec.ofNat 64 0x5c := by
        rw [hs4_eq, hpc3, BitVec.add_assoc]; rfl
      have hmem4 : s4.mem = s0.mem := by rw [hs4_eq, hmem3]
      have hsp4 : s4.reg 2#5 = sp1 := by rw [hs4_eq]; exact hsp3
      have hkeep4 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs4_eq]; exact hkeep3 r hr
      -- 0x5c: c.li a0, 0
      let inst5c : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_rvc_gpr m4 s4 hb4 ha4' e.base 120
        (linkedByte a.preset hi1 lo1 hi2 lo2) 0x5c (by omega) hWinMain hAlignMain (by decide)
        (by rw [hpc4]; exact caller_span e.base hImg hWinMain.noWrap 0x5c 2 (by omega))
        (fun _ => by rw [hpc4]; exact caller_span e.base hImg hWinMain.noWrap 0x5c 4 (by omega))
        (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s4 (fun q hq => by rw [hmem4]; exact hinv0.1 q hq))
        hpc4 0x4501#16
        (by change lHalf a.preset hi1 lo1 hi2 lo2 0x5c = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x5c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
        (by decide) inst5c (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
        10#5 0#64 (c1_dec_cli_10_0 m4 hb4)
        (by dsimp only [executeSupported, executeScalar, inst5c]; rfl)
        (by simpa [CPU.reg] using exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (ha4'.regs.next _) 0#12 0#5 10#5 .ADDI)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 inst5c := ⟨_, rfl⟩
      have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 10#5 0#64 := by rw [hs5]; rfl
      have ha5' : StateAgrees e.canRead m5 s5 := hs5_def ▸ hag5
      have hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x5e := by
        rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4, BitVec.add_assoc]; rfl
      have hmem5 : s5.mem = s0.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hmem4]
      have hsp5 : s5.reg 2#5 = sp1 := by rw [hs5_def, cpuPut_reg]; simp [hsp4]
      have hs5_a0 : s5.reg 10#5 = 0#64 := by rw [hs5_def, cpuPut_reg]; rfl
      have hkeep5 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs5_def]
        have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
          rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
        rw [cpuPut_reg_ne _ hne10, cpuAdvance_reg]; exact hkeep4 r hr
      obtain ⟨mf, sf, evsE, hwalkE, hbf, haf', hpcf, hmemf, ha0f, hpresf, hErd, hEwr, hEcal, hElen, hEsp⟩ :=
        caller_epilogue e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 0#64 s5 m5 hb5 ha5'
          hpc5 hsp5 hs5_a0 hkeep5 (hmem5 ▸ hinv0)
      let evs := [mkEvent s0 inst38, mkEvent s1 inst3c, mkEvent s2 inst40, mkEvent s3 inst44, mkEvent s4 inst5c] ++ evsE
      refine ⟨mf, sf, evs, ?_, hbf, haf', hpcf, by rw [hmemf, hmem5],
        by simp [retNat, hm2_lt, ha0f], hpresf, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · exact SailDWalk.step rfl rfl hm1 hs1 ha1' (SailDWalk.step rfl rfl hm2 hs2 ha2'
          (SailDWalk.step rfl rfl hm3 hs3 ha3' (SailDWalk.step rfl rfl hm4 hs4 ha4'
          (SailDWalk.step rfl rfl hm5 hs5 ha5' hwalkE))))
      · simpa [evs, dataBytes, mkEvent, dataAccessesAt, inst38, inst3c, inst40, inst44, inst5c, check2Reads, hm2_lt] using hErd
      · simpa [evs, dataBytes, mkEvent, dataAccessesAt, inst38, inst3c, inst40, inst44, inst5c] using hEwr
      · simpa [evs, calls, mkEvent, targetAt, inst38, inst3c, inst40, inst44, inst5c, check2Calls, hm2_lt] using hEcal
      · simp [evs, hElen, check2Steps, hep1, hm2_lt]
      · intro ev hev
        simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
        · exact Or.inr hsp0
        · exact Or.inr hsp1
        · exact Or.inr hsp2
        · exact Or.inr hsp3
        · exact Or.inr hsp4
        · exact hEsp ev hev
  · have heq0 : s1.reg 5#5 = s1.reg 0#5 := by
      have h264 : a.epoch + 1 = 2 ^ 64 := by omega
      rw [hs1_t0, show s1.reg 0#5 = 0#64 from rfl, h264]; decide
    have hs2_eq : s2 = { s1 with pc := s1.pc + 32#64 } := by
      rw [hs2]; simp [cpuStep, inst3c, heq0, show (32#13 : BitVec 13).signExtend 64 = 32#64 from by decide]
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 0x5c := by
      rw [hs2_eq, hpc1, BitVec.add_assoc]; rfl
    have hmem2 : s2.mem = s0.mem := by rw [hs2_eq, hmem1]
    have hsp2 : s2.reg 2#5 = sp1 := by rw [hs2_eq]; exact hsp1
    have hkeep2 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2_eq]; exact hkeep1 r hr
    let inst5c : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_rvc_gpr m2 s2 hb2 ha2' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x5c (by omega) hWinMain hAlignMain (by decide)
      (by rw [hpc2]; exact caller_span e.base hImg hWinMain.noWrap 0x5c 2 (by omega))
      (fun _ => by rw [hpc2]; exact caller_span e.base hImg hWinMain.noWrap 0x5c 4 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText hPlaced hadm s2 (fun q hq => by rw [hmem2]; exact hinv0.1 q hq))
      hpc2 0x4501#16
      (by change lHalf a.preset hi1 lo1 hi2 lo2 0x5c = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x5c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))]; cases a.preset <;> decide)
      (by decide) inst5c (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 (c1_dec_cli_10_0 m2 hb2)
      (by dsimp only [executeSupported, executeScalar, inst5c]; rfl)
      (by simpa [CPU.reg] using exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (ha2'.regs.next _) 0#12 0#5 10#5 .ADDI)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 inst5c := ⟨_, rfl⟩
    have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 10#5 0#64 := by rw [hs3]; rfl
    have ha3' : StateAgrees e.canRead m3 s3 := hs3_def ▸ hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 0x5e := by
      rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
    have hmem3 : s3.mem = s0.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hmem2]
    have hsp3 : s3.reg 2#5 = sp1 := by rw [hs3_def, cpuPut_reg]; simp [hsp2]
    have hs3_a0 : s3.reg 10#5 = 0#64 := by rw [hs3_def, cpuPut_reg]; rfl
    have hkeep3 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_def]
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne10, cpuAdvance_reg]; exact hkeep2 r hr
    obtain ⟨mf, sf, evsE, hwalkE, hbf, haf', hpcf, hmemf, ha0f, hpresf, hErd, hEwr, hEcal, hElen, hEsp⟩ :=
      caller_epilogue e m a hi1 hi2 lo1 lo2 hText hImg hPlaced hadm 0#64 s3 m3 hb3 ha3'
        hpc3 hsp3 hs3_a0 hkeep3 (hmem3 ▸ hinv0)
    let evs := [mkEvent s0 inst38, mkEvent s1 inst3c, mkEvent s2 inst5c] ++ evsE
    refine ⟨mf, sf, evs, ?_, hbf, haf', hpcf, by rw [hmemf, hmem3],
      by simp [retNat, hep1, ha0f], hpresf, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · exact SailDWalk.step rfl rfl hm1 hs1 ha1' (SailDWalk.step rfl rfl hm2 hs2 ha2'
        (SailDWalk.step rfl rfl hm3 hs3 ha3' hwalkE))
    · simpa [evs, dataBytes, mkEvent, dataAccessesAt, inst38, inst3c, inst5c, check2Reads, hep1] using hErd
    · simpa [evs, dataBytes, mkEvent, dataAccessesAt, inst38, inst3c, inst5c] using hEwr
    · simpa [evs, calls, mkEvent, targetAt, inst38, inst3c, inst5c, check2Calls, hep1] using hEcal
    · simp [evs, hElen, check2Steps, hep1]
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl) | hev
      · exact Or.inr hsp0
      · exact Or.inr hsp1
      · exact Or.inr hsp2
      · exact hEsp ev hev

/-! ## Top-Level `eval_fn`, `equal`, `publicTrace`, & `nonVacuity` -/

set_option maxHeartbeats 16000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpreset : HasCalleePreset e a.preset) :
    ∃ fSail fCpu evs, SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes e false evs = ((fnReads m a).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = [] ∧
      calls e evs = fnCalls m a ∧
      evs.length = fnSteps m a := by
  rcases hpreset with ⟨hText, hEo, hBoard, hView, hImgRead, hRamWin, _,
    c1Base, hi1, hi2, lo1, lo2, _, _, hName1, hReach1, hReach2, hPlaced,
    hWin1, hAlign1, hCR1, hProps1, hCode1⟩
  have hText120 : e.textBytes = 120 := by rw [hText, bytes0_size]
  rcases hPlaced ▸ hadm.placed with ⟨hWinMain, hAlignMain, _⟩
  have hImg120 : ∀ q, Within e.base.toNat 120 q → e.canRead q 1 = true := fun q hq =>
    (hImgRead ▸ hadm.imageRead) q (by unfold image; rw [hText120]; exact hq)
  obtain ⟨_, hfit, hep_lt, hcur_lt, hdur_pos, hclk_lt⟩ := id hent
  have hclk_strict : a.current_time_ms + disparity m a.store < 2 ^ 64 := by omega
  have hsc := expectedFlag_eq_shortCircuit hep_lt hcur_lt hdur_pos hclk_strict
  let sp1 := e.cpu.reg 2#5 - 96#64
  have hSb : e.bound = 96 := hadm.stackBound
  have hSpUse : ∀ (evs : List Event),
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = sp1) →
      stackUse e evs ≤ 96 := by
    intro evs hevs
    apply stackUse_le_of_all
    intro ev hev
    rcases hevs ev hev with hsp | hsp
    · rw [hsp, show (2 : Reg) = 2#5 from rfl, BitVec.sub_self]; simp
    · rw [hsp]
      change (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 96#64)).toNat ≤ 96
      have h1 : e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 96#64) = 96#64 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := (e.cpu.reg 2#5).isLt
        have hram := hadm.stackRAM
        change 0x80000000 + spec.stackBound .riscv64 m a ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 at hram
        have hsb_nat : spec.stackBound .riscv64 m a = 96 := rfl
        rw [hsb_nat] at hram
        have h96_le : (96#64 : BitVec 64) ≤ e.cpu.reg 2#5 := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hsub1 : (e.cpu.reg 2#5 - 96#64).toNat = (e.cpu.reg 2#5).toNat - 96 := by
          rw [BitVec.toNat_sub_of_le h96_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hle2 : e.cpu.reg 2#5 - 96#64 ≤ e.cpu.reg 2#5 := by
          rw [BitVec.le_def, hsub1]; omega
        rw [BitVec.toNat_sub_of_le hle2, hsub1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [h1]; decide
  -- Prologue 0x00..0x1e
  obtain ⟨mP, sP, evsP, hwalkP, hbP, haP', hpcP, hspP, hs1P, hs2P, hs3P, ha0P, hkeepP, hinvP,
    hPrd, hPwr, hPcal, hPlen, hPsp⟩ :=
    caller_prologue e m a hi1 hi2 lo1 lo2 hText120 hEo hBoard hView hImg120 hPlaced hadm
  -- Step 0x1e: srli t0, s2, sh
  let sh := if a.preset = .mainnet then 59#6 else 61#6
  let w1e := if a.preset = .mainnet then 0x03b95293#32 else 0x03d95293#32
  let inst1e : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx 18#5, .Regidx 5#5, .SRLI))
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_base_gpr mP sP hbP haP' e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x1e (by omega) hWinMain hAlignMain (by decide)
    (fun _ => by rw [hpcP]; exact caller_span e.base hImg120 hWinMain.noWrap 0x1e 4 (by omega))
    (fun _ => by rw [hpcP]; exact caller_span e.base hImg120 hWinMain.noWrap 0x1e 2 (by omega))
    (fun _ => by rw [hpcP, BitVec.add_assoc]; exact caller_span e.base hImg120 hWinMain.noWrap 0x20 2 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm sP hinvP.1) hpcP w1e
    (by dsimp only [w1e]; change lWord a.preset hi1 lo1 hi2 lo2 0x1e = _; rw [lWord_nonreloc a.preset hi1 lo1 hi2 lo2 0x1e (Or.inl (by decide)) (Or.inl (by decide))
          (Or.inl (by decide)) (Or.inl (by decide))]; cases a.preset <;> decide)
    (by rw [linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x1f (Or.inl (by decide)),
          linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x1e (Or.inl (by decide))]; cases a.preset <;> decide)
    inst1e 5#5 (sP.reg 18#5 >>> sh.toNat) (preset_srli_decode a.preset mP hbP w1e rfl)
    (exec_SHIFTIOP (setNextPC mP (cpuAdvance sP 4).pc) sP (haP'.regs.next _) sh 18#5 5#5 .SRLI)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sP inst1e := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance sP 4) 5#5 (sP.reg 18#5 >>> sh.toNat) := by rw [hs1]; rfl
  have ha1' : StateAgrees e.canRead m1 s1 := hs1_def ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 0x22 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpcP, BitVec.add_assoc]; rfl
  have hmem1 : s1.mem = sP.mem := by rw [hs1_def]; rfl
  have hsp1 : s1.reg 2#5 = sp1 := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hspP]
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, ha0P]
  have hs1_s1 : s1.reg 9#5 = addr a.store := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hs1P]
  have hs1_s2 : s1.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hs2P]
  have hs1_s3 : s1.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs1_def, cpuPut_reg_ne _ (by decide), cpuAdvance_reg, hs3P]
  have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (a.epoch >>> (64 - log2SlotsPerEpoch a.preset)) := by
    rw [hs1_def, cpuPut_reg_self _ (by decide), hs2P]
    exact shiftRight_ofNat_eq hep_lt
  have hkeep1 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_def]
    have hne5 : BitVec.ofNat 5 r ≠ 5#5 := by
      rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
    rw [cpuPut_reg_ne _ hne5, cpuAdvance_reg]; exact hkeepP r hr
  -- Step 0x22: bne t0, zero, +22 (0x38)
  let inst22 : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 0#5, .Regidx 5#5, .BNE))
  let target22 := s1.pc + (22#13 : BitVec 13).signExtend 64
  have hbne_exec := run_BTYPE_BNE (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _)
    (hb1.of_system (SystemRegistersAgree.setNextPC m1 _)) 5#5 0#5 22#13 (by decide)
    (by rw [hpc1]; exact mod2_of_base_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_base_branch m1 s1 hb1 ha1' e.base 120
    (linkedByte a.preset hi1 lo1 hi2 lo2) 0x22 (by omega) hWinMain hAlignMain (by decide)
    (fun _ => by rw [hpc1]; exact caller_span e.base hImg120 hWinMain.noWrap 0x22 4 (by omega))
    (fun _ => by rw [hpc1]; exact caller_span e.base hImg120 hWinMain.noWrap 0x22 2 (by omega))
    (fun _ => by rw [hpc1, BitVec.add_assoc]; exact caller_span e.base hImg120 hWinMain.noWrap 0x24 2 (by omega))
    (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s1 (fun q hq => by rw [hmem1]; exact hinvP.1 q hq))
    hpc1 0x00029b63#32 (by simp [linkedByte]) (by simp [linkedByte]; decide)
    inst22 (decide (s1.reg 5#5 ≠ s1.reg 0#5)) target22 (dec_bne_5_22 m1 hb1)
    (by simpa only [decide_eq_true_eq] using hbne_exec)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 inst22 := ⟨_, rfl⟩
  have ha2' : StateAgrees e.canRead m2 s2 := by
    rw [hs2]; change StateAgrees e.canRead m2 (if s1.reg 5#5 ≠ s1.reg 0#5 then { s1 with pc := s1.pc + 22#64 } else cpuAdvance s1 4)
    by_cases hc : s1.reg 5#5 ≠ s1.reg 0#5
    · simpa [hc, target22, show (22#13 : BitVec 13).signExtend 64 = 22#64 from by decide] using hag2
    · simpa [hc, cpuAdvance] using hag2
  have hcmp1 : (s1.reg 5#5 = s1.reg 0#5) ↔ a.epoch * slotsPerEpoch a.preset < 2 ^ 64 := by
    rw [hs1_t0, show s1.reg 0#5 = 0#64 from rfl, ← shiftRight_ofNat_eq hep_lt]
    exact shift_zero_iff_bv hep_lt
  have hreads_ok (evs : List Event) (hRd : dataBytes e false evs = ((fnReads m a).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p))) :
      ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
    intro p hp; rw [hRd, List.mem_filter] at hp
    obtain ⟨da, hda, hq⟩ := List.mem_flatMap.mp hp.1
    exact (fnReads_within_store m a hfit da hda).2 p hq
  by_cases hm1_lt : a.epoch * slotsPerEpoch a.preset < 2 ^ 64
  · have heq0 : s1.reg 5#5 = s1.reg 0#5 := hcmp1.mpr hm1_lt
    have hs2_eq : s2 = cpuAdvance s1 4 := by rw [hs2]; simp [cpuStep, inst22, heq0]
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 0x26 := by
      rw [hs2_eq, cpuAdvance_pc, hpc1, BitVec.add_assoc]; rfl
    have hmem2 : s2.mem = sP.mem := by rw [hs2_eq, cpuAdvance_mem, hmem1]
    have hsp2 : s2.reg 2#5 = sp1 := by rw [hs2_eq, cpuAdvance_reg, hsp1]
    have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_eq, cpuAdvance_reg, hs1_a0]
    have hs2_s1 : s2.reg 9#5 = addr a.store := by rw [hs2_eq, cpuAdvance_reg, hs1_s1]
    have hs2_s2 : s2.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs2_eq, cpuAdvance_reg, hs1_s2]
    have hs2_s3 : s2.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs2_eq, cpuAdvance_reg, hs1_s3]
    have hkeep2 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2_eq, cpuAdvance_reg]; exact hkeep1 r hr
    -- 0x26: slli a1, s2, sll
    let sll := if a.preset = .mainnet then 5#6 else 3#6
    let w26 := if a.preset = .mainnet then 0x00591593#32 else 0x00391593#32
    let inst26 : instruction := .Make_instruction_S (.SHIFTIOP (sll, .Regidx 18#5, .Regidx 11#5, .SLLI))
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_base_gpr m2 s2 hb2 ha2' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x26 (by omega) hWinMain hAlignMain (by decide)
      (fun _ => by rw [hpc2]; exact caller_span e.base hImg120 hWinMain.noWrap 0x26 4 (by omega))
      (fun _ => by rw [hpc2]; exact caller_span e.base hImg120 hWinMain.noWrap 0x26 2 (by omega))
      (fun _ => by rw [hpc2, BitVec.add_assoc]; exact caller_span e.base hImg120 hWinMain.noWrap 0x28 2 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s2 (fun q hq => by rw [hmem2]; exact hinvP.1 q hq))
      hpc2 w26
      (by dsimp only [w26]; change lWord a.preset hi1 lo1 hi2 lo2 0x26 = _; rw [lWord_nonreloc a.preset hi1 lo1 hi2 lo2 0x26 (Or.inr (Or.inl (by decide)))
            (Or.inr (Or.inl (by decide))) (Or.inr (Or.inl (by decide))) (Or.inr (Or.inl (by decide)))]
          cases a.preset <;> decide)
      (by rw [linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x27 (Or.inr (Or.inl (by decide))),
            linkedByte_nonreloc a.preset hi1 lo1 hi2 lo2 0x26 (Or.inr (Or.inl (by decide)))]
          cases a.preset <;> decide)
      inst26 11#5 (s2.reg 18#5 <<< sll.toNat) (preset_slli1_decode a.preset m2 hb2 w26 rfl)
      (exec_SHIFTIOP (setNextPC m2 (cpuAdvance s2 4).pc) s2 (ha2'.regs.next _) sll 18#5 11#5 .SLLI)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 inst26 := ⟨_, rfl⟩
    have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 11#5 (s2.reg 18#5 <<< sll.toNat) := by rw [hs3]; rfl
    have ha3' : StateAgrees e.canRead m3 s3 := hs3_def ▸ hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 0x2a := by
      rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
    have hmem3 : s3.mem = sP.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hmem2]
    have hsp3 : s3.reg 2#5 = sp1 := by rw [hs3_def, cpuPut_reg]; simp [hsp2]
    have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_def, cpuPut_reg]; simp [hs2_a0]
    have hs3_a1 : s3.reg 11#5 = addr (a.epoch * slotsPerEpoch a.preset) := by
      rw [hs3_def, cpuPut_reg]; simp only [show ¬((11#5 : Reg) = 0) by decide, ↓reduceIte, hs2_s2]
      exact shiftLeft_ofNat_eq hm1_lt
    have hs3_s1 : s3.reg 9#5 = addr a.store := by rw [hs3_def, cpuPut_reg]; simp [hs2_s1]
    have hs3_s2 : s3.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs3_def, cpuPut_reg]; simp [hs2_s2]
    have hs3_s3 : s3.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs3_def, cpuPut_reg]; simp [hs2_s3]
    have hkeep3 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_def]
      have hne11 : BitVec.ofNat 5 r ≠ 11#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne11, cpuAdvance_reg]; exact hkeep2 r hr
    -- 0x2a: c.li a2, rng
    let imm2a := if a.preset = .mainnet then 31#6 else 7#6
    let hw2a := if a.preset = .mainnet then 0x467d#16 else 0x461d#16
    let inst2a : instruction := .Make_instruction_C (.C_LI (imm2a, .Regidx 12#5))
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_rvc_gpr m3 s3 hb3 ha3' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x2a (by omega) hWinMain hAlignMain (by decide)
      (by rw [hpc3]; exact caller_span e.base hImg120 hWinMain.noWrap 0x2a 2 (by omega))
      (fun _ => by rw [hpc3]; exact caller_span e.base hImg120 hWinMain.noWrap 0x2a 4 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s3 (fun q hq => by rw [hmem3]; exact hinvP.1 q hq))
      hpc3 hw2a
      (by dsimp only [hw2a]; change lHalf a.preset hi1 lo1 hi2 lo2 0x2a = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x2a (Or.inr (Or.inl (by decide))) (Or.inr (Or.inl (by decide)))]; cases a.preset <;> decide)
      (by dsimp only [hw2a]; cases a.preset <;> decide) inst2a (.Make_instruction_I (.ITYPE (imm2a.signExtend 12, .Regidx 0#5, .Regidx 12#5, .ADDI)))
      12#5 (s3.reg 0#5 + (imm2a.signExtend 12).signExtend 64) (preset_cli_decode a.preset m3 hb3 hw2a rfl)
      (by dsimp only [executeSupported, executeScalar, inst2a]; rfl)
      (exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (ha3'.regs.next _) (imm2a.signExtend 12) 0#5 12#5 .ADDI)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 inst2a := ⟨_, rfl⟩
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 12#5 (BitVec.ofNat 64 (slotsPerEpoch a.preset - 1)) := by
      rw [hs4]; dsimp only [inst2a, imm2a, cpuStep]; cases a.preset <;> rfl
    have ha4' : StateAgrees e.canRead m4 s4 := by
      rw [hs4_def]; dsimp only [imm2a] at hag4; simpa [CPU.reg, cli_slots_val a.preset] using hag4
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 0x2c := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hpc3, BitVec.add_assoc]; rfl
    have hmem4 : s4.mem = sP.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hmem3]
    have hsp4 : s4.reg 2#5 = sp1 := by rw [hs4_def, cpuPut_reg]; simp [hsp3]
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr (a.epoch * slotsPerEpoch a.preset) := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
    have hs4_a2 : s4.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs4_def, cpuPut_reg]; simp
    have hs4_s1 : s4.reg 9#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_s1]
    have hs4_s2 : s4.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs4_def, cpuPut_reg]; simp [hs3_s2]
    have hs4_s3 : s4.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs4_def, cpuPut_reg]; simp [hs3_s3]
    have hkeep4 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_def]
      have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne12, cpuAdvance_reg]; exact hkeep3 r hr
    -- 0x2c: c.mv a3, s3
    let inst2c : instruction := .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 19#5))
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_rvc_gpr m4 s4 hb4 ha4' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x2c (by omega) hWinMain hAlignMain (by decide)
      (by rw [hpc4]; exact caller_span e.base hImg120 hWinMain.noWrap 0x2c 2 (by omega))
      (fun _ => by rw [hpc4]; exact caller_span e.base hImg120 hWinMain.noWrap 0x2c 4 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s4 (fun q hq => by rw [hmem4]; exact hinvP.1 q hq))
      hpc4 0x86ce#16
      (by change lHalf a.preset hi1 lo1 hi2 lo2 0x2c = _; rw [lHalf_nonreloc a.preset hi1 lo1 hi2 lo2 0x2c (Or.inr (Or.inl (by decide))) (Or.inr (Or.inl (by decide)))]; cases a.preset <;> decide)
      (by decide) inst2c (.Make_instruction_R (.RTYPE (.Regidx 19#5, .Regidx 0#5, .Regidx 13#5, .ADD)))
      13#5 (s4.reg 0#5 + s4.reg 19#5) (dec_mv_13_19 m4 hb4)
      (by dsimp only [executeSupported, executeScalar, inst2c]; rfl)
      (exec_RTYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (ha4'.regs.next _) 19#5 0#5 13#5 .ADD)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 inst2c := ⟨_, rfl⟩
    have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 13#5 (s4.reg 19#5) := by rw [hs5]; rfl
    have ha5' : StateAgrees e.canRead m5 s5 := by rw [hs5_def]; simpa [CPU.reg] using hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x2e := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hpc4, BitVec.add_assoc]; rfl
    have hmem5 : s5.mem = sP.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hmem4]
    have hsp5 : s5.reg 2#5 = sp1 := by rw [hs5_def, cpuPut_reg]; simp [hsp4]
    have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_a0]
    have hs5_a1 : s5.reg 11#5 = addr (a.epoch * slotsPerEpoch a.preset) := by rw [hs5_def, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs5_def, cpuPut_reg]; simp [hs4_a2]
    have hs5_a3 : s5.reg 13#5 = addr a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_s3, addr]
    have hs5_s1 : s5.reg 9#5 = addr a.store := by rw [hs5_def, cpuPut_reg]; simp [hs4_s1]
    have hs5_s2 : s5.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs5_def, cpuPut_reg]; simp [hs4_s2]
    have hs5_s3 : s5.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs5_def, cpuPut_reg]; simp [hs4_s3]
    have hkeep5 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_def]
      have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne13, cpuAdvance_reg]; exact hkeep4 r hr
    -- 0x2e: auipc ra, hi1
    let inst2e : instruction := .Make_instruction_U (.UTYPE (hi1, .Regidx 1#5, .AUIPC))
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_base_auipc m5 s5 hb5 ha5' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x2e (by omega) hWinMain hAlignMain (by decide)
      (fun _ => by rw [hpc5]; exact caller_span e.base hImg120 hWinMain.noWrap 0x2e 4 (by omega))
      (fun _ => by rw [hpc5]; exact caller_span e.base hImg120 hWinMain.noWrap 0x2e 2 (by omega))
      (fun _ => by rw [hpc5, BitVec.add_assoc]; exact caller_span e.base hImg120 hWinMain.noWrap 0x30 2 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s5 (fun q hq => by rw [hmem5]; exact hinvP.1 q hq))
      hpc5 hi1 (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte])
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 inst2e := ⟨_, rfl⟩
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 1#5 (s5.pc + (hi1 +++ 0#12).signExtend 64) := by rw [hs6]; rfl
    have ha6' : StateAgrees e.canRead m6 s6 := hs6_def ▸ hag6
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 0x32 := by
      rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hpc5, BitVec.add_assoc]; rfl
    have hmem6 : s6.mem = sP.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hmem5]
    have hsp6 : s6.reg 2#5 = sp1 := by rw [hs6_def, cpuPut_reg]; simp [hsp5]
    have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
    have hs6_a1 : s6.reg 11#5 = addr (a.epoch * slotsPerEpoch a.preset) := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
    have hs6_a2 : s6.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs6_def, cpuPut_reg]; simp [hs5_a2]
    have hs6_a3 : s6.reg 13#5 = addr a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_a3]
    have hs6_s1 : s6.reg 9#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_s1]
    have hs6_s2 : s6.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs6_def, cpuPut_reg]; simp [hs5_s2]
    have hs6_s3 : s6.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs6_def, cpuPut_reg]; simp [hs5_s3]
    have hs6_ra : s6.reg 1#5 = e.base + 0x2e#64 + (hi1.signExtend 64 <<< 12) := by
      rw [hs6_def, cpuPut_reg]; simp only [show ¬((1#5 : Reg) = 0) by decide, ↓reduceIte, hpc5, signExtend_auipc_shift]
    have hkeep6 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_def]
      have hne1 : BitVec.ofNat 5 r ≠ 1#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne1, cpuAdvance_reg]; exact hkeep5 r hr
    -- 0x32: jalr ra, lo1(ra)
    have hTgt1 : s6.reg 1#5 + lo1.signExtend 64 = c1Base := by rw [hs6_ra]; exact hReach1
    have hTgt1_even : (s6.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [hTgt1]; omega
    let inst32 : instruction := .Make_instruction_J (.JALR (lo1, .Regidx 1#5, .Regidx 1#5))
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_base_jalr m6 s6 hb6 ha6' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x32 (by omega) hWinMain hAlignMain (by decide)
      (fun _ => by rw [hpc6]; exact caller_span e.base hImg120 hWinMain.noWrap 0x32 4 (by omega))
      (fun _ => by rw [hpc6]; exact caller_span e.base hImg120 hWinMain.noWrap 0x32 2 (by omega))
      (fun _ => by rw [hpc6, BitVec.add_assoc]; exact caller_span e.base hImg120 hWinMain.noWrap 0x34 2 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s6 (fun q hq => by rw [hmem6]; exact hinvP.1 q hq))
      hpc6 lo1 (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte]) (by simp [linkedByte]) hTgt1_even
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 inst32 := ⟨_, rfl⟩
    have hs7_def : s7 = { cpuPut s6 1#5 (cpuAdvance s6 4).pc with pc := s6.reg 1#5 + lo1.signExtend 64 } := by
      rw [hs7]
      change { cpuPut s6 1#5 (cpuAdvance s6 4).pc with pc := Sail.BitVec.update (s6.reg 1#5 + lo1.signExtend 64) 0 0#1 } = _
      rw [sail_update_even _ hTgt1_even]
    have ha7' : StateAgrees e.canRead m7 s7 := hs7_def ▸ hag7
    have hpc7 : s7.pc = c1Base := by rw [hs7_def, hTgt1]
    have hmem7 : s7.mem = sP.mem := by rw [hs7_def, cpu_with_pc_mem, cpuPut_mem, hmem6]
    have hsp7 : s7.reg 2#5 = sp1 := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp [hsp6]
    have hs7_ra : s7.reg 1#5 = e.base + BitVec.ofNat 64 0x36 := by
      rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]
      simp only [show ¬((1#5 : Reg) = 0) by decide, ↓reduceIte, cpuAdvance_pc, hpc6, BitVec.add_assoc]; rfl
    have hs7_ra_even : (s7.reg 1#5).toNat % 2 = 0 := by
      rw [hs7_ra]; exact mod2_of_base_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide)
    have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs6_a0]
    have hs7_a1 : s7.reg 11#5 = addr (a.epoch * slotsPerEpoch a.preset) := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs6_a1]
    have hs7_a2 : s7.reg 12#5 = addr (slotsPerEpoch a.preset - 1) := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs6_a2]
    have hs7_a3 : s7.reg 13#5 = addr a.current_time_ms := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp [hs6_a3]
    have hs7_placed : C1Placed c1Base s7 := ⟨hWin1, hAlign1, fun i hi => by
      have hq := (hProps1 (c1Base + BitVec.ofNat 64 i) (by unfold Within; have := hWin1.noWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)).2.1
      rw [hmem7, hinvP.1 _ hq, ← hadm.memory _]; exact hCode1 i hi⟩
    have hImgRead1 : ∀ q, Within c1Base.toNat 114 q → e.canRead q 1 = true := fun q hq =>
      (hProps1 q (by unfold Within at hq ⊢; omega)).1
    have ha1_ent : Lantern.Reference.IsWithinSlotRange.spec.entry m (a1Args a) := by
      refine ⟨hent.1, hent.2.1, hm1_lt, by dsimp only [a1Args]; cases a.preset <;> decide, hcur_lt, hdur_pos, hclk_lt⟩
    have ha1_perm : ∀ p, Lantern.Reference.IsWithinSlotRange.spec.readable m (a1Args a) p → e.canRead p 1 = true :=
      fun p hp => hadm.readPerm p hp
    have ha1_mem : ∀ p, Within (a1Args a).store 2224 p → sP.mem p = m p := fun p hp => by
      apply hinvP.1; intro hst; exact (hadm.stackApart p hst).2.1 hp
    -- Call 1: c1_exec
    obtain ⟨m8, s8, evsC1, hwalkC1, hb8, ha8', hpc8, hmem8, ha0C1, hsp8, hpres8, haccC1, hlenC1, hevC1⟩ :=
      c1_exec e.canRead c1Base (e.base + BitVec.ofNat 64 0x36) sp1 sP.mem m (a1Args a) s7 m7
        ha1_ent ha1_perm ha1_mem hs7_placed hImgRead1 (hCR1 114 (by omega)) (hCR1 115 (by omega)) hRamWin
        hb7 ha7' hpc7 hmem7 hs7_a0 hs7_a1 hs7_a2 hs7_a3 hsp7 hs7_ra (hs7_ra ▸ hs7_ra_even)
        (fun r => s7.reg (BitVec.ofNat 5 r)) (fun _ _ => rfl)
    have hs8_s1 : s8.reg 9#5 = addr a.store := by
      rw [hpres8 9 (by decide), hs7_def, cpu_with_pc_reg, cpuPut_reg]
      simp [hs6_s1]
    have hs8_s2 : s8.reg 18#5 = BitVec.ofNat 64 a.epoch := by
      rw [hpres8 18 (by decide), hs7_def, cpu_with_pc_reg, cpuPut_reg]
      simp [hs6_s2]
    have hs8_s3 : s8.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by
      rw [hpres8 19 (by decide), hs7_def, cpu_with_pc_reg, cpuPut_reg]
      simp [hs6_s3]
    have hkeep8 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have h4 : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27 := by simpa using hr
      have hlp : r ∈ lp64dPreservedRegs := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
      rw [hpres8 r hlp, hs7_def, cpu_with_pc_reg]
      have hne1 : BitVec.ofNat 5 r ≠ 1#5 := by rcases h4 with rfl | rfl | rfl | rfl <;> decide
      rw [cpuPut_reg_ne _ hne1]; exact hkeep6 r hr
    -- 0x36: c.bnez a0, +40 (0x5e)
    let inst36 : instruction := .Make_instruction_C (.C_BNEZ (20#8, .Cregidx 2#3))
    let target36 := s8.pc + (40#13 : BitVec 13).signExtend 64
    have hbnez_exec := run_BTYPE_BNE (setNextPC m8 (cpuAdvance s8 2).pc) s8 (ha8'.regs.next _)
      (hb8.of_system (SystemRegistersAgree.setNextPC m8 _)) 10#5 0#5 40#13 (by decide)
      (by rw [hpc8]; exact mod2_of_base_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
    obtain ⟨m9, hm9, hb9, hag9⟩ := step_rvc_branch m8 s8 hb8 ha8' e.base 120
      (linkedByte a.preset hi1 lo1 hi2 lo2) 0x36 (by omega) hWinMain hAlignMain (by decide)
      (by rw [hpc8]; exact caller_span e.base hImg120 hWinMain.noWrap 0x36 2 (by omega))
      (fun _ => by rw [hpc8]; exact caller_span e.base hImg120 hWinMain.noWrap 0x36 4 (by omega))
      (caller_placed_code e m a hi1 hi2 lo1 lo2 hText120 hPlaced hadm s8 (fun q hq => by rw [hmem8]; exact hinvP.1 q hq))
      hpc8 0xe505#16 (by simp [linkedByte]) (by decide) inst36
      (.Make_instruction_B (.BTYPE (40#13, .Regidx 0#5, .Regidx 10#5, .BNE)))
      (decide (s8.reg 10#5 ≠ s8.reg 0#5)) target36 (dec_bnez_a0 m8 hb8)
      (by dsimp only [executeSupported, executeScalar, Option.getD, inst36]; rfl)
      (by simpa only [decide_eq_true_eq] using hbnez_exec)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 inst36 := ⟨_, rfl⟩
    have ha9' : StateAgrees e.canRead m9 s9 := by
      rw [hs9]; change StateAgrees e.canRead m9 (if s8.reg 10#5 ≠ 0#64 then { s8 with pc := s8.pc + 40#64 } else cpuAdvance s8 2)
      by_cases hc : s8.reg 10#5 ≠ s8.reg 0#5
      · have hc' : s8.reg 10#5 ≠ 0#64 := hc
        simpa [hc, hc', target36, show (40#13 : BitVec 13).signExtend 64 = 40#64 from by decide] using hag9
      · have hc' : ¬(s8.reg 10#5 ≠ 0#64) := hc
        simpa [hc, hc', cpuAdvance] using hag9
    have hf1_eq : (s8.reg 10#5).toNat = Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a) := ha0C1
    have hcmp_f1 : (s8.reg 10#5 ≠ s8.reg 0#5) ↔ Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a) ≠ 0 := by
      rw [show s8.reg 0#5 = 0#64 from rfl, ← hf1_eq]
      constructor
      · intro h hz; apply h; apply BitVec.eq_of_toNat_eq; simpa using hz
      · intro h heq; apply h; rw [heq]; rfl
    have hTgt32 : targetAt s6 inst32 = some c1Base := by
      change some (Sail.BitVec.update (s6.reg 1#5 + lo1.signExtend 64) 0 0#1) = some c1Base
      rw [sail_update_even _ hTgt1_even, hTgt1]
    have hCalC1 : calls e evsC1 = [] := by
      unfold calls; rw [List.filterMap_eq_nil_iff]
      intro ev hev; simp [(hevC1 ev hev).2]
    have hRdC1 : dataBytes e false evsC1 = ((c1Accesses m (a1Args a)).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
      unfold dataBytes
      have hall : (evsC1.flatMap Event.accesses).filter (fun da => da.write == false) = c1Accesses m (a1Args a) := by
        rw [haccC1, List.filter_eq_self]
        intro da hda; simp [(c1Accesses_within_store m (a1Args a) hfit da hda).1]
      rw [hall]
    have hWrC1 : dataBytes e true evsC1 = [] := by
      unfold dataBytes
      have hall : (evsC1.flatMap Event.accesses).filter (fun da => da.write == true) = [] := by
        rw [haccC1, List.filter_eq_nil_iff]
        intro da hda; simp [(c1Accesses_within_store m (a1Args a) hfit da hda).1]
      rw [hall]; rfl
    let evsMid1 := [mkEvent sP inst1e, mkEvent s1 inst22, mkEvent s2 inst26, mkEvent s3 inst2a, mkEvent s4 inst2c, mkEvent s5 inst2e]
    let ev32 := mkEvent s6 inst32
    let ev36 := mkEvent s8 inst36
    by_cases hf1 : Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a) ≠ 0
    · have hne0 : s8.reg 10#5 ≠ s8.reg 0#5 := hcmp_f1.mpr hf1
      have hs9_eq : s9 = { s8 with pc := s8.pc + 40#64 } := by
        rw [hs9]; simp [cpuStep, inst36, show s8.reg 10#5 ≠ 0#64 from hne0]
      have hpc9 : s9.pc = e.base + BitVec.ofNat 64 0x5e := by
        rw [hs9_eq, hpc8, BitVec.add_assoc]; rfl
      have hmem9 : s9.mem = sP.mem := by rw [hs9_eq, cpu_with_pc_mem, hmem8]
      have hsp9 : s9.reg 2#5 = sp1 := by rw [hs9_eq, cpu_with_pc_reg, hsp8]
      have hkeep9 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs9_eq, cpu_with_pc_reg]; exact hkeep8 r hr
      obtain ⟨mf, sf, evsE, hwalkE, hbf, haf', hpcf, hmemf, ha0f, hpresf, hErd, hEwr, hEcal, hElen, hEsp⟩ :=
        caller_epilogue e m a hi1 hi2 lo1 lo2 hText120 hImg120 hPlaced hadm (s8.reg 10#5) s9 m9 hb9 ha9'
          hpc9 hsp9 (by rw [hs9_eq]; rfl) hkeep9 (hmem9 ▸ hinvP)
      let evs := evsP ++ evsMid1 ++ [ev32] ++ evsC1 ++ [ev36] ++ evsE
      have hwAll : SailDWalk e.canRead 0 e.sail e.cpu mf sf evs := by
        rw [show evs = evsP ++ (evsMid1 ++ (ev32 :: (evsC1 ++ (ev36 :: evsE)))) by simp [evs, List.append_assoc]]
        exact hwalkP _ _ _ (SailDWalk.step rfl rfl hm1 hs1 ha1' (SailDWalk.step rfl rfl hm2 hs2 ha2'
          (SailDWalk.step rfl rfl hm3 hs3 ha3' (SailDWalk.step rfl rfl hm4 hs4 ha4'
          (SailDWalk.step rfl rfl hm5 hs5 ha5' (SailDWalk.step rfl rfl hm6 hs6 ha6'
          (SailDWalk.call rfl hm7 hs7 ha7' (hwalkC1 _ _ _ (SailDWalk.step rfl rfl hm9 hs9 ha9' hwalkE)))))))))
      have hRdMid1 : dataBytes e false evsMid1 = [] := by
        simp [evsMid1, dataBytes, mkEvent, dataAccessesAt, inst1e, inst22, inst26, inst2a, inst2c, inst2e]
      have hRd32 : dataBytes e false [ev32] = [] := by simp [ev32, dataBytes, mkEvent, dataAccessesAt, inst32]
      have hRd36 : dataBytes e false [ev36] = [] := by simp [ev36, dataBytes, mkEvent, dataAccessesAt, inst36]
      have hWrMid1 : dataBytes e true evsMid1 = [] := by
        simp [evsMid1, dataBytes, mkEvent, dataAccessesAt, inst1e, inst22, inst26, inst2a, inst2c, inst2e]
      have hWr32 : dataBytes e true [ev32] = [] := by simp [ev32, dataBytes, mkEvent, dataAccessesAt, inst32]
      have hWr36 : dataBytes e true [ev36] = [] := by simp [ev36, dataBytes, mkEvent, dataAccessesAt, inst36]
      have hCalMid1 : calls e evsMid1 = [] := by
        simp [evsMid1, calls, mkEvent, targetAt, inst1e, inst22, inst26, inst2a, inst2c, inst2e]
      have hCal32 : calls e [ev32] = ["lantern_is_within_slot_range"] := by
        simp [ev32, calls, mkEvent, hTgt32, hName1]
      have hCal36 : calls e [ev36] = [] := by simp [ev36, calls, mkEvent, targetAt, inst36]
      have hRd : dataBytes e false evs = ((fnReads m a).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
        simp only [evs, dataBytes_append, hPrd, hRdMid1, hRd32, hRdC1, hRd36, hErd, List.nil_append, List.append_nil]
        unfold fnReads; simp only [hm1_lt, ↓reduceIte]; simp only [eq_true hf1, ↓reduceIte]
      have hWr : dataBytes e true evs = [] := by
        simp only [evs, dataBytes_append, hPwr, hWrMid1, hWr32, hWrC1, hWr36, hEwr, List.nil_append]
      have hCal : calls e evs = fnCalls m a := by
        simp only [evs, calls_append, hPcal, hCalMid1, hCal32, hCalC1, hCal36, hEcal, List.nil_append, List.append_nil]
        unfold fnCalls; simp only [hm1_lt, ↓reduceIte]; simp only [eq_true hf1, ↓reduceIte]
      have hLen : evs.length = fnSteps m a := by
        simp [evs, evsMid1, hPlen, hlenC1, hElen, fnSteps, hm1_lt, hf1]; omega
      have hRes : (sf.reg 10#5).toNat = expectedFlag m a := by
        rw [ha0f, hf1_eq, hsc]; simp only [hm1_lt, ↓reduceIte]
        change Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a) =
          if Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a) ≠ 0 then
            Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a)
          else _
        simp only [eq_true hf1, ↓reduceIte]
      have hUnch : ∀ q, ¬spec.writable m a q → ¬False → ¬stack e q → sf.mem q = m q := fun q _ _ hns => by
        rw [hmemf, hmem9]; exact hinvP.1 q hns
      have hStk : stackUse e evs ≤ 96 := hSpUse evs (fun ev hev => by
        simp only [evs, evsMid1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (((((hev | (rfl | rfl | rfl | rfl | rfl | rfl)) | rfl) | hev) | rfl) | hev)
        · exact hPsp ev hev
        · exact Or.inr hspP
        · exact Or.inr hsp1
        · exact Or.inr hsp2
        · exact Or.inr hsp3
        · exact Or.inr hsp4
        · exact Or.inr hsp5
        · exact Or.inr hsp6
        · exact Or.inr (hevC1 ev hev).1
        · exact Or.inr hsp8
        · exact hEsp ev hev)
      have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) :=
        { result := hRes
          writes := fun _ hp => by change _ ∈ dataBytes e true evs at hp; rw [hWr] at hp; cases hp
          reads := fun p hp => Or.inl (hreads_ok evs hRd p hp)
          unchanged := hUnch
          rollback := fun _ _ hp => False.elim hp
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            change c ∈ calls e evs at hc; rw [hCal] at hc
            simp [fnCalls, hm1_lt, hf1] at hc; subst hc; simp [spec, IsCurrentOrPreviousEpoch.spec]
          stack := by change stackUse e evs ≤ 96; exact hStk
          steps := by change evs.length ≤ 111; rw [hLen]; exact fnSteps_le m a
          effects := rfl }
      exact ⟨mf, sf, evs, hwAll, hGuar, ⟨hpcf, hpresf⟩, hRd, hWr, hCal, hLen⟩
    · have heq0_b : s8.reg 10#5 = s8.reg 0#5 :=
        Classical.byContradiction fun h => hf1 (hcmp_f1.mp h)
      have hs9_eq : s9 = cpuAdvance s8 2 := by
        rw [hs9]; simp [cpuStep, inst36, show s8.reg 10#5 = 0#64 from heq0_b]
      have hpc9 : s9.pc = e.base + BitVec.ofNat 64 0x38 := by
        rw [hs9_eq, cpuAdvance_pc, hpc8, BitVec.add_assoc]; rfl
      have hmem9 : s9.mem = sP.mem := by rw [hs9_eq, cpuAdvance_mem, hmem8]
      have hsp9 : s9.reg 2#5 = sp1 := by rw [hs9_eq, cpuAdvance_reg, hsp8]
      have hs9_s1 : s9.reg 9#5 = addr a.store := by rw [hs9_eq, cpuAdvance_reg, hs8_s1]
      have hs9_s2 : s9.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs9_eq, cpuAdvance_reg, hs8_s2]
      have hs9_s3 : s9.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs9_eq, cpuAdvance_reg, hs8_s3]
      have hkeep9 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs9_eq, cpuAdvance_reg]; exact hkeep8 r hr
      obtain ⟨mf, sf, evs2, hwalk2, hbf, haf', hpcf, hmemf, ha0f, hpresf, _, h2rd, h2wr, h2cal, h2len, h2sp⟩ :=
        check2_and_epilogue e m a c1Base hi1 hi2 lo1 lo2 hText120 hImg120 hPlaced hReach2 hName1
          hWin1 hAlign1 hCR1 hProps1 hCode1 hRamWin hadm hent s9 m9 hb9 ha9' hpc9 hsp9
          hs9_s1 hs9_s2 hs9_s3 hkeep9 (hmem9 ▸ hinvP)
      let evs := evsP ++ evsMid1 ++ [ev32] ++ evsC1 ++ [ev36] ++ evs2
      have hwAll : SailDWalk e.canRead 0 e.sail e.cpu mf sf evs := by
        rw [show evs = evsP ++ (evsMid1 ++ (ev32 :: (evsC1 ++ (ev36 :: evs2)))) by simp [evs, List.append_assoc]]
        exact hwalkP _ _ _ (SailDWalk.step rfl rfl hm1 hs1 ha1' (SailDWalk.step rfl rfl hm2 hs2 ha2'
          (SailDWalk.step rfl rfl hm3 hs3 ha3' (SailDWalk.step rfl rfl hm4 hs4 ha4'
          (SailDWalk.step rfl rfl hm5 hs5 ha5' (SailDWalk.step rfl rfl hm6 hs6 ha6'
          (SailDWalk.call rfl hm7 hs7 ha7' (hwalkC1 _ _ _ (SailDWalk.step rfl rfl hm9 hs9 ha9' hwalk2)))))))))
      have hRdMid1 : dataBytes e false evsMid1 = [] := by
        simp [evsMid1, dataBytes, mkEvent, dataAccessesAt, inst1e, inst22, inst26, inst2a, inst2c, inst2e]
      have hRd32 : dataBytes e false [ev32] = [] := by simp [ev32, dataBytes, mkEvent, dataAccessesAt, inst32]
      have hRd36 : dataBytes e false [ev36] = [] := by simp [ev36, dataBytes, mkEvent, dataAccessesAt, inst36]
      have hWrMid1 : dataBytes e true evsMid1 = [] := by
        simp [evsMid1, dataBytes, mkEvent, dataAccessesAt, inst1e, inst22, inst26, inst2a, inst2c, inst2e]
      have hWr32 : dataBytes e true [ev32] = [] := by simp [ev32, dataBytes, mkEvent, dataAccessesAt, inst32]
      have hWr36 : dataBytes e true [ev36] = [] := by simp [ev36, dataBytes, mkEvent, dataAccessesAt, inst36]
      have hCalMid1 : calls e evsMid1 = [] := by
        simp [evsMid1, calls, mkEvent, targetAt, inst1e, inst22, inst26, inst2a, inst2c, inst2e]
      have hCal32 : calls e [ev32] = ["lantern_is_within_slot_range"] := by
        simp [ev32, calls, mkEvent, hTgt32, hName1]
      have hCal36 : calls e [ev36] = [] := by simp [ev36, calls, mkEvent, targetAt, inst36]
      have hRd : dataBytes e false evs = ((fnReads m a).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
        simp only [evs, dataBytes_append, hPrd, hRdMid1, hRd32, hRdC1, hRd36, h2rd, List.nil_append, List.append_nil]
        unfold fnReads; simp only [hm1_lt, ↓reduceIte]; simp only [eq_false hf1, ↓reduceIte, List.flatMap_append, List.filter_append]
      have hWr : dataBytes e true evs = [] := by
        simp only [evs, dataBytes_append, hPwr, hWrMid1, hWr32, hWrC1, hWr36, h2wr, List.nil_append]
      have hCal : calls e evs = fnCalls m a := by
        simp only [evs, calls_append, hPcal, hCalMid1, hCal32, hCalC1, hCal36, h2cal, List.nil_append, List.append_nil]
        unfold fnCalls; simp only [hm1_lt, ↓reduceIte]; simp only [eq_false hf1, ↓reduceIte]
      have hLen : evs.length = fnSteps m a := by
        simp [evs, evsMid1, hPlen, hlenC1, h2len, fnSteps, hm1_lt, hf1]; omega
      have hRes : (sf.reg 10#5).toNat = expectedFlag m a := by
        rw [ha0f, hsc]
        simp only [hm1_lt, ↓reduceIte]
        change (if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
            Lantern.Reference.IsWithinSlotRange.expectedFlag m (a2Args a) else 0) =
          if Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a) ≠ 0 then
            Lantern.Reference.IsWithinSlotRange.expectedFlag m (a1Args a)
          else if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
            Lantern.Reference.IsWithinSlotRange.expectedFlag m (a2Args a) else 0
        simp only [eq_false hf1, ↓reduceIte]
      have hUnch : ∀ q, ¬spec.writable m a q → ¬False → ¬stack e q → sf.mem q = m q := fun q _ _ hns => by
        rw [hmemf, hmem9]; exact hinvP.1 q hns
      have hStk : stackUse e evs ≤ 96 := hSpUse evs (fun ev hev => by
        simp only [evs, evsMid1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (((((hev | (rfl | rfl | rfl | rfl | rfl | rfl)) | rfl) | hev) | rfl) | hev)
        · exact hPsp ev hev
        · exact Or.inr hspP
        · exact Or.inr hsp1
        · exact Or.inr hsp2
        · exact Or.inr hsp3
        · exact Or.inr hsp4
        · exact Or.inr hsp5
        · exact Or.inr hsp6
        · exact Or.inr (hevC1 ev hev).1
        · exact Or.inr hsp8
        · exact h2sp ev hev)
      have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) :=
        { result := hRes
          writes := fun _ hp => by change _ ∈ dataBytes e true evs at hp; rw [hWr] at hp; cases hp
          reads := fun p hp => Or.inl (hreads_ok evs hRd p hp)
          unchanged := hUnch
          rollback := fun _ _ hp => False.elim hp
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            change c ∈ calls e evs at hc; rw [hCal] at hc
            simp [fnCalls, hm1_lt, hf1, check2Calls] at hc
            rcases hc with rfl | ⟨_, rfl⟩ <;> simp [spec, IsCurrentOrPreviousEpoch.spec]
          stack := by change stackUse e evs ≤ 96; exact hStk
          steps := by change evs.length ≤ 111; rw [hLen]; exact fnSteps_le m a
          effects := rfl }
      exact ⟨mf, sf, evs, hwAll, hGuar, ⟨hpcf, hpresf⟩, hRd, hWr, hCal, hLen⟩
  · have hne0 : s1.reg 5#5 ≠ s1.reg 0#5 := fun heq => hm1_lt (hcmp1.mp heq)
    have hs2_eq : s2 = { s1 with pc := s1.pc + 22#64 } := by
      rw [hs2]; simp [cpuStep, inst22, hne0, show (22#13 : BitVec 13).signExtend 64 = 22#64 from by decide]
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 0x38 := by
      rw [hs2_eq, hpc1, BitVec.add_assoc]; rfl
    have hmem2 : s2.mem = sP.mem := by rw [hs2_eq, hmem1]
    have hsp2 : s2.reg 2#5 = sp1 := by rw [hs2_eq]; exact hsp1
    have hs2_s1 : s2.reg 9#5 = addr a.store := by rw [hs2_eq]; exact hs1_s1
    have hs2_s2 : s2.reg 18#5 = BitVec.ofNat 64 a.epoch := by rw [hs2_eq]; exact hs1_s2
    have hs2_s3 : s2.reg 19#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs2_eq]; exact hs1_s3
    have hkeep2 : ∀ r ∈ ([3, 4, 8, 27] : List Nat), s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2_eq]; exact hkeep1 r hr
    obtain ⟨mf, sf, evs2, hwalk2, hbf, haf', hpcf, hmemf, ha0f, hpresf, _, h2rd, h2wr, h2cal, h2len, h2sp⟩ :=
      check2_and_epilogue e m a c1Base hi1 hi2 lo1 lo2 hText120 hImg120 hPlaced hReach2 hName1
        hWin1 hAlign1 hCR1 hProps1 hCode1 hRamWin hadm hent s2 m2 hb2 ha2' hpc2 hsp2
        hs2_s1 hs2_s2 hs2_s3 hkeep2 (hmem2 ▸ hinvP)
    let evs := evsP ++ [mkEvent sP inst1e, mkEvent s1 inst22] ++ evs2
    have hwAll : SailDWalk e.canRead 0 e.sail e.cpu mf sf evs := by
      rw [show evs = evsP ++ (mkEvent sP inst1e :: mkEvent s1 inst22 :: evs2) by simp [evs, List.append_assoc]]
      exact hwalkP _ _ _ (SailDWalk.step rfl rfl hm1 hs1 ha1' (SailDWalk.step rfl rfl hm2 hs2 ha2' hwalk2))
    have hRdPair : dataBytes e false [mkEvent sP inst1e, mkEvent s1 inst22] = [] := by
      simp [dataBytes, mkEvent, dataAccessesAt, inst1e, inst22]
    have hWrPair : dataBytes e true [mkEvent sP inst1e, mkEvent s1 inst22] = [] := by
      simp [dataBytes, mkEvent, dataAccessesAt, inst1e, inst22]
    have hCalPair : calls e [mkEvent sP inst1e, mkEvent s1 inst22] = [] := by
      simp [calls, mkEvent, targetAt, inst1e, inst22]
    have hRd : dataBytes e false evs = ((fnReads m a).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
      simp only [evs, dataBytes_append, hPrd, hRdPair, h2rd, List.nil_append]
      simp only [fnReads, hm1_lt, ↓reduceIte]
    have hWr : dataBytes e true evs = [] := by
      simp only [evs, dataBytes_append, hPwr, hWrPair, h2wr, List.nil_append]
    have hCal : calls e evs = fnCalls m a := by
      simp only [evs, calls_append, hPcal, hCalPair, h2cal, List.nil_append]
      simp only [fnCalls, hm1_lt, ↓reduceIte]
    have hLen : evs.length = fnSteps m a := by
      simp [evs, hPlen, h2len, fnSteps, hm1_lt]; omega
    have hRes : (sf.reg 10#5).toNat = expectedFlag m a := by
      rw [ha0f, hsc]; simp only [hm1_lt, ↓reduceIte, a2Args]
    have hUnch : ∀ q, ¬spec.writable m a q → ¬False → ¬stack e q → sf.mem q = m q := fun q _ _ hns => by
      rw [hmemf, hmem2]; exact hinvP.1 q hns
    have hStk : stackUse e evs ≤ 96 := hSpUse evs (fun ev hev => by
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (hev | (rfl | rfl)) | hev
      · exact hPsp ev hev
      · exact Or.inr hspP
      · exact Or.inr hsp1
      · exact h2sp ev hev)
    have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) :=
      { result := hRes
        writes := fun _ hp => by change _ ∈ dataBytes e true evs at hp; rw [hWr] at hp; cases hp
        reads := fun p hp => Or.inl (hreads_ok evs hRd p hp)
        unchanged := hUnch
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ calls e evs at hc; rw [hCal] at hc
          simp [fnCalls, hm1_lt, check2Calls] at hc
          rcases hc with ⟨_, rfl⟩; simp [spec, IsCurrentOrPreviousEpoch.spec]
        stack := by change stackUse e evs ≤ 96; exact hStk
        steps := by change evs.length ≤ 111; rw [hLen]; exact fnSteps_le m a
        effects := rfl }
    exact ⟨mf, sf, evs, hwAll, hGuar, ⟨hpcf, hpresf⟩, hRd, hWr, hCal, hLen⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hpreset⟩
  have hfix : fixEnv e := ⟨a.preset, hpreset⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm hpreset
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hpreset.2.2.2.2.2.2.1]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hpreset.2.2.2.2.2.2.1] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw' hwalk
    rw [hproj]
    exact ⟨hguar, hret⟩

private theorem u64At_of_sameBytes (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ k < 8, m₁ (BitVec.ofNat 64 (a + k)) = m₂ (BitVec.ofNat 64 (a + k))) :
    u64At m₁ a = u64At m₂ a := by
  simp only [u64At, readLE, byteAt, addr, Nat.add_assoc]
  have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem store_fields_eq_of_same (m₁ m₂ : Lantern.Reference.Memory) (store : Nat)
    (hfit : Fits store 2224)
    (hsame : ∀ p, Within store 2224 p → m₁ p = m₂ p) :
    Lantern.Reference.IsCurrentOrPreviousEpoch.slotDurationMs m₁ store =
      Lantern.Reference.IsCurrentOrPreviousEpoch.slotDurationMs m₂ store ∧
    Lantern.Reference.IsCurrentOrPreviousEpoch.genesisTimeMs m₁ store =
      Lantern.Reference.IsCurrentOrPreviousEpoch.genesisTimeMs m₂ store ∧
    Lantern.Reference.IsCurrentOrPreviousEpoch.disparity m₁ store =
      Lantern.Reference.IsCurrentOrPreviousEpoch.disparity m₂ store := by
  have hfield (off : Nat) (hoff : off + 8 ≤ 2224) : u64At m₁ (store + off) = u64At m₂ (store + off) := by
    apply u64At_of_sameBytes
    intro k hk
    apply hsame
    unfold Within at ⊢
    unfold Fits at hfit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hfield 416 (by omega), hfield 16 (by omega), hfield 640 (by omega)⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨⟨_, hadm₁⟩, hpr₁⟩ ⟨⟨_, hadm₂⟩, hpr₂⟩
    hsame hpubBytes hex₁ hex₂
  obtain ⟨fS₁, fC₁, evs₁, hwalk₁, _, _, hRd₁, hWr₁, hCal₁, hLen₁⟩ :=
    eval_fn e₁ m₁ a hent₁ ⟨a.preset, hpr₁⟩ hadm₁ hpr₁
  obtain ⟨fS₂, fC₂, evs₂, hwalk₂, _, _, hRd₂, hWr₂, hCal₂, hLen₂⟩ :=
    eval_fn e₂ m₂ a hent₂ ⟨a.preset, hpr₂⟩ hadm₂ hpr₂
  obtain ⟨evs₁', hw₁', hproj₁⟩ := hex₁
  rw [hpr₁.2.2.2.2.2.2.1] at hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₁' hwalk₁
  obtain ⟨evs₂', hw₂', hproj₂⟩ := hex₂
  rw [hpr₂.2.2.2.2.2.2.1] at hw₂'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₂' hwalk₂
  rcases hsame with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hStkEq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by unfold stack; rw [hsp, hbound]
  have hImgEq : ∀ p, image e₁ p ↔ image e₂ p := fun p => by unfold image; rw [hbase, htext]
  have hm_eq : ∀ q, Within a.store 2224 q → m₁ q = m₂ q := fun q hq =>
    hpubBytes q hq (by simp [spec, IsCurrentOrPreviousEpoch.spec])
  obtain ⟨hdur, hgen, hdisp⟩ := store_fields_eq_of_same m₁ m₂ a.store hent₁.2.1 hm_eq
  have hdur' (x : Lantern.Reference.IsWithinSlotRange.Args) (hx : x.store = a.store) :
      Lantern.Reference.IsWithinSlotRange.slotDurationMs m₁ x =
        Lantern.Reference.IsWithinSlotRange.slotDurationMs m₂ x := by
    change Lantern.Reference.IsCurrentOrPreviousEpoch.slotDurationMs m₁ x.store =
      Lantern.Reference.IsCurrentOrPreviousEpoch.slotDurationMs m₂ x.store
    rw [hx]; exact hdur
  have hgen' (x : Lantern.Reference.IsWithinSlotRange.Args) (hx : x.store = a.store) :
      Lantern.Reference.IsWithinSlotRange.genesisTimeMs m₁ x =
        Lantern.Reference.IsWithinSlotRange.genesisTimeMs m₂ x := by
    change Lantern.Reference.IsCurrentOrPreviousEpoch.genesisTimeMs m₁ x.store =
      Lantern.Reference.IsCurrentOrPreviousEpoch.genesisTimeMs m₂ x.store
    rw [hx]; exact hgen
  have hdisp' (x : Lantern.Reference.IsWithinSlotRange.Args) (hx : x.store = a.store) :
      Lantern.Reference.IsWithinSlotRange.disparity m₁ x =
        Lantern.Reference.IsWithinSlotRange.disparity m₂ x := by
    change Lantern.Reference.IsCurrentOrPreviousEpoch.disparity m₁ x.store =
      Lantern.Reference.IsCurrentOrPreviousEpoch.disparity m₂ x.store
    rw [hx]; exact hdisp
  have hc1_acc_eq (x : Lantern.Reference.IsWithinSlotRange.Args) (hx : x.store = a.store) :
      c1Accesses m₁ x = c1Accesses m₂ x := by
    unfold c1Accesses c1SlotTimeAcc
    rw [hdur' x hx, hgen' x hx, hdisp' x hx]
  have hc1_stp_eq (x : Lantern.Reference.IsWithinSlotRange.Args) (hx : x.store = a.store) :
      c1Steps m₁ x = c1Steps m₂ x := by
    unfold c1Steps c1SlotTimeLen c1_satSlotTime
    rw [hdur' x hx, hgen' x hx, hdisp' x hx]
  have hf1_eq (h1 : a.epoch * slotsPerEpoch a.preset < 2 ^ 64) :
      Lantern.Reference.IsWithinSlotRange.expectedFlag m₁ (a1Args a) =
        Lantern.Reference.IsWithinSlotRange.expectedFlag m₂ (a1Args a) := by
    have hspe : slotsPerEpoch a.preset - 1 < 2 ^ 64 := by cases a.preset <;> decide
    rw [Lantern.Reference.IsWithinSlotRange.expectedFlag_eq m₁ _ h1 hspe hent₁.2.2.2.1,
        Lantern.Reference.IsWithinSlotRange.expectedFlag_eq m₂ _ h1 hspe hent₁.2.2.2.1]
    unfold Lantern.Reference.IsWithinSlotRange.isWithinSlotRangeNat
    rw [hdur' (a1Args a) rfl, hgen' (a1Args a) rfl, hdisp' (a1Args a) rfl]
  have hFnRd : fnReads m₁ a = fnReads m₂ a := by
    unfold fnReads check2Reads
    by_cases h1 : a.epoch * slotsPerEpoch a.preset < 2 ^ 64
    · simp only [h1, ↓reduceIte, hf1_eq h1, hc1_acc_eq (a1Args a) rfl, hc1_acc_eq (a2Args a) rfl]
    · simp only [h1, ↓reduceIte, hc1_acc_eq (a2Args a) rfl]
  have hFnCal : fnCalls m₁ a = fnCalls m₂ a := by
    unfold fnCalls check2Calls
    by_cases h1 : a.epoch * slotsPerEpoch a.preset < 2 ^ 64
    · simp only [h1, ↓reduceIte, hf1_eq h1]
    · simp only [h1, ↓reduceIte]
  have hFnStp : fnSteps m₁ a = fnSteps m₂ a := by
    unfold fnSteps check2Steps
    by_cases h1 : a.epoch * slotsPerEpoch a.preset < 2 ^ 64
    · simp only [h1, ↓reduceIte, hf1_eq h1, hc1_stp_eq (a1Args a) rfl, hc1_stp_eq (a2Args a) rfl]
    · simp only [h1, ↓reduceIte, hc1_stp_eq (a2Args a) rfl]
  rw [hproj₁, hproj₂]
  have hRdEq : (project e₁ f₁.cpu evs₁').reads = (project e₂ f₂.cpu evs₂').reads := by
    change dataBytes e₁ false evs₁' = dataBytes e₂ false evs₂'
    rw [hRd₁, hRd₂, hFnRd]
    apply congrArg (fun f => List.filter f ((fnReads m₂ a).flatMap DataAccess.addresses))
    funext p
    by_cases hs1 : stack e₁ p <;> by_cases hi1 : image e₁ p
    · simp [hs1, hi1, (hStkEq p).mp hs1, (hImgEq p).mp hi1]
    · simp [hs1, hi1, (hStkEq p).mp hs1, mt (hImgEq p).mpr hi1]
    · simp [hs1, hi1, mt (hStkEq p).mpr hs1, (hImgEq p).mp hi1]
    · simp [hs1, hi1, mt (hStkEq p).mpr hs1, mt (hImgEq p).mpr hi1]
  have hWrEq : (project e₁ f₁.cpu evs₁').writes = (project e₂ f₂.cpu evs₂').writes := by
    change dataBytes e₁ true evs₁' = dataBytes e₂ true evs₂'
    rw [hWr₁, hWr₂]
  have hCalEq : (project e₁ f₁.cpu evs₁').calls = (project e₂ f₂.cpu evs₂').calls := by
    change calls e₁ evs₁' = calls e₂ evs₂'
    rw [hCal₁, hCal₂, hFnCal]
  have hStepEq : (project e₁ f₁.cpu evs₁').steps = (project e₂ f₂.cpu evs₂').steps := by
    change evs₁'.length = evs₂'.length
    rw [hLen₁, hLen₂, hFnStp]
  exact ⟨hRdEq, hWrEq, hCalEq, rfl, hStepEq⟩

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      exact ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact ih (base + 1) (by simp at hk; omega)

private theorem list_getElem!_eq {α : Type} [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem list_ofFn_get! {n : Nat} (f : Fin n → BitVec 8) (i : Nat) (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [list_getElem!_eq (List.ofFn f) i (by simp [hi]), List.getElem_ofFn]

private def nvBase : Addr := 0x80000000#64
private def nvC1Base : Addr := 0x80001000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80002000#64
private def nvArgs : Args := { preset := .mainnet, store := 0x81000000, epoch := 0, current_time_ms := 0 }
private def nvHi1 : BitVec 20 := 1#20
private def nvLo1 : BitVec 12 := 0xfd2#12
private def nvHi2 : BitVec 20 := 1#20
private def nvLo2 : BitVec 12 := 0xfae#12

private def nvCallerBytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 120 => linkedByte .mainnet nvHi1 nvLo1 nvHi2 nvLo2 i.1)

private def nvC1Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 114 => c1LinkedByte i.1)

private theorem nvCallerBytes_len : nvCallerBytes.length = 120 := by simp [nvCallerBytes]
private theorem nvC1Bytes_len : nvC1Bytes.length = 114 := by simp [nvC1Bytes]

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 120 then
    nvCallerBytes[p.toNat - 0x80000000]!
  else if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 114 then
    nvC1Bytes[p.toNat - 0x80001000]!
  else if p.toNat = 0x81000000 + 416 then
    1#8
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  (fillBytes (fillBytes
    (fillZeros ∅ 0x80000000 0x80000000)
    0x80000000 nvCallerBytes)
    0x80001000 nvC1Bytes).insert (0x81000000 + 416) 1#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.epoch
      else if r = 12#5 then BitVec.ofNat 64 nvArgs.current_time_ms
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  by_cases hdur : 0x81000000 + 416 = p.toNat
  · simp only [beq_iff_eq, hdur, ↓reduceIte]
    have hdur' : p.toNat = 0x81000000 + 416 := hdur.symm
    simp only [nvMem, hdur']
    decide
  · simp only [beq_iff_eq, hdur, ↓reduceIte, ← Std.ExtHashMap.get?_eq_getElem?]
    let m0 := fillZeros ∅ 0x80000000 0x80000000
    let m1 := fillBytes m0 0x80000000 nvCallerBytes
    by_cases hc1 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 114
    · have hlen : p.toNat - 0x80001000 < nvC1Bytes.length := by rw [nvC1Bytes_len]; omega
      have hhit := fillBytes_get?_hit m1 0x80001000 nvC1Bytes (p.toNat - 0x80001000) hlen
      rw [show 0x80001000 + (p.toNat - 0x80001000) = p.toNat by omega] at hhit
      rw [hhit]
      dsimp only [nvMem]
      have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 120) := by omega
      simp only [h0, hc1, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x80001000) hlen).symm
    · rw [fillBytes_get?_miss m1 0x80001000 nvC1Bytes p.toNat (by rw [nvC1Bytes_len]; omega)]
      by_cases hc0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 120
      · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by rw [nvCallerBytes_len]; omega
        have hhit := fillBytes_get?_hit m0 0x80000000 nvCallerBytes (p.toNat - 0x80000000) hlen
        rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
        rw [hhit]
        dsimp only [nvMem]
        simp only [hc0, and_self, ↓reduceIte]
        exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x80000000) hlen).symm
      · rw [fillBytes_get?_miss m0 0x80000000 nvCallerBytes p.toNat
            (by rw [nvCallerBytes_len]; have := hwin.1; right; omega),
          fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
        have hdur' : ¬(p.toNat = 0x81000000 + 416) := fun h => hdur h.symm
        simp [nvMem, hc0, hc1, hdur']

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC1Base : nvC1Base.toNat = 0x80001000 := rfl
  have hnvSp : nvSp.toNat = 0x90000000 := rfl
  have hnvRa : nvRa.toNat = 0x80002000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  have hnvStore : (addr nvArgs.store).toNat = 0x81000000 := rfl
  have hBytesLen : bytes0.size = 120 := rfl
  have hC1BytesLen : _root_.Lantern.Models.RISCV64.lantern_is_within_slot_range.bytes0.size = 114 := rfl
  let canWritePred : Addr → Nat → Bool := fun a n =>
    decide (RAMWindow a n ∧ ∀ k < n,
      ¬Within nvBase.toNat 120 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvC1Base.toNat 116 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 96
      calleeName := fun a => if a = nvC1Base then "lantern_is_within_slot_range" else ""
      view := StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu
      board := ScalarBoard nvSail
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → decide (RAMWindow p 1) = true
      placed := RAMWindow nvBase 120 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < 120, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet nvHi1 nvLo1 nvHi2 nvLo2 i
      execRun := SailDWalk (fun a n => decide (RAMWindow a n)) 0
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := canWritePred }
  have hPlaced : e.placed := ⟨by unfold RAMWindow; rw [hnvBase]; omega, by dsimp only [nvBase]; decide, fun i hi => by
    dsimp only [nvCpu, nvMem]
    have hadd : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvBase]
      simp [show (0x80000000 : Nat) + i < 2 ^ 64 by omega]
    have hc0 : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 120 := by omega
    rw [hadd]; simp only [hc0, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    dsimp only [nvCallerBytes]; exact list_ofFn_get! _ i hi⟩
  have hpr : HasCalleePreset e .mainnet := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl,
      nvC1Base, nvHi1, nvHi2, nvLo1, nvLo2,
      relocs0_eq, relocs1_eq,
      by simp [e],
      by decide, by decide, rfl,
      by unfold RAMWindow; rw [hnvC1Base]; omega, by decide,
      fun j hj => decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC1Base,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC1Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2
          simp only [BitVec.add_zero] at h0
          apply h0; unfold Within; rw [hnvC1Base]; omega,
      fun i hi => by
        have hadd : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC1Base]
          simp [show (0x80001000 : Nat) + i < 2 ^ 64 by omega]
        have hc0 : ¬(0x80000000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80000000 + 120) := by omega
        have hc1 : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 114 := by omega
        dsimp only [e, nvCpu, nvMem]
        rw [hadd]; simp only [hc0, hc1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC1Bytes]; exact list_ofFn_get! _ i hi⟩
  have hdur_pos : 0 < slotDurationMs nvMem nvArgs.store := by
    have hbyte0 : byteAt nvMem (nvArgs.store + 416) = ⟨1#8⟩ := by
      unfold byteAt addr nvArgs nvMem
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      decide
    change 0 < u64At nvMem (nvArgs.store + 416)
    unfold u64At readLE
    rw [hbyte0]
    have h1 : (⟨1#8⟩ : UInt8).toNat = 1 := rfl
    omega
  have hdisp_0 : disparity nvMem nvArgs.store = 0 := by
    change u64At nvMem (nvArgs.store + 640) = 0
    have hzb (k : Nat) (hk : k < 8) : byteAt nvMem (nvArgs.store + 640 + k) = ⟨0#8⟩ := by
      unfold byteAt addr nvArgs nvMem
      dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h0 : ¬(0x80000000 ≤ 0x81000000 + 640 + k ∧ 0x81000000 + 640 + k < 0x80000000 + 120) := by omega
      have h1 : ¬(0x80001000 ≤ 0x81000000 + 640 + k ∧ 0x81000000 + 640 + k < 0x80001000 + 114) := by omega
      have h2 : ¬(0x81000000 + 640 + k = 0x81000000 + 416) := by omega
      simp [h0, h1, h2]
    have readLE_zero : ∀ (n a0 : Nat),
        (∀ k < n, byteAt nvMem (a0 + k) = ⟨0#8⟩) → readLE nvMem a0 n = 0 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro a0 h
        have h0 : byteAt nvMem a0 = ⟨0#8⟩ := by simpa using h 0 (by omega)
        have hn : readLE nvMem (a0 + 1) n = 0 :=
          ih (a0 + 1) fun k hk => by
            rw [show a0 + 1 + k = a0 + (k + 1) by omega]
            exact h (k + 1) (by omega)
        unfold readLE
        rw [h0, hn]
        rfl
    exact readLE_zero 8 (nvArgs.store + 640) hzb
  refine ⟨e, nvMem, nvArgs, ?_, ⟨⟨⟨.mainnet, hpr⟩, ?_⟩, hpr⟩⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by decide, hdur_pos, ?_⟩
    rw [hdisp_0]; decide
  · refine {
      board := nvSail_board
      view := nvSail_view
      placed := hPlaced
      imageRead := fun q him => decide_eq_true (by
        simp only [Within, hBytesLen] at him
        rw [hnvBase] at him
        unfold RAMWindow; omega)
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        dsimp only [argsList, IsCurrentOrPreviousEpoch.argsList] at hi
        simp only [List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        dsimp only [argsList, IsCurrentOrPreviousEpoch.argsList] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h <;> rw [h] <;> dsimp only [nvArgs] <;> omega
      spAligned := by rw [hnvReg2, hnvSp]
      stackBound := rfl
      stackRAM := by rw [hnvReg2, hnvSp]; decide
      raEven := by decide
      stackApart := fun q hst => by
        simp only [e, stack, hnvReg2, spec, IsCurrentOrPreviousEpoch.spec,
          IsCurrentOrPreviousEpoch.stackBytes,
          IsCurrentOrPreviousEpoch.readable, Within, nvArgs, image, hBytesLen,
          IsCurrentOrPreviousEpoch.STORE_FIXED, IsWithinSlotRange.STORE_FIXED,
          IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE] at hst ⊢
        rw [hnvSp] at hst; rw [hnvBase]
        refine ⟨by omega, by omega, fun hw => hw⟩
      dataApart := fun _ hw => by simp [spec, IsCurrentOrPreviousEpoch.spec] at hw
      stackPerm := fun q hst => by
        simp only [e, stack, hnvReg2] at hst
        rw [hnvSp] at hst
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), decide_eq_true ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩⟩
        unfold Within
        have hpk : (q + BitVec.ofNat 64 k).toNat = q.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hpk, hnvBase, hnvC1Base]; omega
      readPerm := fun q hr => by
        simp only [spec, IsCurrentOrPreviousEpoch.spec, IsCurrentOrPreviousEpoch.readable, Within, nvArgs,
          IsCurrentOrPreviousEpoch.STORE_FIXED, IsWithinSlotRange.STORE_FIXED,
          IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE] at hr
        exact decide_eq_true (by unfold RAMWindow; omega)
      writePerm := fun _ hw => by simp [spec, IsCurrentOrPreviousEpoch.spec] at hw }

end Witness

end Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch

namespace Lantern.RISCV64.lantern_is_current_or_previous_epoch

abbrev stepBound := Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.stepBound
abbrev machine := Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.machine

theorem equal : Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.equal

theorem publicTrace : Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.spec.entry m a ∧
    machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_current_or_previous_epoch.nonVacuity

end Lantern.RISCV64.lantern_is_current_or_previous_epoch
end
