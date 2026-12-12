import LanternReference.IsCurrentOrNextSlot
import LanternReference.IsWithinSlotRange
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_current_or_next_slotImage
import LanternModels.RISCV64.lantern_is_within_slot_rangeImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_is_within_slot_range.Equal

/-!
Formal verification of `lantern_is_current_or_next_slot` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.IsCurrentOrNextSlot.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_is_current_or_next_slot.{bytes0, relocations0}`, executing on the
pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) and composing with
`Lantern.RISCV64.lantern_is_within_slot_range.equal`.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_current_or_next_slot (bytes0 relocations0 variants Variant)
open Lantern.Reference
open Lantern.Reference.IsCurrentOrNextSlot
open Lantern.Reference.IsWithinSlotRange (STORE_FIXED STORE_CONFIG STORE_GENESIS_TIME_MS STORE_SLOT_DURATION_MS
  STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY CONFIG_SIZE CONFIG_SLOT_DURATION_MS
  CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY slotDurationMs genesisTimeMs disparity)
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsCurrentOrNextSlot.spec
abbrev argsList := Lantern.Reference.IsCurrentOrNextSlot.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 96

def fetchTextBytes : Nat := 50

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x97#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x80e7#32

def expectedRelocs : List Lantern.Models.Relocation := [
  ⟨0xe, "lantern_is_within_slot_range", "R_RISCV_CALL_PLT"⟩,
  ⟨0x16, ".local+0x2a", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x22, "lantern_is_within_slot_range", "R_RISCV_CALL_PLT"⟩
]

def linkedByte (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat) : BitVec 8 :=
  if i == 0xe then (auipcWord hi1).extractLsb' 0 8
  else if i == 0xf then (auipcWord hi1).extractLsb' 8 8
  else if i == 0x10 then (auipcWord hi1).extractLsb' 16 8
  else if i == 0x11 then (auipcWord hi1).extractLsb' 24 8
  else if i == 0x12 then (jalrWord lo1).extractLsb' 0 8
  else if i == 0x13 then (jalrWord lo1).extractLsb' 8 8
  else if i == 0x14 then (jalrWord lo1).extractLsb' 16 8
  else if i == 0x15 then (jalrWord lo1).extractLsb' 24 8
  else if i == 0x16 then 0x11#8
  else if i == 0x17 then 0xe9#8
  else if i == 0x22 then (auipcWord hi2).extractLsb' 0 8
  else if i == 0x23 then (auipcWord hi2).extractLsb' 8 8
  else if i == 0x24 then (auipcWord hi2).extractLsb' 16 8
  else if i == 0x25 then (auipcWord hi2).extractLsb' 24 8
  else if i == 0x26 then (jalrWord lo2).extractLsb' 0 8
  else if i == 0x27 then (jalrWord lo2).extractLsb' 8 8
  else if i == 0x28 then (jalrWord lo2).extractLsb' 16 8
  else if i == 0x29 then (jalrWord lo2).extractLsb' 24 8
  else if h : i < bytes0.size then (bytes0[i]).toBitVec
  else 0#8

/-! ## Callee Linked Image (`lantern_is_within_slot_range`, 114B) -/

private def cExpectedRelocs : List Lantern.Models.Relocation := [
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

private def cLinkedBytes : ByteArray :=
  let bs := Lantern.Models.RISCV64.lantern_is_within_slot_range.bytes0
  let rels := Lantern.Models.RISCV64.lantern_is_within_slot_range.relocations0
  if rels == cExpectedRelocs then
    let b := bs.data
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
    bs

private def cByte (i : Nat) : BitVec 8 :=
  (cLinkedBytes.data[i]!).toBitVec

private def cHalf (off : Nat) : BitVec 16 :=
  (cByte (off + 1)).append (cByte off)

private def cWord (off : Nat) : BitVec 32 :=
  (((cByte (off + 3)).append (cByte (off + 2))).append (cByte (off + 1))).append (cByte off)

private theorem cw_00 : cWord 0x00 = 0x1a053803#32 := by decide
private theorem cw_04 : cWord 0x04 = 0x0305b8b3#32 := by decide
private theorem cw_08 : cWord 0x08 = 0x03058733#32 := by decide
private theorem cw_0c : cWord 0x0c = 0x00089763#32 := by decide
private theorem cw_10 : cWord 0x10 = 0x01053803#32 := by decide
private theorem ch_14 : cHalf 0x14 = 0x9742#16 := by decide
private theorem cw_16 : cWord 0x16 = 0x01077363#32 := by decide
private theorem ch_1a : cHalf 0x1a = 0x577d#16 := by decide
private theorem cw_1c : cWord 0x1c = 0x28053803#32 := by decide
private theorem cw_20 : cWord 0x20 = 0x010687b3#32 := by decide
private theorem cw_24 : cWord 0x24 = 0x0107f363#32 := by decide
private theorem ch_28 : cHalf 0x28 = 0x57fd#16 := by decide
private theorem cw_2a : cWord 0x2a = 0x04e7e263#32 := by decide
private theorem cw_2e : cWord 0x2e = 0x00c582b3#32 := by decide
private theorem cw_32 : cWord 0x32 = 0x02b2ec63#32 := by decide
private theorem ch_36 : cHalf 0x36 = 0x0285#16 := by decide
private theorem cw_38 : cWord 0x38 = 0x02028963#32 := by decide
private theorem cw_3c : cWord 0x3c = 0x1a053803#32 := by decide
private theorem cw_40 : cWord 0x40 = 0x0302b8b3#32 := by decide
private theorem cw_44 : cWord 0x44 = 0x03028733#32 := by decide
private theorem cw_48 : cWord 0x48 = 0x00089763#32 := by decide
private theorem cw_4c : cWord 0x4c = 0x01053803#32 := by decide
private theorem ch_50 : cHalf 0x50 = 0x9742#16 := by decide
private theorem cw_52 : cWord 0x52 = 0x01077363#32 := by decide
private theorem ch_56 : cHalf 0x56 = 0x577d#16 := by decide
private theorem cw_58 : cWord 0x58 = 0x28053803#32 := by decide
private theorem cw_5c : cWord 0x5c = 0x010707b3#32 := by decide
private theorem cw_60 : cWord 0x60 = 0x0107f363#32 := by decide
private theorem ch_64 : cHalf 0x64 = 0x57fd#16 := by decide
private theorem cw_66 : cWord 0x66 = 0x00d7e463#32 := by decide
private theorem ch_6a : cHalf 0x6a = 0x4505#16 := by decide
private theorem ch_6c : cHalf 0x6c = 0x8082#16 := by decide
private theorem ch_6e : cHalf 0x6e = 0x4501#16 := by decide
private theorem ch_70 : cHalf 0x70 = 0x8082#16 := by decide

private theorem c_rvc_14 : isRVC 0x9742#16 = true := by decide
private theorem c_rvc_1a : isRVC 0x577d#16 = true := by decide
private theorem c_rvc_28 : isRVC 0x57fd#16 = true := by decide
private theorem c_rvc_36 : isRVC 0x0285#16 = true := by decide
private theorem c_rvc_6a : isRVC 0x4505#16 = true := by decide
private theorem c_rvc_6c : isRVC 0x8082#16 = true := by decide
private theorem c_rvc_6e : isRVC 0x4501#16 = true := by decide

private theorem c_not_rvc_00 : isRVC (cHalf 0x00) = false := by decide
private theorem c_not_rvc_04 : isRVC (cHalf 0x04) = false := by decide
private theorem c_not_rvc_08 : isRVC (cHalf 0x08) = false := by decide
private theorem c_not_rvc_0c : isRVC (cHalf 0x0c) = false := by decide
private theorem c_not_rvc_10 : isRVC (cHalf 0x10) = false := by decide
private theorem c_not_rvc_16 : isRVC (cHalf 0x16) = false := by decide
private theorem c_not_rvc_1c : isRVC (cHalf 0x1c) = false := by decide
private theorem c_not_rvc_20 : isRVC (cHalf 0x20) = false := by decide
private theorem c_not_rvc_24 : isRVC (cHalf 0x24) = false := by decide
private theorem c_not_rvc_2a : isRVC (cHalf 0x2a) = false := by decide
private theorem c_not_rvc_2e : isRVC (cHalf 0x2e) = false := by decide
private theorem c_not_rvc_32 : isRVC (cHalf 0x32) = false := by decide
private theorem c_not_rvc_38 : isRVC (cHalf 0x38) = false := by decide
private theorem c_not_rvc_3c : isRVC (cHalf 0x3c) = false := by decide
private theorem c_not_rvc_40 : isRVC (cHalf 0x40) = false := by decide
private theorem c_not_rvc_44 : isRVC (cHalf 0x44) = false := by decide
private theorem c_not_rvc_48 : isRVC (cHalf 0x48) = false := by decide
private theorem c_not_rvc_4c : isRVC (cHalf 0x4c) = false := by decide
private theorem c_not_rvc_52 : isRVC (cHalf 0x52) = false := by decide
private theorem c_not_rvc_58 : isRVC (cHalf 0x58) = false := by decide
private theorem c_not_rvc_5c : isRVC (cHalf 0x5c) = false := by decide
private theorem c_not_rvc_60 : isRVC (cHalf 0x60) = false := by decide
private theorem c_not_rvc_66 : isRVC (cHalf 0x66) = false := by decide

/-! ## Unified Instruction Set, Semantics, and `SailDWalk` -/

private abbrev inst00 : instruction := .Make_instruction_C (.C_ADDI16SP 0x3d#6)
private abbrev inst02 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev inst04 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
private abbrev inst06 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
private abbrev inst08 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5))
private abbrev inst0a : instruction := .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))
private abbrev instLi12 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 12#5))
private abbrev instAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev instJalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev inst16 : instruction := .Make_instruction_C (.C_BNEZ (10#8, .Cregidx 2#3))
private abbrev inst18 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5))
private abbrev inst1a : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5))
private abbrev inst1c : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 11#5))
private abbrev inst20 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 13#5))
private abbrev inst2a : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev inst2c : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev instJr : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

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

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) => [⟨true, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 13#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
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

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 0x3d#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 10#5) }
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 11#5) }
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 12#5)
  | .Make_instruction_C (.C_LI (0#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 0#64
  | .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5)) =>
      cpuPut { s with pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s 4).pc
  | .Make_instruction_C (.C_BNEZ (10#8, .Cregidx 2#3)) =>
      if s.reg 10#5 ≠ 0#64 then { s with pc := s.pc + 20#64 } else cpuAdvance s 2
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + (0xfff#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_ADDI16SP 3#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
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
  | _ => s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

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

private theorem ret_not_call {i : instruction} (h : isRet i = true) : isCall i = false := by
  cases i with
  | Make_instruction_C c => rfl
  | _ => cases h

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : SailDWalk canRead d m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂; exact ⟨rfl, rfl, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [ret_not_call hRet₁] at hCall₂; cases hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | ret hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | ret _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [ret_not_call hRet₁] at hCall₂; cases hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [ret_not_call hRet₂] at hCall₁; cases hCall₁
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [ret_not_call hRet₂] at hCall₁; cases hCall₁
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₂ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₂; cases hNot₂
  | step hNot₁ hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNot₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

/-! ## Environment Contract (`HasImage`, `fixEnv`, `machine`) -/

def HasImage (e : Env) (_v : Variant) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  relocations0 = expectedRelocs ∧
  ∃ cBase : Addr, ∃ hi1 hi2 : BitVec 20, ∃ lo1 lo2 : BitVec 12,
    e.calleeName cBase = "lantern_is_within_slot_range" ∧
    (e.base + 14#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = cBase ∧
    (e.base + 34#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = cBase ∧
    e.placed = (RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 48#64) 1 = true ∧ e.canRead (e.base + 49#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
    Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase e.cpu ∧
    e.canRead (cBase + 114#64) 1 = true ∧
    e.canRead (cBase + 115#64) 1 = true ∧
    (∀ q, Within cBase.toNat 114 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Low-Level BitVec & Memory Helpers -/

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
  rcases h with h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega,
      show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem auipc_imm_eq (hi : BitVec 20) :
    ((hi +++ 0#12 : BitVec 32).signExtend 64) = hi.signExtend 64 <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hmsb : (hi +++ 0#12).msb = hi.msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    simp
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hk,
    decide_true, Bool.true_and, hmsb]
  by_cases hk12 : k < 12
  · have hk32 : k < 32 := by omega
    simp [hk12, hk32]
  · have hm64 : k - 12 < 64 := by omega
    by_cases hk32 : k < 32
    · have h1 : k - 12 < 20 := by omega
      simp [hk12, hk32, hm64, h1]
    · have h1 : ¬(k - 12 < 20) := by omega
      simp [hk12, hk32, hm64, h1]

private theorem mask1_eq_of_even_local (a : Addr) (ha : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases k with
  | zero =>
    have hz : a.getLsbD 0 = false := by
      change Nat.testBit a.toNat 0 = false; rw [Nat.testBit_zero]; simp [ha]
    rw [hz]; rfl
  | succ k' =>
    have h1 : (1 : Addr).getLsbD (k' + 1) = false := by
      change Nat.testBit (1 : Addr).toNat (k' + 1) = false
      rw [show (1 : Addr).toNat = 1 from rfl, Nat.testBit_succ]; simp
    rw [h1]; simp

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', this]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact hb (j + 1) (by omega)

private theorem caller_codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hWin : RAMWindow base fetchTextBytes)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (off len : Nat) (hlen : off + len ≤ fetchTextBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) len = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlt : off + j < 50 := by unfold fetchTextBytes at hlen; omega
  rcases (by omega : off + j < 48 ∨ off + j = 48 ∨ off + j = 49) with h48 | h48 | h49
  · apply hImgRead
    unfold Within
    have hsum : base.toNat + (off + j) < 2 ^ 64 := by unfold RAMWindow fetchTextBytes at hWin; omega
    have hmod1 : (off + j) % 2 ^ 64 = off + j := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmod1, Nat.mod_eq_of_lt hsum]
    omega
  · rw [h48]; exact hPad48
  · rw [h49]; exact hPad49

private theorem c_codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hWin : RAMWindow base 116)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (off len : Nat) (hlen : off + len ≤ 116) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) len = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlt : off + j < 116 := by omega
  rcases (by omega : off + j < 114 ∨ off + j = 114 ∨ off + j = 115) with h114 | h114 | h115
  · apply hImgRead
    unfold Within
    have hsum : base.toNat + (off + j) < 2 ^ 64 := by unfold RAMWindow at hWin; omega
    have hmod1 : (off + j) % 2 ^ 64 = off + j := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmod1, Nat.mod_eq_of_lt hsum]
    omega
  · rw [h114]; exact hPad114
  · rw [h115]; exact hPad115

private theorem pc_mod2_at {n : Nat} (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base n) (off : Nat) (hoff : off < n) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  unfold RAMWindow at hWin
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hmod1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmod1, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_add_off {n : Nat} {s : CPU} {base : Addr} (_hWin : RAMWindow base n)
    {off k : Nat} (_hk : off + k ≤ n) (hpc : s.pc = base + BitVec.ofNat 64 off) :
    s.pc + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem readValue_code_2 (s : CPU) (base : Addr) (n : Nat) (bFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ n)
    (hmem : ∀ i < n, s.mem (base + BitVec.ofNat 64 i) = bFn i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 = (bFn (off + 1)).append (bFn off) := by
  rw [readValue_two, read16Mem]
  have h0 := hmem off (by omega)
  have h1 := hmem (off + 1) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, h0, h1]

private theorem readValue_code_4 (s : CPU) (base : Addr) (n : Nat) (bFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 4 ≤ n)
    (hmem : ∀ i < n, s.mem (base + BitVec.ofNat 64 i) = bFn i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      (((bFn (off + 3)).append (bFn (off + 2))).append (bFn (off + 1))).append (bFn off) := by
  rw [readValue_four, read32Mem]
  have h0 := hmem off (by omega)
  have h1 := hmem (off + 1) (by omega)
  have h2 := hmem (off + 2) (by omega)
  have h3 := hmem (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧
    BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem dataBytes_append (e : Env) (write : Bool) (xs ys : List Event) :
    Contract.dataBytes e write (xs ++ ys) =
      Contract.dataBytes e write xs ++ Contract.dataBytes e write ys := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

private theorem within_stack48 {e : Env} (hBound : e.bound = 48)
    (hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 8 ≤ 48) (j : Nat) (hj : j < 8) :
    stack e ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
  have hsp : (e.cpu.reg 2#5).toNat ≥ 48 := by omega
  have hsub : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by show (48 : BitVec 64).toNat ≤ (e.cpu.reg 2#5).toNat; simp [hsp])]
    rfl
  have hsum : (e.cpu.reg 2#5).toNat - 48 + (off + j) < 2 ^ 64 := by omega
  have hmod1 : (off + j) % 2 ^ 64 = off + j := Nat.mod_eq_of_lt (by omega)
  have hnat : ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat =
      (e.cpu.reg 2#5).toNat - 48 + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
      hmod1, Nat.mod_eq_of_lt hsum]; omega
  change (e.cpu.reg 2#5).toNat - e.bound ≤ _ ∧ _ < (e.cpu.reg 2#5).toNat
  rw [hBound, hnat]
  omega

private theorem bv_sub_stack48 (sp : Addr) (hRam : 0x80000000 + 48 ≤ sp.toNat ∧ sp.toNat ≤ 0x100000000)
    (hAl : sp.toNat % 16 = 0) :
    (sp - 48#64).toNat = sp.toNat - 48 ∧ (sp - 48#64).toNat % 16 = 0 ∧
      0x80000000 ≤ (sp - 48#64).toNat ∧ (sp - 48#64).toNat ≤ 0x100000000 := by
  have hle : (48#64 : Addr) ≤ sp := by show 48 ≤ sp.toNat; omega
  have hsub : (sp - 48#64).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le hle]; rfl
  refine ⟨hsub, by omega, by omega, by omega⟩

private theorem ramWindow_stack_slot {e : Env} (_hBound : e.bound = 48)
    (hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0) (off : Nat) (hoff : off + 8 ≤ 48) (hoff8 : off % 8 = 0) :
    RAMWindow (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 ∧
      (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨hsub, _, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl
  have hsum : (e.cpu.reg 2#5).toNat - 48 + off < 2 ^ 64 := by omega
  have hmod1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  have hnat : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 48 + off := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, hmod1, Nat.mod_eq_of_lt hsum]
  refine ⟨?_, ?_⟩
  · unfold RAMWindow; rw [hnat]; omega
  · rw [hnat]; omega

private theorem canReadSpan_stack_slot {e : Env} (hBound : e.bound = 48)
    (hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hPerm : ∀ p, stack e p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (off : Nat) (hoff : off + 8 ≤ 48) :
    canReadSpan e.canRead (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 = true := by
  apply canReadSpan_of
  intro j hj
  exact (hPerm _ (within_stack48 hBound hRam off hoff j hj)).1

private theorem store64Mem_outside_stack {e : Env} (hBound : e.bound = 48)
    (hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (mem : Lantern.Reference.Memory) (off : Nat) (hoff : off + 8 ≤ 48) (val : BitVec 64)
    (q : Addr) (hq : ¬stack e q) :
    store64Mem mem (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) val q = mem q := by
  have hsp : (e.cpu.reg 2#5).toNat ≥ 48 := by omega
  have hsub : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by show (48 : BitVec 64).toNat ≤ (e.cpu.reg 2#5).toNat; simp [hsp])]; rfl
  have hsum : (e.cpu.reg 2#5).toNat - 48 + off < 2 ^ 64 := by omega
  have hmod1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  have hbase : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 48 + off := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, hmod1, Nat.mod_eq_of_lt hsum]
  have ha_eq : addr (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat =
      e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq; simp [addr, Lantern.Reference.addr]
  rw [← ha_eq]
  apply store64Mem_outside
  · unfold Fits; rw [hbase]; omega
  · intro hw
    apply hq
    unfold Within at hw
    rw [hbase] at hw
    change (e.cpu.reg 2#5).toNat - e.bound ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat
    rw [hBound]; omega

private theorem read64Mem_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Addr}
    (h : ∀ j < 8, m₁ (a + BitVec.ofNat 64 j) = m₂ (a + BitVec.ofNat 64 j)) :
    read64Mem m₁ a = read64Mem m₂ a := by
  unfold read64Mem
  have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem read64Mem_store64Mem_eq (mem : Lantern.Reference.Memory) (a : Addr)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (val : BitVec 64) :
    read64Mem (store64Mem mem a val) a = val := by
  have hfit : Fits a.toNat 8 := ha
  have ha_eq : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have h := read64Mem_eq_ofNat_u64At (store64Mem mem (addr a.toNat) val) a.toNat hfit
  rw [u64At_store64Mem mem a.toNat val hfit, BitVec.ofNat_toNat] at h
  simpa [ha_eq] using h

private theorem store64Mem_disjoint (mem : Lantern.Reference.Memory) (a b : Addr)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hdisj : b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) (val : BitVec 64) :
    read64Mem (store64Mem mem a val) b = read64Mem mem b := by
  apply read64Mem_congr
  intro j hj
  have ha_eq : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr, Lantern.Reference.addr]
  rw [← ha_eq]
  apply store64Mem_outside mem a.toNat val ha
  intro hw
  unfold Within at hw
  have hmod1 : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  have hb' : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmod1, Nat.mod_eq_of_lt (by omega)]
  rw [hb'] at hw
  omega

/-! ## Caller Instruction Decodes and Step Lemmas -/

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  unfold auipcWord
  have h1 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hi20.toNat < 2 ^ 32)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (hi20.toNat * 4096) ||| 0x97 = hi20.toNat * 4096 + 0x97 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    have hmul : hi20.toNat * 4096 = hi20.toNat <<< 12 := (Nat.shiftLeft_eq _ 12).symm
    rw [hmul, Nat.shiftLeft_add_eq_or_of_lt (by decide : 0x97 < 2 ^ 12), Nat.testBit_or]
  rw [BitVec.toNat_or, h1, show (0x97#32 : BitVec 32).toNat = 0x97 from rfl, h2]

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  unfold jalrWord
  have h1 : (lo12.signExtend 32 <<< 20).toNat = lo12.toNat * 1048576 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hse0 : BitVec.setWidth 12 (lo12.signExtend 32) = lo12 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h32 : i < 32 := by omega
      simp [hi, h32, BitVec.getElem_signExtend]
    have hse : (lo12.signExtend 32).toNat % 2 ^ 12 = lo12.toNat := by
      simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hse0
    have heq : (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32 = lo12.toNat * 1048576 := by
      have : (lo12.signExtend 32).toNat = ((lo12.signExtend 32).toNat / 2 ^ 12) * 2 ^ 12 + lo12.toNat := by omega
      rw [this, Nat.add_mul, Nat.mul_assoc, show 2 ^ 12 * 2 ^ 20 = 2 ^ 32 by decide,
        Nat.mul_comm _ (2 ^ 32), Nat.mul_add_mod_self_left]
      have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
    exact heq
  have h2 : (lo12.toNat * 1048576) ||| 0x80e7 = lo12.toNat * 1048576 + 0x80e7 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    have hmul : lo12.toNat * 1048576 = lo12.toNat <<< 20 := (Nat.shiftLeft_eq _ 20).symm
    rw [hmul, Nat.shiftLeft_add_eq_or_of_lt (by decide : 0x80e7 < 2 ^ 20), Nat.testBit_or]
  rw [BitVec.toNat_or, h1, show (0x80e7#32 : BitVec 32).toNat = 0x80e7 from rfl, h2]

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x97 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo = hi20.toNat * 2 ^ (12 - lo) + (0x97 >>> lo) := by
    have hpow : (4096 : Nat) = 2 ^ (12 - lo) * 2 ^ lo := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, ← Nat.mul_assoc, Nat.shiftRight_eq_div_pow, Nat.add_comm (hi20.toNat * 2 ^ (12 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (12 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by rw [Nat.mul_left_comm]]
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
    have hpow : (1048576 : Nat) = 2 ^ (20 - lo) * 2 ^ lo := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, ← Nat.mul_assoc, Nat.shiftRight_eq_div_pow, Nat.add_comm (lo12.toNat * 2 ^ (20 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (20 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by rw [Nat.mul_left_comm]]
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
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]; omega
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
  have h0 : 0x00033 % 2 ^ (19 - 0 + 1) % 4096 = 0x33 := by decide
  have h1 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]; omega
  rw [h0, h1] at h; omega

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

private theorem dec00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7179#16).run m = .ok inst00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem decSdsp (w : BitVec 16) (imm : BitVec 6) (rs2 : Reg) (m : SailMachine) (b : ScalarBoard m)
    (h : w = 0xf006#16 ∧ imm = 4#6 ∧ rs2 = 1#5 ∨
         w = 0xe02a#16 ∧ imm = 0#6 ∧ rs2 = 10#5 ∨
         w = 0xe42e#16 ∧ imm = 1#6 ∧ rs2 = 11#5 ∨
         w = 0xe832#16 ∧ imm = 2#6 ∧ rs2 = 12#5) :
    (ext_decode_compressed w).run m = .ok (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) m := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x86b2#16).run m = .ok inst0a m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem decLi12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4601#16).run m = .ok instLi12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem decAuipc (m : SailMachine) (b : ScalarBoard m) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run m = .ok (instAuipc hi20) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off m b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem decJalr (m : SailMachine) (b : ScalarBoard m) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run m = .ok (instJalr lo12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off m b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem dec16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe911#16).run m = .ok inst16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem decLdsp (w : BitVec 16) (imm : BitVec 6) (rd : Reg) (m : SailMachine) (b : ScalarBoard m)
    (h : w = 0x6502#16 ∧ imm = 0#6 ∧ rd = 10#5 ∨
         w = 0x65a2#16 ∧ imm = 1#6 ∧ rd = 11#5 ∨
         w = 0x66c2#16 ∧ imm = 2#6 ∧ rd = 13#5 ∨
         w = 0x7082#16 ∧ imm = 4#6 ∧ rd = 1#5) :
    (ext_decode_compressed w).run m = .ok (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) m := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
      show zreg = .Regidx 0#5 from rfl,
      show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x15fd#16).run m = .ok inst1c m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6145#16).run m = .ok inst2c m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem decJr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok instJr m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem caller_fetch_common {canRead : Addr → Nat → Bool}
    (s : CPU) (base : Addr) (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoff : off + 4 ≤ fetchTextBytes)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    s.pc.toNat % 2 = 0 ∧
      RAMWindow s.pc 2 ∧
      RAMWindow s.pc 4 ∧
      canReadSpan canRead s.pc 2 = true ∧
      canReadSpan canRead s.pc 4 = true ∧
      canReadSpan canRead (s.pc + 2#64) 2 = true := by
  refine ⟨by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced off (by omega) heven,
    by rw [hPc]; exact hPlaced.offset (k := off) (size := 2) (by omega),
    by rw [hPc]; exact hPlaced.offset (k := off) (size := 4) (by omega),
    by rw [hPc]; exact caller_codeSpan_ok hPlaced hImgRead hPad48 hPad49 off 2 (by omega),
    by rw [hPc]; exact caller_codeSpan_ok hPlaced hImgRead hPad48 hPad49 off 4 (by omega),
    by rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
       exact caller_codeSpan_ok hPlaced hImgRead hPad48 hPad49 (off + 2) 2 (by omega)⟩

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (orig : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported orig).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes orig).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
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

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some inst00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst00) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 0 (by decide) (by decide) hPc
  have hw16 : readValue s.mem s.pc 2 = 0x7179#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) 0 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst00).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sp, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0xfd0#12 2#5 2#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst00 exp 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x7179#16 hw16 (by decide) inst00 (dec00 m hBoard) hret, hb', hag'⟩

private theorem step_sdsp_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (hoff48 : off + 2 ≤ 48) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw : BitVec 16) (hrv : (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) = hw)
    (src : Reg) (imm6 : BitVec 6) (imm12 : BitVec 12) (himmEq : imm12.signExtend 64 = BitVec.ofNat 64 (8 * imm6.toNat))
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SDSP (imm6, .Regidx src))) m)
    (hrvc : isRVC hw = true)
    (hexpand : (executeSupported (.Make_instruction_C (.C_SDSP (imm6, .Regidx src)))).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWin : RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) 8)
    (hAlign : (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)).toNat % 8 = 0)
    (hcpu : cpuStep s (.Make_instruction_C (.C_SDSP (imm6, .Regidx src))) =
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) (s.reg src) }) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_SDSP (imm6, .Regidx src)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (.Make_instruction_C (.C_SDSP (imm6, .Regidx src)))) := by
  let inst := instruction.Make_instruction_C (.C_SDSP (imm6, .Regidx src))
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 off heven hoff hPc
  have hw16 : readValue s.mem s.pc 2 = hw := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) off hoff48 hCode, hrv]
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 imm12 (himmEq ▸ hWin) (himmEq ▸ hAlign) hexpand
  have hag'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hcpu]
    refine ⟨⟨hag'.regs.pc, hag'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hag'.ram p hp]; dsimp only [store64Mem]; rw [himmEq]
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    hw hw16 hrvc inst hdec hret, hb', hag''⟩

private theorem step_0a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0xa) :
    ∃ m', stepScalar.run m = .ok (some inst0a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst0a) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 0xa (by decide) (by decide) hPc
  have hw16 : readValue s.mem s.pc 2 = 0x86b2#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) 0xa (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 0#5, .Regidx 13#5, .ADD))
  have hexpand : (executeSupported inst0a).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
  have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 12#5 0#5 13#5 .ADD
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 13#5 (s.reg 12#5)) := by
    have hz : s.reg 0#5 = 0#64 := rfl
    have hadd : s.reg 0#5 + s.reg 12#5 = s.reg 12#5 := by rw [hz]; exact BitVec.zero_add _
    dsimp only [exp] at hexec ⊢; rwa [hadd] at hexec
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst0a exp 13#5 (s.reg 12#5) hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x86b2#16 hw16 (by decide) inst0a (dec0a m hBoard) hret, hb', hag'⟩

private theorem step_li12_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off = 0xc ∨ off = 0x1e) (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some instLi12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s instLi12) := by
  have hev : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hoff4 : off + 4 ≤ fetchTextBytes := by rcases hoff with rfl | rfl <;> decide
  have hoff48 : off + 2 ≤ 48 := by rcases hoff with rfl | rfl <;> decide
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 off hev hoff4 hPc
  have hw16 : readValue s.mem s.pc 2 = 0x4601#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) off hoff48 hCode]
    rcases hoff with rfl | rfl <;> (simp [linkedByte]; decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 12#5, .ADDI))
  have hexpand : (executeSupported instLi12).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 12#5 .ADDI
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 12#5 0#64) := by
    have hz0 : s.reg 0#5 = 0#64 := rfl
    have hz1 : zreg = .Regidx 0#5 := rfl
    dsimp only [exp]; rw [hz1]; rw [hz0] at hexec; exact hexec
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hAgree hBoard 2 instLi12 exp 12#5 0#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x4601#16 hw16 (by decide) instLi12 (decLi12 m hBoard) hret, hb', hag'⟩

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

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
  have hregsNT : RegistersAgree (setNextPC next target) s :=
    hregsNext.next target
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
  · have hcm : ({ cpuPut s d link with pc := target } : CPU).mem = s.mem := by
      change (cpuPut s d link).mem = s.mem; exact cpuPut_mem s d link
    rw [hcm]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]
      simp only [setPC, setNextPC, writeGpr]
      split <;> rfl
    exact agree.ram.of_mem_eq hmem

private theorem step_auipc_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (_hi1 : BitVec 20) (_lo1 : BitVec 12) (_hi2 : BitVec 20) (_lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hi : BitVec 20)
    (hw32 : readValue s.mem s.pc 4 = auipcWord hi)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false) :
    ∃ m', stepScalar.run m = .ok (some (instAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (instAuipc hi)) := by
  obtain ⟨hm2, _, hW4, hS2, hS4, hS2b⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 off heven hoff hPc
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hAgree hBoard 4 (instAuipc hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hW4 (fun _ => hS4) (fun _ => hS2) (fun _ => hS2b)
    (auipcWord hi) hw32 hnrvc (instAuipc hi) (decAuipc m hBoard hi) hret, hb', hag'⟩

private theorem step_jalr_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (_hi1 : BitVec 20) (_lo1 : BitVec 12) (_hi2 : BitVec 20) (_lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (lo : BitVec 12)
    (hw32 : readValue s.mem s.pc 4 = jalrWord lo)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (instJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (instJalr lo)) := by
  obtain ⟨hm2, _, hW4, hS2, hS4, hS2b⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 off heven hoff hPc
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s hAgree hBoard 4 lo 1#5 1#5 hTargetMod
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo.signExtend 64 := sail_update_even _ hTargetMod
  have hag'' : StateAgrees canRead m' (cpuStep s (instJalr lo)) := by
    change StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := _ }
    rw [hMask]; exact hag'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hW4 (fun _ => hS4) (fun _ => hS2) (fun _ => hS2b)
    (jalrWord lo) hw32 hnrvc (instJalr lo) (decJalr m hBoard lo) hret, hb', hag''⟩

private theorem step_16 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0x16) :
    ∃ m', stepScalar.run m = .ok (some inst16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst16) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 0x16 (by decide) (by decide) hPc
  have hw16 : readValue s.mem s.pc 2 = 0xe911#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) 0x16 (by decide) hCode]; simp [linkedByte]
  let exp : instruction := .Make_instruction_B (.BTYPE (20#13, .Regidx 0#5, .Regidx 10#5, .BNE))
  have hexpand : (executeSupported inst16).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]
    simp [creg2reg_idx, zreg, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have himm : (20#13 : BitVec 13).signExtend 64 = 20#64 := by decide
  have himm2 : ((20#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hbd := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrg := hAgree.regs.next (cpuAdvance s 2).pc
  have hex0 := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 10#5 0#5 20#13 himm2 hm2
  have hz : s.reg 0#5 = 0#64 := rfl
  rw [hz, himm] at hex0
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch_expanded m s hAgree hBoard 2 inst16 exp
    (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 20#64) hexpand (by simpa only [decide_eq_true_eq] using hex0)
  refine ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0xe911#16 hw16 (by decide) inst16 (dec16 m hBoard) hret, hb', ?_⟩
  by_cases hc : s.reg 10#5 ≠ 0#64
  · simpa [cpuStep, hc, cpuAdvance] using hag'
  · simpa [cpuStep, hc, cpuAdvance] using hag'

private theorem step_ldsp_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (hoff48 : off + 2 ≤ 48) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw : BitVec 16) (hrv : (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) = hw)
    (rd : Reg) (imm6 : BitVec 6) (imm12 : BitVec 12) (himmEq : imm12.signExtend 64 = BitVec.ofNat 64 (8 * imm6.toNat))
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) m)
    (hrvc : isRVC hw = true)
    (hexpand : (executeSupported (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd)))).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWin : RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) 8)
    (hAlign : (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)).toNat % 8 = 0)
    (hSpan : canReadSpan canRead (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) 8 = true)
    (hcpu : cpuStep s (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)))) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd)))) := by
  let inst := instruction.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 off heven hoff hPc
  have hw16 : readValue s.mem s.pc 2 = hw := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) off hoff48 hCode, hrv]
  have hbd := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrm := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s 2#5 rd imm12
    hbd (hAgree.regs.next _) hrm (himmEq ▸ hWin) (himmEq ▸ hAlign) (himmEq ▸ hSpan)
  have hmem0 : s.mem = fun p => s.mem p := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hAgree hBoard 2 inst _ rd
    (read64Mem s.mem (s.reg 2#5 + imm12.signExtend 64)) hexpand hexec
  have hag'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hcpu, ← himmEq]; exact hag'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    hw hw16 hrvc inst hdec hret, hb', hag''⟩

private theorem step_1c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0x1c) :
    ∃ m', stepScalar.run m = .ok (some inst1c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst1c) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 0x1c (by decide) (by decide) hPc
  have hw16 : readValue s.mem s.pc 2 = 0x15fd#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) 0x1c (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 11#5, .Regidx 11#5, .ADDI))
  have hexpand : (executeSupported inst1c).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0xfff#12 11#5 11#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst1c exp 11#5 (s.reg 11#5 + (0xfff#12 : BitVec 12).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x15fd#16 hw16 (by decide) inst1c (dec1c m hBoard) hret, hb', hag'⟩

private theorem step_2c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0x2c) :
    ∃ m', stepScalar.run m = .ok (some inst2c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst2c) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 0x2c (by decide) (by decide) hPc
  have hw16 : readValue s.mem s.pc 2 = 0x6145#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) 0x2c (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst2c).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sp, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0x030#12 2#5 2#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst2c exp 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x6145#16 hw16 (by decide) inst2c (dec2c m hBoard) hret, hb', hag'⟩

private theorem step_2e_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPad48 : canRead (base + 48#64) 1 = true) (hPad49 : canRead (base + 49#64) 1 = true)
    (hCode : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0x2e)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some instJr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s instJr) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hBase4 hImgRead hPad48 hPad49 0x2e (by decide) (by decide) hPc
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, readValue_code_2 s base 48 (linkedByte hi1 lo1 hi2 lo2) 0x2e (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported instJr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
    simp [executeSupported, executeScalar, exp, zeros, hz]
  have hbd := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrg := hAgree.regs.next (cpuAdvance s 2).pc
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
    (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 instJr exp (s.reg 1#5) hexpand hexec
  have hag'' : StateAgrees canRead m' (cpuStep s instJr) := by
    change StateAgrees canRead m' { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
    rw [mask1_eq_of_even_local _ hra]; exact hag'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x8082#16 hw16 (by decide) instJr (decJr m hBoard) hret, hb', hag''⟩

/-! ## Callee Instruction Decodes & Step Lemmas (`lantern_is_within_slot_range`, 114B) -/

private theorem c_dec_ld_field (w : BitVec 32) (imm : BitVec 12) (m : SailMachine) (b : ScalarBoard m)
    (hw : w = 0x1a053803#32 ∧ imm = 416#12 ∨ w = 0x01053803#32 ∧ imm = 16#12 ∨ w = 0x28053803#32 ∧ imm = 640#12) :
    (ext_decode w).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8))) m := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_mulhu_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0305b8b3#32).run m = .ok i_mulhu_11 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0305b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_mul_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03058733#32).run m = .ok i_mul_11 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03058733#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_bne (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00089763#32).run m = .ok i_bne m := by
  unfold ext_decode encdec_backwards i_bne
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c_dec_c_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9742#16).run m = .ok i_c_add m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_c_add
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_bgeu_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01077363#32).run m = .ok i_bgeu_14 m := by
  unfold ext_decode encdec_backwards i_bgeu_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c_dec_cli_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x577d#16).run m = .ok i_cli_14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_add_15_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010687b3#32).run m = .ok i_add_15_13 m := by
  unfold ext_decode encdec_backwards i_add_15_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_bgeu_15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0107f363#32).run m = .ok i_bgeu_15 m := by
  unfold ext_decode encdec_backwards i_bgeu_15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c_dec_cli_15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x57fd#16).run m = .ok i_cli_15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_bltu_15_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04e7e263#32).run m = .ok i_bltu_15_14 m := by
  unfold ext_decode encdec_backwards i_bltu_15_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_add_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c582b3#32).run m = .ok i_add_5 m := by
  unfold ext_decode encdec_backwards i_add_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_bltu_5_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02b2ec63#32).run m = .ok i_bltu_5_11 m := by
  unfold ext_decode encdec_backwards i_bltu_5_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c_dec_c_addi_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0285#16).run m = .ok i_c_addi_5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_c_addi_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_beq_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02028963#32).run m = .ok i_beq_5 m := by
  unfold ext_decode encdec_backwards i_beq_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_mulhu_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0302b8b3#32).run m = .ok i_mulhu_5 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0302b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_mul_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03028733#32).run m = .ok i_mul_5 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03028733#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_add_15_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010707b3#32).run m = .ok i_add_15_14 m := by
  unfold ext_decode encdec_backwards i_add_15_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_bltu_15_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d7e463#32).run m = .ok i_bltu_15_13 m := by
  unfold ext_decode encdec_backwards i_bltu_15_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c_dec_cli_10_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok i_cli_10_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_10_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem c_dec_cli_10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i_cli_10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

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
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast x.isLt)
  · simp only [h, ↓reduceIte]
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    have hnn : (0 : Int) ≤ (x.toNat : Int) := Int.natCast_nonneg _
    have h2 : (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) = (x.toNat : Int) + (-1 : Int) * (2 ^ 64 : Int) := by omega
    rw [h2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hnn (by exact_mod_cast hlt)]

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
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
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem exec_MUL_run (m : SailMachine) (s : CPU)
    (regs : RegistersAgree m s) (rs2 rs1 rd : Reg) (mop : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, mop)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) mop.signed_rs1 mop.signed_rs2 (s.reg rs1) (s.reg rs2) mop.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) mop).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s regs, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem c_step_ld_field {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : cWord off = w) (hrvc : isRVC (cHalf off) = false)
    (imm : BitVec 12) (himm : imm.signExtend 64 = BitVec.ofNat 64 imm.toNat)
    (hw_case : w = 0x1a053803#32 ∧ imm = 416#12 ∨ w = 0x01053803#32 ∧ imm = 16#12 ∨ w = 0x28053803#32 ∧ imm = 640#12)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hAddrWin : RAMWindow (s.reg 10#5 + BitVec.ofNat 64 imm.toNat) 8)
    (hAddrAl : (s.reg 10#5 + BitVec.ofNat 64 imm.toNat).toNat % 8 = 0)
    (hAddrSpan : canReadSpan canRead (s.reg 10#5 + BitVec.ofNat 64 imm.toNat) 8 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let inst := instruction.Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have hdec := c_dec_ld_field w imm m hboard hw_case
  have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s 10#5 16#5 imm
    hbd (hagree.regs.next (cpuAdvance s 4).pc) hrm (himm ▸ hAddrWin) (himm ▸ hAddrAl) (himm ▸ hAddrSpan)
  have hret := retire_gpr m s hagree hboard 4 inst 16#5
    (read64Mem s.mem (s.reg 10#5 + imm.signExtend 64)) (by simpa [inst] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    w hread4 hnotrvc inst hdec hm', hb', ?_⟩
  rcases hw_case with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hag'

private theorem c_step_mulhu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : cWord off = w) (hrvc : isRVC (cHalf off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64))) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst 17#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 rs1 17#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      rw [hinst]; simpa [mult_unsigned_high] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem c_step_mul {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : cWord off = w) (hrvc : isRVC (cHalf off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx rs1, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64))) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst 14#5
    (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 rs1 14#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      rw [hinst]; simpa [mult_signed_low] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem c_step_bne {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (hw : cWord off = 0x00089763#32) (hrvc : isRVC (cHalf off) = false)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_bne) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_bne) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = 0x00089763#32 := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have hdec := c_dec_bne m hboard
  have himm : ((14#13 : BitVec 13).signExtend 64) = 14#64 := by decide
  have himm2 : ((14#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_bne
    (decide (s.reg 17#5 ≠ s.reg 0#5)) (s.pc + 14#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 17#5 0#5 14#13 himm2 hpc_m2
      simpa [i_bne, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00089763#32 hread4 hnotrvc i_bne hdec hm', hb', ?_⟩
  by_cases hc : s.reg 17#5 ≠ s.reg 0#5
  · simpa [cpuStep, hc, cpuAdvance] using hag'
  · simpa [cpuStep, hc, cpuAdvance] using hag'

private theorem c_step_c_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0) (hw16 : cHalf off = 0x9742#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i_c_add) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_c_add) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x9742#16 := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hw16
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 14#5, .Regidx 14#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_c_add exp 14#5 (s.reg 14#5 + s.reg 16#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 16#5 14#5 14#5 .ADD
    simpa [exp] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x9742#16 hread2 c_rvc_14 i_c_add (c_dec_c_add m hboard) hm', hb', hag'⟩

private theorem c_step_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : cWord off = w) (hrvc : isRVC (cHalf off) = false)
    (rs1 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx rs1, .BGEU)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (if (s.reg 16#5).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have himm : ((6#13 : BitVec 13).signExtend 64) = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 inst
    (decide ((s.reg 16#5).toNat ≤ (s.reg rs1).toNat)) (s.pc + 6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd rs1 16#5 6#13 himm2 hpc_m2
      rw [hinst]; simpa [himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', ?_⟩
  by_cases hc : (s.reg 16#5).toNat ≤ (s.reg rs1).toNat
  · simpa [hc, cpuAdvance] using hag'
  · simpa [hc, cpuAdvance] using hag'

private theorem c_step_cli_neg1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : cHalf off = hw16) (hrvc : isRVC hw16 = true)
    (rd : Reg) (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LI (63#6, .Regidx rd)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (BitVec.ofNat 64 (2 ^ 64 - 1))) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hlh
  let exp : instruction := .Make_instruction_I (.ITYPE (4095#12, zreg, .Regidx rd, .ADDI))
  have himm : (63#6 : BitVec 6).signExtend 12 = 4095#12 := by decide
  have hmax : (4095#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  have hret := retire_gpr_expanded m s hagree hboard 2 inst exp rd (BitVec.ofNat 64 (2 ^ 64 - 1))
    (by rw [hinst]; simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend, himm])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 4095#12 0#5 rd .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, hmax] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4 hw16 hread2 hrvc inst hdec hm', hb', hag'⟩

private theorem c_step_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : cWord off = w) (hrvc : isRVC (cHalf off) = false)
    (rs2 rs1 rd : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have hret := retire_gpr m s hagree hboard 4 inst rd (s.reg rs1 + s.reg rs2) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg rs2 rs1 rd .ADD
    rw [hinst]; exact hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem c_step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 114) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : cWord off = w) (hrvc : isRVC (cHalf off) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (imm64 : Addr)
    (himm : imm.signExtend 64 = imm64) (himm2 : imm64.toNat % 2 = 0)
    (inst : instruction) (hinst : inst = .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm64 } else cpuAdvance s 4) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, readValue_code_4 s base 114 cByte off (by omega) hMem]; exact hw
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hrvc
  have himm2' : (imm.signExtend 64).toNat % 2 = 0 := himm ▸ himm2
  have hret := retire_branch m s hagree hboard 4 inst
    (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hal_tgt : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1 := by
        apply access0_of_mod2_local
        rw [BitVec.toNat_add]
        have hpc_lt : s.pc.toNat < 2 ^ 64 := s.pc.isLt
        have himm_lt : (imm.signExtend 64).toNat < 2 ^ 64 := (imm.signExtend 64).isLt
        omega
      have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd.bare imm rs2 rs1 hal_tgt
      rw [hinst]; simpa only [decide_eq_true_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', ?_⟩
  rw [himm] at hag'
  by_cases hc : (s.reg rs1).toNat < (s.reg rs2).toNat
  · simpa [hc, cpuAdvance] using hag'
  · simpa [hc, cpuAdvance] using hag'

private theorem c_step_c_addi_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some i_c_addi_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_c_addi_5) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase 0x36 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwinBase.offset (k := 0x36) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwinBase.offset (k := 0x36) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 0x36 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 0x36 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x0285#16 := by
    rw [hpc, readValue_code_2 s base 114 cByte 0x36 (by decide) hMem]; exact ch_36
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 5#5, .Regidx 5#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_c_addi_5 exp 5#5 (s.reg 5#5 + 1#64)
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 1#12 5#5 5#5 .ADDI
      simpa [exp] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x0285#16 hread2 c_rvc_36 i_c_addi_5 (c_dec_c_addi_5 m hboard) hm', hb', hag'⟩

private theorem c_step_beq_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x38) :
    ∃ m', stepScalar.run m = .ok (some i_beq_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_beq_5) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase 0x38 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwinBase.offset (k := 0x38) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 0x38 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 0x38 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 0x3a 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02028963#32 := by
    rw [hpc, readValue_code_4 s base 114 cByte 0x38 (by decide) hMem]; exact cw_38
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 114 cByte 0x38 (by decide) hMem]; exact c_not_rvc_38
  have himm : ((50#13 : BitVec 13).signExtend 64) = 50#64 := by decide
  have himm2 : ((50#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_beq_5 (decide (s.reg 5#5 = s.reg 0#5)) (s.pc + 50#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 5#5 0#5 50#13 himm2 hpc_m2
    simpa [i_beq_5, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02028963#32 hread4 hnotrvc i_beq_5 (c_dec_beq_5 m hboard) hm', hb', ?_⟩
  by_cases hc : s.reg 5#5 = s.reg 0#5
  · simpa [cpuStep, hc, cpuAdvance] using hag'
  · simpa [cpuStep, hc, cpuAdvance] using hag'

private theorem c_step_cli_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : cHalf off = hw16) (hrvc : isRVC hw16 = true)
    (imm6 : BitVec 6) (imm12 : BitVec 12) (v : Addr)
    (himm_eq : imm6.signExtend 12 = imm12) (hv : imm12.signExtend 64 = v)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 10#5 v) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hlh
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

private theorem c_step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 116) (heven : off % 2 = 0)
    (hlh : cHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwinBase : RAMWindow base 116) (hBase4 : base.toNat % 4 = 0)
    (hMem : ∀ i < 114, s.mem (base + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within base.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (base + 114#64) 1 = true) (hPad115 : canRead (base + 115#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some instJr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s instJr) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hwinBase off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwinBase.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwinBase.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact c_codeSpan_ok hwinBase hImgRead hPad114 hPad115 off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, readValue_code_2 s base 114 cByte off (by omega) hMem]; exact hlh
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported instJr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    have hz : zreg = .Regidx 0#5 := rfl
    simp [executeSupported, executeScalar, exp, zeros, hz]
  have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrg := hagree.regs.next (cpuAdvance s 2).pc
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
    (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 instJr exp (s.reg 1#5) hexpand hexec
  have hag'' : StateAgrees canRead m' (cpuStep s instJr) := by
    change StateAgrees canRead m' { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
    rw [mask1_eq_of_even_local _ hra]; exact hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 c_rvc_6c instJr (decJr m hboard) hret, hb', hag''⟩

/-! ## Callee Execution Trace & Composition with `lantern_is_within_slot_range.equal` -/

private def cMulSatTrace (a10 sVal dur gen : BitVec 64) : BitVec 64 × Nat × List DataAccess :=
  let a17 := BitVec.ofNat 64 ((sVal.toNat * dur.toNat) / 2 ^ 64)
  let a14 := BitVec.ofNat 64 ((sVal.toNat * dur.toNat) % 2 ^ 64)
  let accDur : DataAccess := ⟨false, a10 + 416#64, 8⟩
  if a17 ≠ 0#64 then
    (BitVec.ofNat 64 (2 ^ 64 - 1), 5, [accDur])
  else
    let accGen : DataAccess := ⟨false, a10 + 16#64, 8⟩
    let sum := a14 + gen
    if gen.toNat ≤ sum.toNat then
      (sum, 7, [accDur, accGen])
    else
      (BitVec.ofNat 64 (2 ^ 64 - 1), 8, [accDur, accGen])

private def cDispAddTrace (a10 baseVal disp : BitVec 64) : BitVec 64 × Nat × List DataAccess :=
  let accDisp : DataAccess := ⟨false, a10 + 640#64, 8⟩
  let sum := baseVal + disp
  if disp.toNat ≤ sum.toNat then
    (sum, 3, [accDisp])
  else
    (BitVec.ofNat 64 (2 ^ 64 - 1), 4, [accDisp])

private def cTraceInfo (a10 a11 a12 a13 dur gen disp : BitVec 64) : Nat × List DataAccess :=
  let m1 := cMulSatTrace a10 a11 dur gen
  let d1 := cDispAddTrace a10 a13 disp
  if d1.1.toNat < m1.1.toNat then
    (m1.2.1 + d1.2.1 + 3, m1.2.2 ++ d1.2.2)
  else
    let t0 := a11 + a12
    if t0.toNat < a11.toNat then
      (m1.2.1 + d1.2.1 + 5, m1.2.2 ++ d1.2.2)
    else
      let t0' := t0 + 1#64
      if t0' = 0#64 then
        (m1.2.1 + d1.2.1 + 7, m1.2.2 ++ d1.2.2)
      else
        let m2 := cMulSatTrace a10 t0' dur gen
        let d2 := cDispAddTrace a10 m2.1 disp
        (m1.2.1 + d1.2.1 + m2.2.1 + d2.2.1 + 8, m1.2.2 ++ d1.2.2 ++ m2.2.2 ++ d2.2.2)

private theorem cMulSatTrace_len_le (a10 sr dur gen : BitVec 64) :
    (cMulSatTrace a10 sr dur gen).2.1 ≤ 8 := by
  unfold cMulSatTrace; dsimp only
  split
  · exact (by decide : 5 ≤ 8)
  · split
    · exact (by decide : 7 ≤ 8)
    · exact (by decide : 8 ≤ 8)

private theorem cDispAddTrace_len_le (a10 baseVal disp : BitVec 64) :
    (cDispAddTrace a10 baseVal disp).2.1 ≤ 4 := by
  unfold cDispAddTrace; dsimp only; split
  · exact (by decide : 3 ≤ 4)
  · exact (by decide : 4 ≤ 4)

private theorem cMulSatTrace_acc_in (a10 sr dur gen : BitVec 64) {x : DataAccess}
    (hx : x ∈ (cMulSatTrace a10 sr dur gen).2.2) :
    x = ⟨false, a10 + 416#64, 8⟩ ∨ x = ⟨false, a10 + 16#64, 8⟩ := by
  unfold cMulSatTrace at hx; dsimp only at hx
  split at hx
  · simp at hx; exact Or.inl hx
  · split at hx <;> (simp at hx; exact hx)

private theorem cDispAddTrace_acc_in (a10 baseVal disp : BitVec 64) {x : DataAccess}
    (hx : x ∈ (cDispAddTrace a10 baseVal disp).2.2) :
    x = ⟨false, a10 + 640#64, 8⟩ := by
  unfold cDispAddTrace at hx
  by_cases h : disp.toNat ≤ (baseVal + disp).toNat
  · simp only [h, ite_true] at hx; exact List.mem_singleton.mp hx
  · simp only [h, ite_false] at hx; exact List.mem_singleton.mp hx

private theorem cTraceInfo_len_le (a10 a11 a12 a13 dur gen disp : BitVec 64) :
    (cTraceInfo a10 a11 a12 a13 dur gen disp).1 ≤ 34 := by
  unfold cTraceInfo; dsimp only
  have hm1 := cMulSatTrace_len_le a10 a11 dur gen
  have hd1 := cDispAddTrace_len_le a10 a13 disp
  have hm2 := cMulSatTrace_len_le a10 (a11 + a12 + 1#64) dur gen
  have hd2 := cDispAddTrace_len_le a10 (cMulSatTrace a10 (a11 + a12 + 1#64) dur gen).1 disp
  by_cases h1 : (cDispAddTrace a10 a13 disp).1.toNat < (cMulSatTrace a10 a11 dur gen).1.toNat
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (a11 + a12).toNat < a11.toNat
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : a11 + a12 + 1#64 = 0#64
      · simp only [h3, ↓reduceIte]; omega
      · simp only [h3, ↓reduceIte]; omega

private theorem cTraceInfo_acc_in (a10 a11 a12 a13 dur gen disp : BitVec 64) {x : DataAccess}
    (hx : x ∈ (cTraceInfo a10 a11 a12 a13 dur gen disp).2) :
    x = ⟨false, a10 + 416#64, 8⟩ ∨ x = ⟨false, a10 + 16#64, 8⟩ ∨ x = ⟨false, a10 + 640#64, 8⟩ := by
  unfold cTraceInfo at hx; dsimp only at hx
  by_cases h1 : (cDispAddTrace a10 a13 disp).1.toNat < (cMulSatTrace a10 a11 dur gen).1.toNat
  · simp only [h1, ↓reduceIte, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases cMulSatTrace_acc_in _ _ _ _ hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (cDispAddTrace_acc_in _ _ _ hx))
  · simp only [h1, ↓reduceIte] at hx
    by_cases h2 : (a11 + a12).toNat < a11.toNat
    · simp only [h2, ↓reduceIte, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases cMulSatTrace_acc_in _ _ _ _ hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (cDispAddTrace_acc_in _ _ _ hx))
    · simp only [h2, ↓reduceIte] at hx
      by_cases h3 : a11 + a12 + 1#64 = 0#64
      · simp only [h3, ↓reduceIte, List.mem_append] at hx
        rcases hx with hx | hx
        · rcases cMulSatTrace_acc_in _ _ _ _ hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (cDispAddTrace_acc_in _ _ _ hx))
      · simp only [h3, ↓reduceIte, List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · rcases cMulSatTrace_acc_in _ _ _ _ hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (cDispAddTrace_acc_in _ _ _ hx))
        · rcases cMulSatTrace_acc_in _ _ _ _ hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (cDispAddTrace_acc_in _ _ _ hx))

private def CBridge (canRead : Addr → Nat → Bool)
    (m0 : SailMachine) (s0 : CPU) (m1 : SailMachine) (s1 : CPU) (evs : List Event) : Prop :=
  (∀ mc fc evsC,
    Lantern.RISCV64.lantern_is_within_slot_range.SailWalk canRead m1 s1 mc fc evsC →
    Lantern.RISCV64.lantern_is_within_slot_range.SailWalk canRead m0 s0 mc fc (evs ++ evsC)) ∧
  (∀ mf f evsD,
    SailDWalk canRead 1 m1 s1 mf f evsD →
    SailDWalk canRead 1 m0 s0 mf f (evs ++ evsD))

private def CRBridge (canRead : Addr → Nat → Bool)
    (m0 : SailMachine) (s0 : CPU) (m_ret : SailMachine) (s_ret : CPU) (evsC : List Event) : Prop :=
  Lantern.RISCV64.lantern_is_within_slot_range.SailWalk canRead m0 s0 m_ret s_ret evsC ∧
  ∀ mf f evsRest,
    SailDWalk canRead 0 m_ret s_ret mf f evsRest →
    SailDWalk canRead 1 m0 s0 mf f (evsC ++ evsRest)

private theorem cBridge_trans {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (h1 : CBridge canRead m0 s0 m1 s1 evs1) (h2 : CBridge canRead m1 s1 m2 s2 evs2) :
    CBridge canRead m0 s0 m2 s2 (evs1 ++ evs2) :=
  ⟨fun mc fc evsC hC => by simpa [List.append_assoc] using h1.1 mc fc (evs2 ++ evsC) (h2.1 mc fc evsC hC),
   fun mf f evsD hD => by simpa [List.append_assoc] using h1.2 mf f (evs2 ++ evsD) (h2.2 mf f evsD hD)⟩

private theorem cBridge_single {canRead : Addr → Nat → Bool}
    {m0 m1 : SailMachine} {s0 s1 : CPU} {i : instruction}
    (hi : i = i_ld_dur ∨ i = i_mulhu_11 ∨ i = i_mul_11 ∨ i = i_bne ∨ i = i_ld_gen ∨
      i = i_c_add ∨ i = i_bgeu_14 ∨ i = i_cli_14 ∨ i = i_ld_disp ∨ i = i_add_15_13 ∨
      i = i_bgeu_15 ∨ i = i_cli_15 ∨ i = i_bltu_15_14 ∨ i = i_add_5 ∨ i = i_bltu_5_11 ∨
      i = i_c_addi_5 ∨ i = i_beq_5 ∨ i = i_mulhu_5 ∨ i = i_mul_5 ∨ i = i_add_15_14 ∨
      i = i_bltu_15_13 ∨ i = i_cli_10_1 ∨ i = i_cli_10_0)
    (hRun : stepScalar.run m0 = .ok (some i) m1) (hCpu : s1 = cpuStep s0 i)
    (hAg : StateAgrees canRead m1 s1) :
    CBridge canRead m0 s0 m1 s1 [mkEvent s0 i] := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨fun _ _ _ hC => GenericSailWalk.step rfl hRun hCpu hAg hC,
      fun _ _ _ hD => SailDWalk.step rfl rfl hRun hCpu hAg hD⟩

private theorem c_step_cons_bridge {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {i : instruction} {evs : List Event}
    (hi : i = i_ld_dur ∨ i = i_mulhu_11 ∨ i = i_mul_11 ∨ i = i_bne ∨ i = i_ld_gen ∨
      i = i_c_add ∨ i = i_bgeu_14 ∨ i = i_cli_14 ∨ i = i_ld_disp ∨ i = i_add_15_13 ∨
      i = i_bgeu_15 ∨ i = i_cli_15 ∨ i = i_bltu_15_14 ∨ i = i_add_5 ∨ i = i_bltu_5_11 ∨
      i = i_c_addi_5 ∨ i = i_beq_5 ∨ i = i_mulhu_5 ∨ i = i_mul_5 ∨ i = i_add_15_14 ∨
      i = i_bltu_15_13 ∨ i = i_cli_10_1 ∨ i = i_cli_10_0)
    (hRun : stepScalar.run m0 = .ok (some i) m1) (hCpu : s1 = cpuStep s0 i)
    (hAg : StateAgrees canRead m1 s1)
    (hRest : CBridge canRead m1 s1 m2 s2 evs) :
    CBridge canRead m0 s0 m2 s2 (mkEvent s0 i :: evs) :=
  cBridge_trans (cBridge_single hi hRun hCpu hAg) hRest

private theorem cRBridge_prepend {canRead : Addr → Nat → Bool}
    {m0 m1 m_ret : SailMachine} {s0 s1 s_ret : CPU} {evsPre evsC : List Event}
    (hBr : CBridge canRead m0 s0 m1 s1 evsPre)
    (hR : CRBridge canRead m1 s1 m_ret s_ret evsC) :
    CRBridge canRead m0 s0 m_ret s_ret (evsPre ++ evsC) :=
  ⟨hBr.1 m_ret s_ret evsC hR.1,
   fun mf f evsRest hRest => by
     simpa [List.append_assoc] using hBr.2 mf f (evsC ++ evsRest) (hR.2 mf f evsRest hRest)⟩

private theorem eval_c_ret {canRead : Addr → Nat → Bool}
    (cBase : Addr) (ret1 : Bool) (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwinBase : RAMWindow cBase 116) (hBase4 : cBase.toNat % 4 = 0)
    (hMem : ∀ i < 114, s0.mem (cBase + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within cBase.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (cBase + 114#64) 1 = true) (hPad115 : canRead (cBase + 115#64) 1 = true)
    (hpc : s0.pc = cBase + BitVec.ofNat 64 (if ret1 then 0x6a else 0x6e))
    (hra : (s0.reg 1#5).toNat % 2 = 0) :
    ∃ m_ret s_ret evsC,
      CRBridge canRead m0 s0 m_ret s_ret evsC ∧
      ScalarBoard m_ret ∧ StateAgrees canRead m_ret s_ret ∧
      s_ret.pc = s0.reg 1#5 ∧
      s_ret.mem = s0.mem ∧
      s_ret.reg 1#5 = s0.reg 1#5 ∧
      s_ret.reg 10#5 = (if ret1 then 1#64 else 0#64) ∧
      (∀ r ∈ lp64dPreservedRegs, s_ret.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      evsC.length = 2 ∧
      evsC.flatMap Event.accesses = [] ∧
      (∀ ev ∈ evsC, ev.sp = s0.reg 2#5 ∧ ev.target = none) := by
  let off := if ret1 then 0x6a else 0x6e
  let instLi := if ret1 then i_cli_10_1 else i_cli_10_0
  have hpc0 : s0.pc = cBase + BitVec.ofNat 64 off := hpc
  have hli_lh : cHalf off = if ret1 then 0x4505#16 else 0x4501#16 := by
    cases ret1 with | false => exact ch_6e | true => exact ch_6a
  have hli_rvc : isRVC (if ret1 then 0x4505#16 else 0x4501#16) = true := by
    cases ret1 with | false => exact c_rvc_6e | true => exact c_rvc_6a
  have hli_imm6 : (if ret1 then 1#6 else 0#6 : BitVec 6).signExtend 12 =
      if ret1 then 1#12 else 0#12 := by cases ret1 <;> decide
  have hli_imm12 : (if ret1 then 1#12 else 0#12 : BitVec 12).signExtend 64 =
      if ret1 then 1#64 else 0#64 := by cases ret1 <;> decide
  have hli_dec : (ext_decode_compressed (if ret1 then 0x4505#16 else 0x4501#16)).run m0 =
      .ok instLi m0 := by
    cases ret1 with
    | false => exact c_dec_cli_10_0 m0 hboard
    | true => exact c_dec_cli_10_1 m0 hboard
  obtain ⟨m1, hm1, hb1, hag1⟩ := c_step_cli_10 m0 s0 cBase off
    (by cases ret1 <;> decide) (by cases ret1 <;> decide)
    _ hli_lh hli_rvc _ _ _ hli_imm6 hli_imm12 instLi (by cases ret1 <;> rfl) hli_dec
    hagree hboard hwinBase hBase4 hMem hImgRead hPad114 hPad115 hpc0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 instLi := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance s0 2) 10#5 (if ret1 then 1#64 else 0#64) := by
    rw [hs1_def]; cases ret1 <;> rfl
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (off + 2) := by
    rw [hs1_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by cases ret1 <;> decide) hpc0
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_cMem : ∀ i < 114, s1.mem (cBase + BitVec.ofNat 64 i) = cByte i := by
    simpa [hs1_mem] using hMem
  have hs1_1 : s1.reg 1#5 = s0.reg 1#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_10 : s1.reg 10#5 = if ret1 then 1#64 else 0#64 := by
    rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs1_eq, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]
  have hjr_lh : cHalf (off + 2) = 0x8082#16 := by
    cases ret1 with
    | false => exact ch_70
    | true => exact ch_6c
  have hs1_ra : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_1]; exact hra
  obtain ⟨m2, hm2, hb2, hag2⟩ := c_step_jr m1 s1 cBase (off + 2)
    (by cases ret1 <;> decide) (by cases ret1 <;> decide) hjr_lh
    hag1 hb1 hwinBase hBase4 hs1_cMem hImgRead hPad114 hPad115 hs1_pc hs1_ra
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 instJr := ⟨_, rfl⟩
  rw [← hs2_def] at hag2
  have hs2_pc : s2.pc = s0.reg 1#5 := by
    rw [hs2_def]; change s1.reg 1#5 &&& ~~~(1 : Addr) = s0.reg 1#5
    rw [hs1_1, mask1_eq_of_even_local _ hra]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def]; exact hs1_mem
  have hs2_1 : s2.reg 1#5 = s0.reg 1#5 := by rw [hs2_def]; exact hs1_1
  have hs2_10 : s2.reg 10#5 = if ret1 then 1#64 else 0#64 := by rw [hs2_def]; exact hs1_10
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_def]; exact hs1_pr r hr
  have hCR1 : CRBridge canRead m1 s1 m2 s2 [mkEvent s1 instJr] := by
    refine ⟨?_, fun mf f evsRest hRest => SailDWalk.ret rfl hm2 hs2_def hag2 hRest⟩
    have hs2_iwsr : s2 = { s1 with pc := s1.reg 1#5 } := by
      rw [hs2_def]; change ({ s1 with pc := s1.reg 1#5 &&& ~~~(1 : Addr) } : CPU) = { s1 with pc := s1.reg 1#5 }
      rw [mask1_eq_of_even_local _ hs1_ra]
    exact GenericSailWalk.last rfl hm2 hs2_iwsr hag2
  have hCR : CRBridge canRead m0 s0 m2 s2 [mkEvent s0 instLi, mkEvent s1 instJr] :=
    cRBridge_prepend (cBridge_single (by cases ret1 <;> simp [instLi]) hm1 hs1_def hag1) hCR1
  refine ⟨m2, s2, [mkEvent s0 instLi, mkEvent s1 instJr], hCR, hb2, hag2,
    hs2_pc, hs2_mem, hs2_1, hs2_10, hs2_pr, rfl, ?_, ?_⟩
  · cases ret1 <;> rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · refine ⟨rfl, ?_⟩; cases ret1 <;> rfl
    · refine ⟨hs1_2, rfl⟩

private theorem eval_c_mulsat {canRead : Addr → Nat → Bool}
    (cBase : Addr) (off : Nat) (hoff : off = 0 ∨ off = 0x3c)
    (sReg : Reg) (hsReg : sReg = if off = 0 then 11#5 else 5#5)
    (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwinBase : RAMWindow cBase 116) (hBase4 : cBase.toNat % 4 = 0)
    (hMem : ∀ i < 114, s0.mem (cBase + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within cBase.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (cBase + 114#64) 1 = true) (hPad115 : canRead (cBase + 115#64) 1 = true)
    (hWinDur : RAMWindow (s0.reg 10#5 + 416#64) 8) (hAlDur : (s0.reg 10#5 + 416#64).toNat % 8 = 0)
    (hSpanDur : canReadSpan canRead (s0.reg 10#5 + 416#64) 8 = true)
    (hWinGen : RAMWindow (s0.reg 10#5 + 16#64) 8) (hAlGen : (s0.reg 10#5 + 16#64).toNat % 8 = 0)
    (hSpanGen : canReadSpan canRead (s0.reg 10#5 + 16#64) 8 = true)
    (hpc : s0.pc = cBase + BitVec.ofNat 64 off) :
    let dur := read64Mem s0.mem (s0.reg 10#5 + 416#64)
    let gen := read64Mem s0.mem (s0.reg 10#5 + 16#64)
    let res := cMulSatTrace (s0.reg 10#5) (s0.reg sReg) dur gen
    ∃ m_k s_k evsM,
      CBridge canRead m0 s0 m_k s_k evsM ∧
      ScalarBoard m_k ∧ StateAgrees canRead m_k s_k ∧
      s_k.pc = cBase + BitVec.ofNat 64 (off + 0x1c) ∧
      s_k.mem = s0.mem ∧
      s_k.reg 1#5 = s0.reg 1#5 ∧
      s_k.reg 2#5 = s0.reg 2#5 ∧
      s_k.reg 10#5 = s0.reg 10#5 ∧
      s_k.reg 11#5 = s0.reg 11#5 ∧
      s_k.reg 12#5 = s0.reg 12#5 ∧
      s_k.reg 13#5 = s0.reg 13#5 ∧
      s_k.reg 14#5 = res.1 ∧
      (∀ r ∈ lp64dPreservedRegs, s_k.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      evsM.length = res.2.1 ∧
      evsM.flatMap Event.accesses = res.2.2 ∧
      (∀ ev ∈ evsM, ev.sp = s0.reg 2#5 ∧ ev.target = none) := by
  intro dur gen res
  have hsReg_ne16 : sReg ≠ 16#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne17 : sReg ≠ 17#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne0 : sReg ≠ 0#5 := by rcases hoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hdur_w : cWord off = 0x1a053803#32 := by rcases hoff with rfl | rfl; exact cw_00; exact cw_3c
  have hdur_nrvc : isRVC (cHalf off) = false := by rcases hoff with rfl | rfl; exact c_not_rvc_00; exact c_not_rvc_3c
  obtain ⟨m1, hm1, hb1, hag1⟩ := c_step_ld_field m0 s0 cBase off
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    0x1a053803#32 hdur_w hdur_nrvc 416#12 (by decide) (Or.inl ⟨rfl, rfl⟩)
    hagree hboard hwinBase hBase4 hMem hImgRead hPad114 hPad115 hWinDur hAlDur hSpanDur hpc
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 i_ld_dur := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance s0 4) 16#5 dur := by rw [hs1_def]; rfl
  rw [← hs1_def] at hag1
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hpc
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_cMem : ∀ i < 114, s1.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs1_mem] using hMem
  have hs1_sr : s1.reg sReg = s0.reg sReg := by rw [hs1_eq, cpuPut_reg_ne _ hsReg_ne0 hsReg_ne16, cpuAdvance_reg]
  have hs1_1 : s1.reg 1#5 = s0.reg 1#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_10 : s1.reg 10#5 = s0.reg 10#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_11 : s1.reg 11#5 = s0.reg 11#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_12 : s1.reg 12#5 = s0.reg 12#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_13 : s1.reg 13#5 = s0.reg 13#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_16 : s1.reg 16#5 = dur := by rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs1_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]
  let inst_mh := if off = 0 then i_mulhu_11 else i_mulhu_5
  have hmh_w : cWord (off + 4) = if off = 0 then 0x0305b8b3#32 else 0x0302b8b3#32 := by
    rcases hoff with rfl | rfl; exact cw_04; exact cw_40
  have hmh_nrvc : isRVC (cHalf (off + 4)) = false := by
    rcases hoff with rfl | rfl; exact c_not_rvc_04; exact c_not_rvc_40
  have hmh_inst : inst_mh = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx sReg, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) := by
    rcases hoff with rfl | rfl <;> simp [inst_mh, hsReg]
  have hmh_dec : (ext_decode (if off = 0 then 0x0305b8b3#32 else 0x0302b8b3#32)).run m1 = .ok inst_mh m1 := by
    rcases hoff with rfl | rfl; exact c_dec_mulhu_11 m1 hb1; exact c_dec_mulhu_5 m1 hb1
  obtain ⟨m2, hm2, hb2, hag2⟩ := c_step_mulhu m1 s1 cBase (off + 4)
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    _ hmh_w hmh_nrvc sReg inst_mh hmh_inst hmh_dec
    hag1 hb1 hwinBase hBase4 hs1_cMem hImgRead hPad114 hPad115 hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 inst_mh := ⟨_, rfl⟩
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 4) 17#5
      (BitVec.ofNat 64 (((s1.reg sReg).toNat * (s1.reg 16#5).toNat) / 2 ^ 64)) := by
    rcases hoff with rfl | rfl <;> simp [hs2_def, inst_mh, hsReg, cpuStep]
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs1_pc
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_cMem : ∀ i < 114, s2.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs2_mem] using hMem
  have hs2_sr : s2.reg sReg = s0.reg sReg := by rw [hs2_eq, cpuPut_reg_ne _ hsReg_ne0 hsReg_ne17, cpuAdvance_reg, hs1_sr]
  have hs2_1 : s2.reg 1#5 = s0.reg 1#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_1]
  have hs2_2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_2]
  have hs2_10 : s2.reg 10#5 = s0.reg 10#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_10]
  have hs2_11 : s2.reg 11#5 = s0.reg 11#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_11]
  have hs2_12 : s2.reg 12#5 = s0.reg 12#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_12]
  have hs2_13 : s2.reg 13#5 = s0.reg 13#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_13]
  have hs2_16 : s2.reg 16#5 = dur := by rw [hs2_eq, cpuPut_reg]; simp [hs1_16]
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs2_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance_reg, hs1_pr r hr]
  let inst_m := if off = 0 then i_mul_11 else i_mul_5
  have hm_w : cWord (off + 8) = if off = 0 then 0x03058733#32 else 0x03028733#32 := by
    rcases hoff with rfl | rfl; exact cw_08; exact cw_44
  have hm_nrvc : isRVC (cHalf (off + 8)) = false := by
    rcases hoff with rfl | rfl; exact c_not_rvc_08; exact c_not_rvc_44
  have hm_inst : inst_m = .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx sReg, .Regidx 14#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) := by
    rcases hoff with rfl | rfl <;> simp [inst_m, hsReg]
  have hm_dec : (ext_decode (if off = 0 then 0x03058733#32 else 0x03028733#32)).run m2 = .ok inst_m m2 := by
    rcases hoff with rfl | rfl; exact c_dec_mul_11 m2 hb2; exact c_dec_mul_5 m2 hb2
  obtain ⟨m3, hm3, hb3, hag3⟩ := c_step_mul m2 s2 cBase (off + 8)
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    _ hm_w hm_nrvc sReg inst_m hm_inst hm_dec
    hag2 hb2 hwinBase hBase4 hs2_cMem hImgRead hPad114 hPad115 hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 inst_m := ⟨_, rfl⟩
  have hs3_eq : s3 = cpuPut (cpuAdvance s2 4) 14#5
      (BitVec.ofNat 64 (((s2.reg sReg).toNat * (s2.reg 16#5).toNat) % 2 ^ 64)) := by
    rcases hoff with rfl | rfl <;> simp [hs3_def, inst_m, hsReg, cpuStep]
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (off + 12) := by
    rw [hs3_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs2_pc
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_cMem : ∀ i < 114, s3.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs3_mem] using hMem
  have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_eq, cpuPut_reg]; simp [hs2_1]
  have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_eq, cpuPut_reg]; simp [hs2_2]
  have hs3_10 : s3.reg 10#5 = s0.reg 10#5 := by rw [hs3_eq, cpuPut_reg]; simp [hs2_10]
  have hs3_11 : s3.reg 11#5 = s0.reg 11#5 := by rw [hs3_eq, cpuPut_reg]; simp [hs2_11]
  have hs3_12 : s3.reg 12#5 = s0.reg 12#5 := by rw [hs3_eq, cpuPut_reg]; simp [hs2_12]
  have hs3_13 : s3.reg 13#5 = s0.reg 13#5 := by rw [hs3_eq, cpuPut_reg]; simp [hs2_13]
  have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (((s0.reg sReg).toNat * dur.toNat) % 2 ^ 64) := by
    rw [hs3_eq, cpuPut_reg_eq _ (by decide), hs2_sr, hs2_16]
  have hs3_17 : s3.reg 17#5 = BitVec.ofNat 64 (((s0.reg sReg).toNat * dur.toNat) / 2 ^ 64) := by
    have hne : (17#5 : Reg) ≠ 14#5 := by decide
    rw [hs3_eq, cpuPut_reg_ne _ (by decide) hne, cpuAdvance_reg, hs2_eq, cpuPut_reg_eq _ (by decide), hs1_sr, hs1_16]
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs3_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance_reg, hs2_pr r hr]
  have hbne_w : cWord (off + 12) = 0x00089763#32 := by rcases hoff with rfl | rfl; exact cw_0c; exact cw_48
  have hbne_nrvc : isRVC (cHalf (off + 12)) = false := by
    rcases hoff with rfl | rfl; exact c_not_rvc_0c; exact c_not_rvc_48
  obtain ⟨m4, hm4, hb4, hag4⟩ := c_step_bne m3 s3 cBase (off + 12)
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    hbne_w hbne_nrvc hag3 hb3 hwinBase hBase4 hs3_cMem hImgRead hPad114 hPad115 hs3_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i_bne := ⟨_, rfl⟩
  rw [← hs4_def] at hag4
  have hs3_0 : s3.reg 0#5 = 0#64 := rfl
  by_cases hmulh : BitVec.ofNat 64 (((s0.reg sReg).toNat * dur.toNat) / 2 ^ 64) ≠ 0#64
  · have hbr : s3.reg 17#5 ≠ s3.reg 0#5 := by rw [hs3_17, hs3_0]; exact hmulh
    have hs4_eq : s4 = { s3 with pc := s3.pc + 14#64 } := by rw [hs4_def]; simp [cpuStep, hbr]
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (off + 0x1a) := by
      rw [hs4_eq, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq, hs3_mem]
    have hs4_cMem : ∀ i < 114, s4.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs4_mem] using hMem
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_eq]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_eq]; exact hs3_2
    have hs4_10 : s4.reg 10#5 = s0.reg 10#5 := by rw [hs4_eq]; exact hs3_10
    have hs4_11 : s4.reg 11#5 = s0.reg 11#5 := by rw [hs4_eq]; exact hs3_11
    have hs4_12 : s4.reg 12#5 = s0.reg 12#5 := by rw [hs4_eq]; exact hs3_12
    have hs4_13 : s4.reg 13#5 = s0.reg 13#5 := by rw [hs4_eq]; exact hs3_13
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq]; exact hs3_pr r hr
    have hcli_lh : cHalf (off + 0x1a) = 0x577d#16 := by rcases hoff with rfl | rfl; exact ch_1a; exact ch_56
    obtain ⟨m5, hm5, hb5, hag5⟩ := c_step_cli_neg1 m4 s4 cBase (off + 0x1a)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
      0x577d#16 hcli_lh c_rvc_1a 14#5 i_cli_14 rfl (c_dec_cli_14 m4 hb4)
      hag4 hb4 hwinBase hBase4 hs4_cMem hImgRead hPad114 hPad115 hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i_cli_14 := ⟨_, rfl⟩
    have hs5_eq : s5 = cpuPut (cpuAdvance s4 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by
      rw [hs5_def]; rfl
    rw [← hs5_eq] at hag5
    have hres_eq : res = (BitVec.ofNat 64 (2 ^ 64 - 1), 5, [⟨false, s0.reg 10#5 + 416#64, 8⟩]) := by
      simp [res, cMulSatTrace, hmulh]
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (off + 0x1c) := by
      rw [hs5_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs4_pc
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_eq, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_1 : s5.reg 1#5 = s0.reg 1#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_1]
    have hs5_2 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_2]
    have hs5_10 : s5.reg 10#5 = s0.reg 10#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_10]
    have hs5_11 : s5.reg 11#5 = s0.reg 11#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_11]
    have hs5_12 : s5.reg 12#5 = s0.reg 12#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_12]
    have hs5_13 : s5.reg 13#5 = s0.reg 13#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_13]
    have hs5_14 : s5.reg 14#5 = res.1 := by rw [hs5_eq, cpuPut_reg_eq _ (by decide), hres_eq]
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; have hne := lp64d_preserved_ne hr
      rw [hs5_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance_reg, hs4_pr r hr]
    let evsM := [mkEvent s0 i_ld_dur, mkEvent s1 inst_mh, mkEvent s2 inst_m, mkEvent s3 i_bne, mkEvent s4 i_cli_14]
    have hBr : CBridge canRead m0 s0 m5 s5 evsM :=
      c_step_cons_bridge (by simp) hm1 hs1_def hag1 <|
      c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_mh]) hm2 hs2_def hag2 <|
      c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_m]) hm3 hs3_def hag3 <|
      c_step_cons_bridge (by simp) hm4 hs4_def hag4 <|
      cBridge_single (by simp) hm5 hs5_def hag5
    refine ⟨m5, s5, evsM, hBr, hb5, hag5, hs5_pc, hs5_mem, hs5_1, hs5_2, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_pr,
      by simp [evsM, hres_eq], ?_, ?_⟩
    · simp only [evsM, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt, hres_eq]
      rcases hoff with rfl | rfl <;> simp [inst_mh, inst_m]
    · intro ev hev
      simp only [evsM, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · refine ⟨hs1_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
      · refine ⟨hs2_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
      · exact ⟨hs3_2, rfl⟩
      · exact ⟨hs4_2, rfl⟩
  · have hbr : ¬(s3.reg 17#5 ≠ s3.reg 0#5) := by rw [hs3_17, hs3_0]; exact hmulh
    have hs4_eq : s4 = cpuAdvance s3 4 := by rw [hs4_def]; simp [cpuStep, hbr]
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (off + 16) := by
      rw [hs4_eq, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs3_pc
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq, cpuAdvance_mem, hs3_mem]
    have hs4_cMem : ∀ i < 114, s4.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs4_mem] using hMem
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_eq]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_eq]; exact hs3_2
    have hs4_10 : s4.reg 10#5 = s0.reg 10#5 := by rw [hs4_eq]; exact hs3_10
    have hs4_11 : s4.reg 11#5 = s0.reg 11#5 := by rw [hs4_eq]; exact hs3_11
    have hs4_12 : s4.reg 12#5 = s0.reg 12#5 := by rw [hs4_eq]; exact hs3_12
    have hs4_13 : s4.reg 13#5 = s0.reg 13#5 := by rw [hs4_eq]; exact hs3_13
    have hs4_14 : s4.reg 14#5 = s3.reg 14#5 := by rw [hs4_eq]; rfl
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq]; exact hs3_pr r hr
    have hgen_w : cWord (off + 16) = 0x01053803#32 := by rcases hoff with rfl | rfl; exact cw_10; exact cw_4c
    have hgen_nrvc : isRVC (cHalf (off + 16)) = false := by
      rcases hoff with rfl | rfl; exact c_not_rvc_10; exact c_not_rvc_4c
    obtain ⟨m5, hm5, hb5, hag5⟩ := c_step_ld_field m4 s4 cBase (off + 16)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
      0x01053803#32 hgen_w hgen_nrvc 16#12 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      hag4 hb4 hwinBase hBase4 hs4_cMem hImgRead hPad114 hPad115
      (by rw [hs4_10]; exact hWinGen) (by rw [hs4_10]; exact hAlGen) (by rw [hs4_10]; exact hSpanGen) hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i_ld_gen := ⟨_, rfl⟩
    have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 16#5 gen := by
      rw [hs5_def]; change cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (s4.reg 10#5 + 16#64)) = _
      rw [hs4_mem, hs4_10]
    rw [← hs5_def] at hag5
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (off + 20) := by
      rw [hs5_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs4_pc
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_eq, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_cMem : ∀ i < 114, s5.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs5_mem] using hMem
    have hs5_1 : s5.reg 1#5 = s0.reg 1#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_1]
    have hs5_2 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_2]
    have hs5_10 : s5.reg 10#5 = s0.reg 10#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_10]
    have hs5_11 : s5.reg 11#5 = s0.reg 11#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_11]
    have hs5_12 : s5.reg 12#5 = s0.reg 12#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_12]
    have hs5_13 : s5.reg 13#5 = s0.reg 13#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_13]
    have hs5_14 : s5.reg 14#5 = s3.reg 14#5 := by rw [hs5_eq, cpuPut_reg]; simp [hs4_14]
    have hs5_16 : s5.reg 16#5 = gen := by rw [hs5_eq, cpuPut_reg_eq _ (by decide)]
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; have hne := lp64d_preserved_ne hr
      rw [hs5_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg, hs4_pr r hr]
    have hca_lh : cHalf (off + 20) = 0x9742#16 := by rcases hoff with rfl | rfl; exact ch_14; exact ch_50
    obtain ⟨m6, hm6, hb6, hag6⟩ := c_step_c_add m5 s5 cBase (off + 20)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide) hca_lh
      hag5 hb5 hwinBase hBase4 hs5_cMem hImgRead hPad114 hPad115 hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 i_c_add := ⟨_, rfl⟩
    have hs6_eq : s6 = cpuPut (cpuAdvance s5 2) 14#5 (s5.reg 14#5 + s5.reg 16#5) := by rw [hs6_def]; rfl
    rw [← hs6_def] at hag6
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (off + 22) := by
      rw [hs6_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs5_pc
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_eq, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_cMem : ∀ i < 114, s6.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs6_mem] using hMem
    have hs6_1 : s6.reg 1#5 = s0.reg 1#5 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_1]
    have hs6_2 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_2]
    have hs6_10 : s6.reg 10#5 = s0.reg 10#5 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_10]
    have hs6_11 : s6.reg 11#5 = s0.reg 11#5 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_11]
    have hs6_12 : s6.reg 12#5 = s0.reg 12#5 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_12]
    have hs6_13 : s6.reg 13#5 = s0.reg 13#5 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_13]
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (((s0.reg sReg).toNat * dur.toNat) % 2 ^ 64) + gen := by
      rw [hs6_eq, cpuPut_reg_eq _ (by decide), hs5_14, hs3_14, hs5_16]
    have hs6_16 : s6.reg 16#5 = gen := by rw [hs6_eq, cpuPut_reg]; simp [hs5_16]
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; have hne := lp64d_preserved_ne hr
      rw [hs6_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance_reg, hs5_pr r hr]
    have hbg_w : cWord (off + 22) = 0x01077363#32 := by rcases hoff with rfl | rfl; exact cw_16; exact cw_52
    have hbg_nrvc : isRVC (cHalf (off + 22)) = false := by
      rcases hoff with rfl | rfl; exact c_not_rvc_16; exact c_not_rvc_52
    obtain ⟨m7, hm7, hb7, hag7⟩ := c_step_bgeu m6 s6 cBase (off + 22)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
      0x01077363#32 hbg_w hbg_nrvc 14#5 i_bgeu_14 rfl (c_dec_bgeu_14 m6 hb6)
      hag6 hb6 hwinBase hBase4 hs6_cMem hImgRead hPad114 hPad115 hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 i_bgeu_14 := ⟨_, rfl⟩
    by_cases hsum : gen.toNat ≤ (BitVec.ofNat 64 (((s0.reg sReg).toNat * dur.toNat) % 2 ^ 64) + gen).toNat
    · have hbr2 : (s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat := by rw [hs6_16, hs6_14]; exact hsum
      have hs7_eq : s7 = { s6 with pc := s6.pc + 6#64 } := by rw [hs7_def]; simp [cpuStep, hbr2]
      have hag7' : StateAgrees canRead m7 s7 := by simpa [hs7_eq, hbr2] using hag7
      have hres_eq : res = (BitVec.ofNat 64 (((s0.reg sReg).toNat * dur.toNat) % 2 ^ 64) + gen, 7,
          [⟨false, s0.reg 10#5 + 416#64, 8⟩, ⟨false, s0.reg 10#5 + 16#64, 8⟩]) := by
        dsimp only [res, cMulSatTrace]; simp only [eq_false hmulh, eq_true hsum, ite_false, ite_true]
      have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (off + 0x1c) := by
        rw [hs7_eq, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs7_mem : s7.mem = s0.mem := by rw [hs7_eq, hs6_mem]
      have hs7_1 : s7.reg 1#5 = s0.reg 1#5 := by rw [hs7_eq]; exact hs6_1
      have hs7_2 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_eq]; exact hs6_2
      have hs7_10 : s7.reg 10#5 = s0.reg 10#5 := by rw [hs7_eq]; exact hs6_10
      have hs7_11 : s7.reg 11#5 = s0.reg 11#5 := by rw [hs7_eq]; exact hs6_11
      have hs7_12 : s7.reg 12#5 = s0.reg 12#5 := by rw [hs7_eq]; exact hs6_12
      have hs7_13 : s7.reg 13#5 = s0.reg 13#5 := by rw [hs7_eq]; exact hs6_13
      have hs7_14 : s7.reg 14#5 = res.1 := by rw [hs7_eq]; change s6.reg 14#5 = res.1; rw [hs6_14, hres_eq]
      have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs7_eq]; exact hs6_pr r hr
      let evsM := [mkEvent s0 i_ld_dur, mkEvent s1 inst_mh, mkEvent s2 inst_m, mkEvent s3 i_bne,
        mkEvent s4 i_ld_gen, mkEvent s5 i_c_add, mkEvent s6 i_bgeu_14]
      have hBr : CBridge canRead m0 s0 m7 s7 evsM :=
        c_step_cons_bridge (by simp) hm1 hs1_def hag1 <|
        c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_mh]) hm2 hs2_def hag2 <|
        c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_m]) hm3 hs3_def hag3 <|
        c_step_cons_bridge (by simp) hm4 hs4_def hag4 <|
        c_step_cons_bridge (by simp) hm5 hs5_def hag5 <|
        c_step_cons_bridge (by simp) hm6 hs6_def hag6 <|
        cBridge_single (by simp) hm7 hs7_def hag7'
      refine ⟨m7, s7, evsM, hBr, hb7, hag7', hs7_pc, hs7_mem, hs7_1, hs7_2, hs7_10, hs7_11, hs7_12, hs7_13, hs7_14, hs7_pr,
        by simp [evsM, hres_eq], ?_, ?_⟩
      · simp only [evsM, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt, hres_eq,
          hs4_10]
        rcases hoff with rfl | rfl <;> simp [inst_mh, inst_m]
      · intro ev hev
        simp only [evsM, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · refine ⟨hs1_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
        · refine ⟨hs2_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
        · exact ⟨hs3_2, rfl⟩
        · exact ⟨hs4_2, rfl⟩
        · exact ⟨hs5_2, rfl⟩
        · exact ⟨hs6_2, rfl⟩
    · have hbr2 : ¬((s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat) := by rw [hs6_16, hs6_14]; exact hsum
      have hs7_eq : s7 = cpuAdvance s6 4 := by rw [hs7_def]; simp [cpuStep, hbr2]
      have hag7' : StateAgrees canRead m7 s7 := by simpa [hs7_eq, hbr2] using hag7
      have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (off + 0x1a) := by
        rw [hs7_eq, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs6_pc
      have hs7_mem : s7.mem = s0.mem := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
      have hs7_cMem : ∀ i < 114, s7.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs7_mem] using hMem
      have hs7_1 : s7.reg 1#5 = s0.reg 1#5 := by rw [hs7_eq]; exact hs6_1
      have hs7_2 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_eq]; exact hs6_2
      have hs7_10 : s7.reg 10#5 = s0.reg 10#5 := by rw [hs7_eq]; exact hs6_10
      have hs7_11 : s7.reg 11#5 = s0.reg 11#5 := by rw [hs7_eq]; exact hs6_11
      have hs7_12 : s7.reg 12#5 = s0.reg 12#5 := by rw [hs7_eq]; exact hs6_12
      have hs7_13 : s7.reg 13#5 = s0.reg 13#5 := by rw [hs7_eq]; exact hs6_13
      have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs7_eq]; exact hs6_pr r hr
      have hcli_lh : cHalf (off + 0x1a) = 0x577d#16 := by rcases hoff with rfl | rfl; exact ch_1a; exact ch_56
      obtain ⟨m8, hm8, hb8, hag8⟩ := c_step_cli_neg1 m7 s7 cBase (off + 0x1a)
        (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
        0x577d#16 hcli_lh c_rvc_1a 14#5 i_cli_14 rfl (c_dec_cli_14 m7 hb7)
        hag7' hb7 hwinBase hBase4 hs7_cMem hImgRead hPad114 hPad115 hs7_pc
      obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 i_cli_14 := ⟨_, rfl⟩
      have hs8_eq : s8 = cpuPut (cpuAdvance s7 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by
        rw [hs8_def]; rfl
      rw [← hs8_eq] at hag8
      have hres_eq : res = (BitVec.ofNat 64 (2 ^ 64 - 1), 8,
          [⟨false, s0.reg 10#5 + 416#64, 8⟩, ⟨false, s0.reg 10#5 + 16#64, 8⟩]) := by
        dsimp only [res, cMulSatTrace]; simp only [eq_false hmulh, eq_false hsum, ite_false]
      have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (off + 0x1c) := by
        rw [hs8_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs7_pc
      have hs8_mem : s8.mem = s0.mem := by rw [hs8_eq, cpuPut_mem, cpuAdvance_mem, hs7_mem]
      have hs8_1 : s8.reg 1#5 = s0.reg 1#5 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_1]
      have hs8_2 : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_2]
      have hs8_10 : s8.reg 10#5 = s0.reg 10#5 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_10]
      have hs8_11 : s8.reg 11#5 = s0.reg 11#5 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_11]
      have hs8_12 : s8.reg 12#5 = s0.reg 12#5 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_12]
      have hs8_13 : s8.reg 13#5 = s0.reg 13#5 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_13]
      have hs8_14 : s8.reg 14#5 = res.1 := by rw [hs8_eq, cpuPut_reg_eq _ (by decide), hres_eq]
      have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs8_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance_reg, hs7_pr r hr]
      let evsM := [mkEvent s0 i_ld_dur, mkEvent s1 inst_mh, mkEvent s2 inst_m, mkEvent s3 i_bne,
        mkEvent s4 i_ld_gen, mkEvent s5 i_c_add, mkEvent s6 i_bgeu_14, mkEvent s7 i_cli_14]
      have hBr : CBridge canRead m0 s0 m8 s8 evsM :=
        c_step_cons_bridge (by simp) hm1 hs1_def hag1 <|
        c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_mh]) hm2 hs2_def hag2 <|
        c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_m]) hm3 hs3_def hag3 <|
        c_step_cons_bridge (by simp) hm4 hs4_def hag4 <|
        c_step_cons_bridge (by simp) hm5 hs5_def hag5 <|
        c_step_cons_bridge (by simp) hm6 hs6_def hag6 <|
        c_step_cons_bridge (by simp) hm7 hs7_def hag7' <|
        cBridge_single (by simp) hm8 hs8_def hag8
      refine ⟨m8, s8, evsM, hBr, hb8, hag8, hs8_pc, hs8_mem, hs8_1, hs8_2, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_pr,
        by simp [evsM, hres_eq], ?_, ?_⟩
      · simp only [evsM, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt, hres_eq,
          hs4_10]
        rcases hoff with rfl | rfl <;> simp [inst_mh, inst_m]
      · intro ev hev
        simp only [evsM, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · refine ⟨hs1_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
        · refine ⟨hs2_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
        · exact ⟨hs3_2, rfl⟩
        · exact ⟨hs4_2, rfl⟩
        · exact ⟨hs5_2, rfl⟩
        · exact ⟨hs6_2, rfl⟩
        · exact ⟨hs7_2, rfl⟩

private theorem eval_c_dispadd {canRead : Addr → Nat → Bool}
    (cBase : Addr) (off : Nat) (hoff : off = 0x1c ∨ off = 0x58)
    (bReg : Reg) (hbReg : bReg = if off = 0x1c then 13#5 else 14#5)
    (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwinBase : RAMWindow cBase 116) (hBase4 : cBase.toNat % 4 = 0)
    (hMem : ∀ i < 114, s0.mem (cBase + BitVec.ofNat 64 i) = cByte i)
    (hImgRead : ∀ p, Within cBase.toNat 114 p → canRead p 1 = true)
    (hPad114 : canRead (cBase + 114#64) 1 = true) (hPad115 : canRead (cBase + 115#64) 1 = true)
    (hWinDisp : RAMWindow (s0.reg 10#5 + 640#64) 8) (hAlDisp : (s0.reg 10#5 + 640#64).toNat % 8 = 0)
    (hSpanDisp : canReadSpan canRead (s0.reg 10#5 + 640#64) 8 = true)
    (hpc : s0.pc = cBase + BitVec.ofNat 64 off) :
    let disp := read64Mem s0.mem (s0.reg 10#5 + 640#64)
    let res := cDispAddTrace (s0.reg 10#5) (s0.reg bReg) disp
    ∃ m_k s_k evsD,
      CBridge canRead m0 s0 m_k s_k evsD ∧
      ScalarBoard m_k ∧ StateAgrees canRead m_k s_k ∧
      s_k.pc = cBase + BitVec.ofNat 64 (off + 14) ∧
      s_k.mem = s0.mem ∧
      s_k.reg 1#5 = s0.reg 1#5 ∧
      s_k.reg 2#5 = s0.reg 2#5 ∧
      s_k.reg 10#5 = s0.reg 10#5 ∧
      s_k.reg 11#5 = s0.reg 11#5 ∧
      s_k.reg 12#5 = s0.reg 12#5 ∧
      s_k.reg 13#5 = s0.reg 13#5 ∧
      s_k.reg 14#5 = s0.reg 14#5 ∧
      s_k.reg 15#5 = res.1 ∧
      (∀ r ∈ lp64dPreservedRegs, s_k.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      evsD.length = res.2.1 ∧
      evsD.flatMap Event.accesses = res.2.2 ∧
      (∀ ev ∈ evsD, ev.sp = s0.reg 2#5 ∧ ev.target = none) := by
  intro disp res
  have hbReg_ne16 : bReg ≠ 16#5 := by rcases hoff with rfl | rfl <;> rw [hbReg] <;> decide
  have hbReg_ne15 : bReg ≠ 15#5 := by rcases hoff with rfl | rfl <;> rw [hbReg] <;> decide
  have hbReg_ne0 : bReg ≠ 0#5 := by rcases hoff with rfl | rfl <;> rw [hbReg] <;> decide
  have hdisp_w : cWord off = 0x28053803#32 := by rcases hoff with rfl | rfl; exact cw_1c; exact cw_58
  have hdisp_nrvc : isRVC (cHalf off) = false := by rcases hoff with rfl | rfl; exact c_not_rvc_1c; exact c_not_rvc_58
  obtain ⟨m1, hm1, hb1, hag1⟩ := c_step_ld_field m0 s0 cBase off
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    0x28053803#32 hdisp_w hdisp_nrvc 640#12 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    hagree hboard hwinBase hBase4 hMem hImgRead hPad114 hPad115 hWinDisp hAlDisp hSpanDisp hpc
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 i_ld_disp := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance s0 4) 16#5 disp := by rw [hs1_def]; rfl
  rw [← hs1_def] at hag1
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hpc
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_cMem : ∀ i < 114, s1.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs1_mem] using hMem
  have hs1_br : s1.reg bReg = s0.reg bReg := by rw [hs1_eq, cpuPut_reg_ne _ hbReg_ne0 hbReg_ne16, cpuAdvance_reg]
  have hs1_1 : s1.reg 1#5 = s0.reg 1#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_10 : s1.reg 10#5 = s0.reg 10#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_11 : s1.reg 11#5 = s0.reg 11#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_12 : s1.reg 12#5 = s0.reg 12#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_13 : s1.reg 13#5 = s0.reg 13#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_14 : s1.reg 14#5 = s0.reg 14#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_16 : s1.reg 16#5 = disp := by rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs1_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]
  let inst_add := if off = 0x1c then i_add_15_13 else i_add_15_14
  have hadd_w : cWord (off + 4) = if off = 0x1c then 0x010687b3#32 else 0x010707b3#32 := by
    rcases hoff with rfl | rfl; exact cw_20; exact cw_5c
  have hadd_nrvc : isRVC (cHalf (off + 4)) = false := by
    rcases hoff with rfl | rfl; exact c_not_rvc_20; exact c_not_rvc_5c
  have hadd_inst : inst_add = .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx bReg, .Regidx 15#5, .ADD)) := by
    rcases hoff with rfl | rfl <;> simp [inst_add, hbReg]
  have hadd_dec : (ext_decode (if off = 0x1c then 0x010687b3#32 else 0x010707b3#32)).run m1 = .ok inst_add m1 := by
    rcases hoff with rfl | rfl; exact c_dec_add_15_13 m1 hb1; exact c_dec_add_15_14 m1 hb1
  obtain ⟨m2, hm2, hb2, hag2⟩ := c_step_add m1 s1 cBase (off + 4)
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    _ hadd_w hadd_nrvc 16#5 bReg 15#5 inst_add hadd_inst hadd_dec
    hag1 hb1 hwinBase hBase4 hs1_cMem hImgRead hPad114 hPad115 hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 inst_add := ⟨_, rfl⟩
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 4) 15#5 (s1.reg bReg + s1.reg 16#5) := by
    rcases hoff with rfl | rfl <;> simp [hs2_def, inst_add, hbReg, cpuStep]
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (off + 8) := by
    rw [hs2_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs1_pc
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_cMem : ∀ i < 114, s2.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs2_mem] using hMem
  have hs2_1 : s2.reg 1#5 = s0.reg 1#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_1]
  have hs2_2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_2]
  have hs2_10 : s2.reg 10#5 = s0.reg 10#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_10]
  have hs2_11 : s2.reg 11#5 = s0.reg 11#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_11]
  have hs2_12 : s2.reg 12#5 = s0.reg 12#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_12]
  have hs2_13 : s2.reg 13#5 = s0.reg 13#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_13]
  have hs2_14 : s2.reg 14#5 = s0.reg 14#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_14]
  have hs2_15 : s2.reg 15#5 = s0.reg bReg + disp := by rw [hs2_eq, cpuPut_reg_eq _ (by decide), hs1_br, hs1_16]
  have hs2_16 : s2.reg 16#5 = disp := by rw [hs2_eq, cpuPut_reg]; simp [hs1_16]
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs2_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance_reg, hs1_pr r hr]
  have hbg_w : cWord (off + 8) = 0x0107f363#32 := by rcases hoff with rfl | rfl; exact cw_24; exact cw_60
  have hbg_nrvc : isRVC (cHalf (off + 8)) = false := by
    rcases hoff with rfl | rfl; exact c_not_rvc_24; exact c_not_rvc_60
  obtain ⟨m3, hm3, hb3, hag3⟩ := c_step_bgeu m2 s2 cBase (off + 8)
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    0x0107f363#32 hbg_w hbg_nrvc 15#5 i_bgeu_15 rfl (c_dec_bgeu_15 m2 hb2)
    hag2 hb2 hwinBase hBase4 hs2_cMem hImgRead hPad114 hPad115 hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i_bgeu_15 := ⟨_, rfl⟩
  by_cases hsum : disp.toNat ≤ (s0.reg bReg + disp).toNat
  · have hbr : (s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat := by simpa only [hs2_16, hs2_15] using hsum
    have hs3_eq : s3 = { s2 with pc := s2.pc + 6#64 } := by rw [hs3_def]; simp [cpuStep, hbr]
    have hag3 : StateAgrees canRead m3 s3 := by simpa [hs3_eq, hbr] using hag3
    have hres_eq : res = (s0.reg bReg + disp, 3, [⟨false, s0.reg 10#5 + 640#64, 8⟩]) := by
      dsimp only [res, cDispAddTrace]; simp only [hsum, ite_true]
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (off + 14) := by
      rw [hs3_eq, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq, hs2_mem]
    have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_eq]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_eq]; exact hs2_2
    have hs3_10 : s3.reg 10#5 = s0.reg 10#5 := by rw [hs3_eq]; exact hs2_10
    have hs3_11 : s3.reg 11#5 = s0.reg 11#5 := by rw [hs3_eq]; exact hs2_11
    have hs3_12 : s3.reg 12#5 = s0.reg 12#5 := by rw [hs3_eq]; exact hs2_12
    have hs3_13 : s3.reg 13#5 = s0.reg 13#5 := by rw [hs3_eq]; exact hs2_13
    have hs3_14 : s3.reg 14#5 = s0.reg 14#5 := by rw [hs3_eq]; exact hs2_14
    have hs3_15 : s3.reg 15#5 = res.1 := by rw [hs3_eq]; change s2.reg 15#5 = res.1; rw [hs2_15, hres_eq]
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq]; exact hs2_pr r hr
    let evsD := [mkEvent s0 i_ld_disp, mkEvent s1 inst_add, mkEvent s2 i_bgeu_15]
    have hBr : CBridge canRead m0 s0 m3 s3 evsD :=
      c_step_cons_bridge (by simp) hm1 hs1_def hag1 <|
      c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_add]) hm2 hs2_def hag2 <|
      cBridge_single (by simp) hm3 hs3_def hag3
    refine ⟨m3, s3, evsD, hBr, hb3, hag3, hs3_pc, hs3_mem, hs3_1, hs3_2, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, hs3_15, hs3_pr,
      by simp [evsD, hres_eq], ?_, ?_⟩
    · simp only [evsD, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt, hres_eq]
      rcases hoff with rfl | rfl <;> simp [inst_add]
    · intro ev hev
      simp only [evsD, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · refine ⟨hs1_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
      · exact ⟨hs2_2, rfl⟩
  · have hbr : ¬((s2.reg 16#5).toNat ≤ (s2.reg 15#5).toNat) := by simpa only [hs2_16, hs2_15] using hsum
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3_def]; simp [cpuStep, hbr]
    have hag3 : StateAgrees canRead m3 s3 := by simpa [hs3_eq, hbr] using hag3
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (off + 12) := by
      rw [hs3_eq, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs2_pc
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_cMem : ∀ i < 114, s3.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hs3_mem] using hMem
    have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_eq]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_eq]; exact hs2_2
    have hs3_10 : s3.reg 10#5 = s0.reg 10#5 := by rw [hs3_eq]; exact hs2_10
    have hs3_11 : s3.reg 11#5 = s0.reg 11#5 := by rw [hs3_eq]; exact hs2_11
    have hs3_12 : s3.reg 12#5 = s0.reg 12#5 := by rw [hs3_eq]; exact hs2_12
    have hs3_13 : s3.reg 13#5 = s0.reg 13#5 := by rw [hs3_eq]; exact hs2_13
    have hs3_14 : s3.reg 14#5 = s0.reg 14#5 := by rw [hs3_eq]; exact hs2_14
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq]; exact hs2_pr r hr
    have hcli_lh : cHalf (off + 12) = 0x57fd#16 := by rcases hoff with rfl | rfl; exact ch_28; exact ch_64
    obtain ⟨m4, hm4, hb4, hag4⟩ := c_step_cli_neg1 m3 s3 cBase (off + 12)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
      0x57fd#16 hcli_lh c_rvc_28 15#5 i_cli_15 rfl (c_dec_cli_15 m3 hb3)
      hag3 hb3 hwinBase hBase4 hs3_cMem hImgRead hPad114 hPad115 hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i_cli_15 := ⟨_, rfl⟩
    have hs4_eq : s4 = cpuPut (cpuAdvance s3 2) 15#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := by
      rw [hs4_def]; rfl
    rw [← hs4_eq] at hag4
    have hres_eq : res = (BitVec.ofNat 64 (2 ^ 64 - 1), 4, [⟨false, s0.reg 10#5 + 640#64, 8⟩]) := by
      dsimp only [res, cDispAddTrace]; simp only [hsum, ite_false]
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (off + 14) := by
      rw [hs4_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by rcases hoff with rfl | rfl <;> decide) hs3_pc
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_2]
    have hs4_10 : s4.reg 10#5 = s0.reg 10#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_10]
    have hs4_11 : s4.reg 11#5 = s0.reg 11#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_11]
    have hs4_12 : s4.reg 12#5 = s0.reg 12#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_12]
    have hs4_13 : s4.reg 13#5 = s0.reg 13#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_13]
    have hs4_14 : s4.reg 14#5 = s0.reg 14#5 := by rw [hs4_eq, cpuPut_reg]; simp [hs3_14]
    have hs4_15 : s4.reg 15#5 = res.1 := by rw [hs4_eq, cpuPut_reg_eq _ (by decide), hres_eq]
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; have hne := lp64d_preserved_ne hr
      rw [hs4_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance_reg, hs3_pr r hr]
    let evsD := [mkEvent s0 i_ld_disp, mkEvent s1 inst_add, mkEvent s2 i_bgeu_15, mkEvent s3 i_cli_15]
    have hBr : CBridge canRead m0 s0 m4 s4 evsD :=
      c_step_cons_bridge (by simp) hm1 hs1_def hag1 <|
      c_step_cons_bridge (by rcases hoff with rfl | rfl <;> simp [inst_add]) hm2 hs2_def hag2 <|
      c_step_cons_bridge (by simp) hm3 hs3_def hag3 <|
      cBridge_single (by simp) hm4 hs4_def hag4
    refine ⟨m4, s4, evsD, hBr, hb4, hag4, hs4_pc, hs4_mem, hs4_1, hs4_2, hs4_10, hs4_11, hs4_12, hs4_13, hs4_14, hs4_15, hs4_pr,
      by simp [evsD, hres_eq], ?_, ?_⟩
    · simp only [evsD, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt, hres_eq]
      rcases hoff with rfl | rfl <;> simp [inst_add]
    · intro ev hev
      simp only [evsD, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · refine ⟨hs1_2, ?_⟩; rcases hoff with rfl | rfl <;> rfl
      · exact ⟨hs2_2, rfl⟩
      · exact ⟨hs3_2, rfl⟩

private theorem eval_callee {canRead : Addr → Nat → Bool}
    (cBase : Addr) (aC : IsWithinSlotRange.Args)
    (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hPlaced : Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase s0)
    (hImgRead : ∀ p, Within cBase.toNat 114 p → canRead p 1 = true)
    (hAllRW : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hPad114 : canRead (cBase + 114#64) 1 = true) (hPad115 : canRead (cBase + 115#64) 1 = true)
    (hStoreFit : Fits aC.store STORE_FIXED) (hStoreAl : aC.store % 8 = 0)
    (hStorePerm : ∀ j < STORE_FIXED, canRead (addr aC.store + BitVec.ofNat 64 j) 1 = true)
    (hpc : s0.pc = cBase)
    (ha0 : s0.reg 10#5 = addr aC.store) (_ha1 : s0.reg 11#5 = BitVec.ofNat 64 aC.slot)
    (_ha2 : s0.reg 12#5 = BitVec.ofNat 64 aC.slot_range)
    (_ha3 : s0.reg 13#5 = BitVec.ofNat 64 aC.current_time_ms)
    (hra : (s0.reg 1#5).toNat % 2 = 0) :
    let dur := read64Mem s0.mem (s0.reg 10#5 + 416#64)
    let gen := read64Mem s0.mem (s0.reg 10#5 + 16#64)
    let disp := read64Mem s0.mem (s0.reg 10#5 + 640#64)
    let info := cTraceInfo (s0.reg 10#5) (s0.reg 11#5) (s0.reg 12#5) (s0.reg 13#5) dur gen disp
    ∃ m_ret s_ret evsC,
      CRBridge canRead m0 s0 m_ret s_ret evsC ∧
      ScalarBoard m_ret ∧ StateAgrees canRead m_ret s_ret ∧
      s_ret.pc = s0.reg 1#5 ∧
      s_ret.mem = s0.mem ∧
      s_ret.reg 1#5 = s0.reg 1#5 ∧
      (s_ret.reg 10#5 = 1#64 ∨ s_ret.reg 10#5 = 0#64) ∧
      (∀ r ∈ lp64dPreservedRegs, s_ret.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      evsC.length = info.1 ∧
      evsC.flatMap Event.accesses = info.2 ∧
      (∀ ev ∈ evsC, ev.sp = s0.reg 2#5 ∧ ev.target = none) := by
  intro dur gen disp info
  have hwinBase : RAMWindow cBase 116 := hPlaced.1
  have hBase4 : cBase.toNat % 4 = 0 := hPlaced.2.1
  have hMem : ∀ i < 114, s0.mem (cBase + BitVec.ofNat 64 i) = cByte i := fun i hi => by
    have h1 : s0.mem (cBase + BitVec.ofNat 64 i) = _ := hPlaced.2.2 i hi
    rw [h1]; rfl
  have hFieldWin : ∀ off, off + 8 ≤ STORE_FIXED → off % 8 = 0 →
      RAMWindow (s0.reg 10#5 + BitVec.ofNat 64 off) 8 ∧
      (s0.reg 10#5 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      canReadSpan canRead (s0.reg 10#5 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hoff8
    have hfit : aC.store + off + 8 ≤ 2 ^ 64 := by unfold Fits at hStoreFit; omega
    have hnat : (s0.reg 10#5 + BitVec.ofNat 64 off).toNat = aC.store + off := by
      have hm1 : aC.store % 2 ^ 64 = aC.store := Nat.mod_eq_of_lt (by omega : aC.store < 2 ^ 64)
      have hm2 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)
      rw [ha0]; simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat, hm1, hm2]
      omega
    have hspan : canReadSpan canRead (s0.reg 10#5 + BitVec.ofNat 64 off) 8 = true := by
      apply canReadSpan_of; intro j hj
      rw [ha0, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hStorePerm (off + j) (by omega)
    have hrw0 : RAMWindow ((s0.reg 10#5 + BitVec.ofNat 64 off) + 0#64) 1 := by
      apply hAllRW; rw [BitVec.add_zero, ha0]
      exact hStorePerm off (by omega)
    have hrw7 : RAMWindow ((s0.reg 10#5 + BitVec.ofNat 64 off) + 7#64) 1 := by
      apply hAllRW; rw [ha0, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hStorePerm (off + 7) (by omega)
    have h7 : ((s0.reg 10#5 + BitVec.ofNat 64 off) + 7#64).toNat = (s0.reg 10#5 + BitVec.ofNat 64 off).toNat + 7 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
        hnat, Nat.mod_eq_of_lt (by omega : aC.store + off + 7 < 2 ^ 64)]
    have hwin8 : RAMWindow (s0.reg 10#5 + BitVec.ofNat 64 off) 8 := by
      rw [BitVec.add_zero] at hrw0; unfold RAMWindow at hrw0 hrw7 ⊢; rw [h7] at hrw7; omega
    exact ⟨hwin8, by rw [hnat]; omega, hspan⟩
  have hDurOk := hFieldWin 416 (by decide) (by decide)
  have hGenOk := hFieldWin 16 (by decide) (by decide)
  have hDispOk := hFieldWin 640 (by decide) (by decide)
  have hpc0 : s0.pc = cBase + BitVec.ofNat 64 0 := by simpa using hpc
  obtain ⟨mA, sA, evsA, hBrA, hbA, hagA, hsA_pc, hsA_mem, hsA_1, hsA_2, hsA_10, hsA_11, hsA_12, hsA_13, hsA_14,
      hsA_pr, hLenA, hAccA, hEvA⟩ :=
    eval_c_mulsat cBase 0 (Or.inl rfl) 11#5 rfl m0 s0 hagree hboard hwinBase hBase4 hMem hImgRead hPad114 hPad115
      hDurOk.1 hDurOk.2.1 hDurOk.2.2 hGenOk.1 hGenOk.2.1 hGenOk.2.2 hpc0
  have hsA_cMem : ∀ i < 114, sA.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsA_mem] using hMem
  obtain ⟨mB, sB, evsB, hBrB, hbB, hagB, hsB_pc, hsB_mem, hsB_1, hsB_2, hsB_10, hsB_11, hsB_12, hsB_13, hsB_14,
      hsB_15, hsB_pr, hLenB, hAccB, hEvB⟩ :=
    eval_c_dispadd cBase 0x1c (Or.inl rfl) 13#5 rfl mA sA hagA hbA hwinBase hBase4 hsA_cMem hImgRead hPad114 hPad115
      (by rw [hsA_10]; exact hDispOk.1) (by rw [hsA_10]; exact hDispOk.2.1) (by rw [hsA_10]; exact hDispOk.2.2) hsA_pc
  have hsB_cMem : ∀ i < 114, sB.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsB_mem, hsA_mem] using hMem
  have hbltu1_imm : (68#13 : BitVec 13).signExtend 64 = 68#64 := by decide
  obtain ⟨mC, hmC, hbC, hagC⟩ := c_step_bltu mB sB cBase 0x2a (by decide) (by decide)
    0x04e7e263#32 cw_2a c_not_rvc_2a 68#13 14#5 15#5 68#64 hbltu1_imm (by decide)
    i_bltu_15_14 rfl (c_dec_bltu_15_14 mB hbB) hagB hbB hwinBase hBase4 hsB_cMem hImgRead hPad114 hPad115 hsB_pc
  obtain ⟨sC, hsC_def⟩ : ∃ sC, sC = cpuStep sB i_bltu_15_14 := ⟨_, rfl⟩
  let d1 := cDispAddTrace (s0.reg 10#5) (s0.reg 13#5) disp
  let m1_tr := cMulSatTrace (s0.reg 10#5) (s0.reg 11#5) dur gen
  have hBrAB : CBridge canRead m0 s0 mB sB (evsA ++ evsB) := cBridge_trans hBrA hBrB
  by_cases hlt1 : d1.1.toNat < m1_tr.1.toNat
  · have hbr : (sB.reg 15#5).toNat < (sB.reg 14#5).toNat := by
      rw [hsB_15, hsA_13, hsB_14, hsA_14, hsA_10, hsA_mem]; exact hlt1
    have hsC_eq : sC = { sB with pc := sB.pc + 68#64 } := by rw [hsC_def]; simp [cpuStep, hbr, hbltu1_imm]
    have hagC : StateAgrees canRead mC sC := by simpa [hsC_eq, hbr] using hagC
    have hsC_pc : sC.pc = cBase + BitVec.ofNat 64 0x6e := by
      rw [hsC_eq, hsB_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsC_mem : sC.mem = s0.mem := by rw [hsC_eq, hsB_mem, hsA_mem]
    have hsC_cMem : ∀ i < 114, sC.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsC_mem] using hMem
    have hsC_1 : sC.reg 1#5 = s0.reg 1#5 := by rw [hsC_eq]; change sB.reg 1#5 = s0.reg 1#5; rw [hsB_1, hsA_1]
    have hsC_2 : sC.reg 2#5 = s0.reg 2#5 := by rw [hsC_eq]; change sB.reg 2#5 = s0.reg 2#5; rw [hsB_2, hsA_2]
    have hsC_pr : ∀ r ∈ lp64dPreservedRegs, sC.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hsC_eq]; change sB.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r); rw [hsB_pr r hr, hsA_pr r hr]
    obtain ⟨m_ret, s_ret, evsR, hCR, hbR, hagR, hsR_pc, hsR_mem, hsR_1, hsR_10, hsR_pr, hLenR, hAccR, hEvR⟩ :=
      eval_c_ret cBase false mC sC hagC hbC hwinBase hBase4 hsC_cMem hImgRead hPad114 hPad115
        hsC_pc (by rw [hsC_1]; exact hra)
    have hBrC : CBridge canRead m0 s0 mC sC ((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) :=
      cBridge_trans hBrAB (cBridge_single (by simp) hmC hsC_def hagC)
    have hinfo_eq : info = (m1_tr.2.1 + d1.2.1 + 3, m1_tr.2.2 ++ d1.2.2) := by
      simp [info, cTraceInfo, m1_tr, d1, hlt1, dur, gen, disp]
    have hLenA' : evsA.length = m1_tr.2.1 := hLenA
    have hAccA' : evsA.flatMap Event.accesses = m1_tr.2.2 := hAccA
    have hLenB' : evsB.length = d1.2.1 := by
      dsimp only [d1]; rw [hsA_10, hsA_mem, hsA_13] at hLenB; exact hLenB
    have hAccB' : evsB.flatMap Event.accesses = d1.2.2 := by
      dsimp only [d1]; rw [hsA_10, hsA_mem, hsA_13] at hAccB; exact hAccB
    refine ⟨m_ret, s_ret, ((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ evsR,
      cRBridge_prepend hBrC hCR, hbR, hagR,
      by rw [hsR_pc, hsC_1], by rw [hsR_mem, hsC_mem], by rw [hsR_1, hsC_1],
      Or.inr (by simpa using hsR_10),
      fun r hr => by rw [hsR_pr r hr, hsC_pr r hr], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hLenA', hLenB', hLenR, hinfo_eq]
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        mkEvent, dataAccessesAt, hAccA', hAccB', hAccR, hinfo_eq, List.append_nil]
    · intro ev hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with ((hev | hev) | rfl) | hev
      · exact hEvA ev hev
      · exact ⟨(hEvB ev hev).1.trans hsA_2, (hEvB ev hev).2⟩
      · exact ⟨by change sB.reg 2#5 = s0.reg 2#5; rw [hsB_2, hsA_2], rfl⟩
      · exact ⟨(hEvR ev hev).1.trans hsC_2, (hEvR ev hev).2⟩
  · have hbr : ¬((sB.reg 15#5).toNat < (sB.reg 14#5).toNat) := by
      rw [hsB_15, hsA_13, hsB_14, hsA_14, hsA_10, hsA_mem]; exact hlt1
    have hsC_eq : sC = cpuAdvance sB 4 := by rw [hsC_def]; simp [cpuStep, hbr]
    have hagC : StateAgrees canRead mC sC := by simpa [hsC_eq, hbr] using hagC
    have hsC_pc : sC.pc = cBase + BitVec.ofNat 64 0x2e := by
      rw [hsC_eq, cpuAdvance_pc, hsB_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsC_mem : sC.mem = s0.mem := by rw [hsC_eq, cpuAdvance_mem, hsB_mem, hsA_mem]
    have hsC_cMem : ∀ i < 114, sC.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsC_mem] using hMem
    have hsC_1 : sC.reg 1#5 = s0.reg 1#5 := by rw [hsC_eq, cpuAdvance_reg, hsB_1, hsA_1]
    have hsC_2 : sC.reg 2#5 = s0.reg 2#5 := by rw [hsC_eq, cpuAdvance_reg, hsB_2, hsA_2]
    have hsC_10 : sC.reg 10#5 = s0.reg 10#5 := by rw [hsC_eq, cpuAdvance_reg, hsB_10, hsA_10]
    have hsC_11 : sC.reg 11#5 = s0.reg 11#5 := by rw [hsC_eq, cpuAdvance_reg, hsB_11, hsA_11]
    have hsC_12 : sC.reg 12#5 = s0.reg 12#5 := by rw [hsC_eq, cpuAdvance_reg, hsB_12, hsA_12]
    have hsC_13 : sC.reg 13#5 = s0.reg 13#5 := by rw [hsC_eq, cpuAdvance_reg, hsB_13, hsA_13]
    have hsC_pr : ∀ r ∈ lp64dPreservedRegs, sC.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hsC_eq, cpuAdvance_reg, hsB_pr r hr, hsA_pr r hr]
    obtain ⟨mD, hmD, hbD, hagD⟩ := c_step_add mC sC cBase 0x2e (by decide) (by decide)
      0x00c582b3#32 cw_2e c_not_rvc_2e 12#5 11#5 5#5 i_add_5 rfl (c_dec_add_5 mC hbC)
      hagC hbC hwinBase hBase4 hsC_cMem hImgRead hPad114 hPad115 hsC_pc
    obtain ⟨sD, hsD_def⟩ : ∃ sD, sD = cpuStep sC i_add_5 := ⟨_, rfl⟩
    have hsD_eq : sD = cpuPut (cpuAdvance sC 4) 5#5 (sC.reg 11#5 + sC.reg 12#5) := by rw [hsD_def]; rfl
    rw [← hsD_eq] at hagD
    have hsD_pc : sD.pc = cBase + BitVec.ofNat 64 0x32 := by
      rw [hsD_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by decide) hsC_pc
    have hsD_mem : sD.mem = s0.mem := by rw [hsD_eq, cpuPut_mem, cpuAdvance_mem, hsC_mem]
    have hsD_cMem : ∀ i < 114, sD.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsD_mem] using hMem
    have hsD_1 : sD.reg 1#5 = s0.reg 1#5 := by rw [hsD_eq, cpuPut_reg]; simp [hsC_1]
    have hsD_2 : sD.reg 2#5 = s0.reg 2#5 := by rw [hsD_eq, cpuPut_reg]; simp [hsC_2]
    have hsD_5 : sD.reg 5#5 = s0.reg 11#5 + s0.reg 12#5 := by rw [hsD_eq, cpuPut_reg_eq _ (by decide), hsC_11, hsC_12]
    have hsD_10 : sD.reg 10#5 = s0.reg 10#5 := by rw [hsD_eq, cpuPut_reg]; simp [hsC_10]
    have hsD_11 : sD.reg 11#5 = s0.reg 11#5 := by rw [hsD_eq, cpuPut_reg]; simp [hsC_11]
    have hsD_12 : sD.reg 12#5 = s0.reg 12#5 := by rw [hsD_eq, cpuPut_reg]; simp [hsC_12]
    have hsD_13 : sD.reg 13#5 = s0.reg 13#5 := by rw [hsD_eq, cpuPut_reg]; simp [hsC_13]
    have hsD_pr : ∀ r ∈ lp64dPreservedRegs, sD.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; have hne := lp64d_preserved_ne hr
      rw [hsD_eq, cpuPut_reg_ne _ hne.1 hne.2.1, cpuAdvance_reg, hsC_pr r hr]
    have hbltu2_imm : (56#13 : BitVec 13).signExtend 64 = 56#64 := by decide
    obtain ⟨mE, hmE, hbE, hagE⟩ := c_step_bltu mD sD cBase 0x32 (by decide) (by decide)
      0x02b2ec63#32 cw_32 c_not_rvc_32 56#13 11#5 5#5 56#64 hbltu2_imm (by decide)
      i_bltu_5_11 rfl (c_dec_bltu_5_11 mD hbD) hagD hbD hwinBase hBase4 hsD_cMem hImgRead hPad114 hPad115 hsD_pc
    obtain ⟨sE, hsE_def⟩ : ∃ sE, sE = cpuStep sD i_bltu_5_11 := ⟨_, rfl⟩
    have hBrCD : CBridge canRead m0 s0 mD sD (((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) :=
      cBridge_trans (cBridge_trans hBrAB (cBridge_single (by simp) hmC hsC_def hagC))
        (cBridge_single (by simp) hmD hsD_def hagD)
    have hLenA' : evsA.length = m1_tr.2.1 := hLenA
    have hAccA' : evsA.flatMap Event.accesses = m1_tr.2.2 := hAccA
    have hLenB' : evsB.length = d1.2.1 := by
      dsimp only [d1]; rw [hsA_10, hsA_mem, hsA_13] at hLenB; exact hLenB
    have hAccB' : evsB.flatMap Event.accesses = d1.2.2 := by
      dsimp only [d1]; rw [hsA_10, hsA_mem, hsA_13] at hAccB; exact hAccB
    by_cases hlt2 : (s0.reg 11#5 + s0.reg 12#5).toNat < (s0.reg 11#5).toNat
    · have hbr2 : (sD.reg 5#5).toNat < (sD.reg 11#5).toNat := by rw [hsD_5, hsD_11]; exact hlt2
      have hsE_eq : sE = { sD with pc := sD.pc + 56#64 } := by rw [hsE_def]; simp [cpuStep, hbr2, hbltu2_imm]
      have hagE : StateAgrees canRead mE sE := by simpa [hsE_eq, hbr2] using hagE
      have hsE_pc : sE.pc = cBase + BitVec.ofNat 64 0x6a := by
        rw [hsE_eq, hsD_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsE_mem : sE.mem = s0.mem := by rw [hsE_eq, hsD_mem]
      have hsE_cMem : ∀ i < 114, sE.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsE_mem] using hMem
      have hsE_1 : sE.reg 1#5 = s0.reg 1#5 := by rw [hsE_eq]; change sD.reg 1#5 = s0.reg 1#5; exact hsD_1
      have hsE_2 : sE.reg 2#5 = s0.reg 2#5 := by rw [hsE_eq]; change sD.reg 2#5 = s0.reg 2#5; exact hsD_2
      have hsE_pr : ∀ r ∈ lp64dPreservedRegs, sE.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hsE_eq]; change sD.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r); exact hsD_pr r hr
      obtain ⟨m_ret, s_ret, evsR, hCR, hbR, hagR, hsR_pc, hsR_mem, hsR_1, hsR_10, hsR_pr, hLenR, hAccR, hEvR⟩ :=
        eval_c_ret cBase true mE sE hagE hbE hwinBase hBase4 hsE_cMem hImgRead hPad114 hPad115
          hsE_pc (by rw [hsE_1]; exact hra)
      have hBrE : CBridge canRead m0 s0 mE sE ((((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) ++ [mkEvent sD i_bltu_5_11]) :=
        cBridge_trans hBrCD (cBridge_single (by simp) hmE hsE_def hagE)
      have hinfo_eq : info = (m1_tr.2.1 + d1.2.1 + 5, m1_tr.2.2 ++ d1.2.2) := by
        dsimp only [info, cTraceInfo]
        change (if d1.1.toNat < m1_tr.1.toNat then _ else
          if (s0.reg 11#5 + s0.reg 12#5).toNat < (s0.reg 11#5).toNat then _ else _) =
          (m1_tr.2.1 + d1.2.1 + 5, m1_tr.2.2 ++ d1.2.2)
        simp only [eq_false hlt1, eq_true hlt2, ite_false, ite_true]; rfl
      refine ⟨m_ret, s_ret, ((((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) ++ [mkEvent sD i_bltu_5_11]) ++ evsR,
        cRBridge_prepend hBrE hCR, hbR, hagR,
        by rw [hsR_pc, hsE_1], by rw [hsR_mem, hsE_mem], by rw [hsR_1, hsE_1],
        Or.inl (by simpa using hsR_10),
        fun r hr => by rw [hsR_pr r hr, hsE_pr r hr], ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, hLenA', hLenB', hLenR, hinfo_eq]
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          mkEvent, dataAccessesAt, hAccA', hAccB', hAccR, hinfo_eq, List.append_nil]
      · intro ev hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (((((hev | hev) | rfl) | rfl) | rfl) | hev)
        · exact hEvA ev hev
        · exact ⟨(hEvB ev hev).1.trans hsA_2, (hEvB ev hev).2⟩
        · exact ⟨by change sB.reg 2#5 = s0.reg 2#5; rw [hsB_2, hsA_2], rfl⟩
        · exact ⟨hsC_2, rfl⟩
        · exact ⟨hsD_2, rfl⟩
        · exact ⟨(hEvR ev hev).1.trans hsE_2, (hEvR ev hev).2⟩
    · have hbr2 : ¬((sD.reg 5#5).toNat < (sD.reg 11#5).toNat) := by rw [hsD_5, hsD_11]; exact hlt2
      have hsE_eq : sE = cpuAdvance sD 4 := by rw [hsE_def]; simp [cpuStep, hbr2]
      have hagE : StateAgrees canRead mE sE := by simpa [hsE_eq, hbr2] using hagE
      have hsE_pc : sE.pc = cBase + BitVec.ofNat 64 0x36 := by
        rw [hsE_eq, cpuAdvance_pc, hsD_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsE_mem : sE.mem = s0.mem := by rw [hsE_eq, cpuAdvance_mem, hsD_mem]
      have hsE_cMem : ∀ i < 114, sE.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsE_mem] using hMem
      have hsE_1 : sE.reg 1#5 = s0.reg 1#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_1]
      have hsE_2 : sE.reg 2#5 = s0.reg 2#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_2]
      have hsE_5 : sE.reg 5#5 = s0.reg 11#5 + s0.reg 12#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_5]
      have hsE_10 : sE.reg 10#5 = s0.reg 10#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_10]
      have hsE_11 : sE.reg 11#5 = s0.reg 11#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_11]
      have hsE_12 : sE.reg 12#5 = s0.reg 12#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_12]
      have hsE_13 : sE.reg 13#5 = s0.reg 13#5 := by rw [hsE_eq, cpuAdvance_reg, hsD_13]
      have hsE_pr : ∀ r ∈ lp64dPreservedRegs, sE.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hsE_eq, cpuAdvance_reg, hsD_pr r hr]
      obtain ⟨mF, hmF, hbF, hagF⟩ := c_step_c_addi_5 mE sE cBase hagE hbE hwinBase hBase4 hsE_cMem
        hImgRead hPad114 hPad115 hsE_pc
      obtain ⟨sF, hsF_def⟩ : ∃ sF, sF = cpuStep sE i_c_addi_5 := ⟨_, rfl⟩
      have hsF_eq : sF = cpuPut (cpuAdvance sE 2) 5#5 (sE.reg 5#5 + 1#64) := by rw [hsF_def]; rfl
      rw [← hsF_def] at hagF
      have hsF_pc : sF.pc = cBase + BitVec.ofNat 64 0x38 := by
        rw [hsF_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hwinBase (by decide) hsE_pc
      have hsF_mem : sF.mem = s0.mem := by rw [hsF_eq, cpuPut_mem, cpuAdvance_mem, hsE_mem]
      have hsF_cMem : ∀ i < 114, sF.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsF_mem] using hMem
      have hsF_1 : sF.reg 1#5 = s0.reg 1#5 := by rw [hsF_eq, cpuPut_reg]; simp [hsE_1]
      have hsF_2 : sF.reg 2#5 = s0.reg 2#5 := by rw [hsF_eq, cpuPut_reg]; simp [hsE_2]
      have hsF_5 : sF.reg 5#5 = s0.reg 11#5 + s0.reg 12#5 + 1#64 := by
        rw [hsF_eq, cpuPut_reg_eq _ (by decide), hsE_5]
      have hsF_10 : sF.reg 10#5 = s0.reg 10#5 := by rw [hsF_eq, cpuPut_reg]; simp [hsE_10]
      have hsF_11 : sF.reg 11#5 = s0.reg 11#5 := by rw [hsF_eq, cpuPut_reg]; simp [hsE_11]
      have hsF_12 : sF.reg 12#5 = s0.reg 12#5 := by rw [hsF_eq, cpuPut_reg]; simp [hsE_12]
      have hsF_13 : sF.reg 13#5 = s0.reg 13#5 := by rw [hsF_eq, cpuPut_reg]; simp [hsE_13]
      have hsF_pr : ∀ r ∈ lp64dPreservedRegs, sF.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hsF_eq, cpuPut_reg_ne _ hne.1 hne.2.1, cpuAdvance_reg, hsE_pr r hr]
      obtain ⟨mG, hmG, hbG, hagG⟩ := c_step_beq_5 mF sF cBase hagF hbF hwinBase hBase4 hsF_cMem
        hImgRead hPad114 hPad115 hsF_pc
      obtain ⟨sG, hsG_def⟩ : ∃ sG, sG = cpuStep sF i_beq_5 := ⟨_, rfl⟩
      rw [← hsG_def] at hagG
      have hsF_0 : sF.reg 0#5 = 0#64 := rfl
      have hBrEF : CBridge canRead m0 s0 mF sF (((((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) ++ [mkEvent sD i_bltu_5_11]) ++ [mkEvent sE i_c_addi_5]) :=
        cBridge_trans (cBridge_trans hBrCD (cBridge_single (by simp) hmE hsE_def hagE)) (cBridge_single (by simp) hmF hsF_def hagF)
      by_cases heqz : s0.reg 11#5 + s0.reg 12#5 + 1#64 = 0#64
      · have hbr3 : sF.reg 5#5 = sF.reg 0#5 := by rw [hsF_5, hsF_0]; exact heqz
        have hsG_eq : sG = { sF with pc := sF.pc + 50#64 } := by rw [hsG_def]; simp [cpuStep, hbr3]
        have hsG_pc : sG.pc = cBase + BitVec.ofNat 64 0x6a := by
          rw [hsG_eq, hsF_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hsG_mem : sG.mem = s0.mem := by rw [hsG_eq, hsF_mem]
        have hsG_cMem : ∀ i < 114, sG.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsG_mem] using hMem
        have hsG_1 : sG.reg 1#5 = s0.reg 1#5 := by rw [hsG_eq]; change sF.reg 1#5 = s0.reg 1#5; exact hsF_1
        have hsG_2 : sG.reg 2#5 = s0.reg 2#5 := by rw [hsG_eq]; change sF.reg 2#5 = s0.reg 2#5; exact hsF_2
        have hsG_pr : ∀ r ∈ lp64dPreservedRegs, sG.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hsG_eq]; change sF.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r); exact hsF_pr r hr
        obtain ⟨m_ret, s_ret, evsR, hCR, hbR, hagR, hsR_pc, hsR_mem, hsR_1, hsR_10, hsR_pr, hLenR, hAccR, hEvR⟩ :=
          eval_c_ret cBase true mG sG hagG hbG hwinBase hBase4 hsG_cMem hImgRead hPad114 hPad115
            hsG_pc (by rw [hsG_1]; exact hra)
        have hBrG : CBridge canRead m0 s0 mG sG ((((((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) ++ [mkEvent sD i_bltu_5_11]) ++ [mkEvent sE i_c_addi_5]) ++ [mkEvent sF i_beq_5]) :=
          cBridge_trans hBrEF (cBridge_single (by simp) hmG hsG_def hagG)
        have hinfo_eq : info = (m1_tr.2.1 + d1.2.1 + 7, m1_tr.2.2 ++ d1.2.2) := by
          dsimp only [info, cTraceInfo]
          change (if d1.1.toNat < m1_tr.1.toNat then _ else
            if (s0.reg 11#5 + s0.reg 12#5).toNat < (s0.reg 11#5).toNat then _ else
            if s0.reg 11#5 + s0.reg 12#5 + 1#64 = 0#64 then _ else _) =
            (m1_tr.2.1 + d1.2.1 + 7, m1_tr.2.2 ++ d1.2.2)
          simp only [eq_false hlt1, eq_false hlt2, eq_true heqz, ite_false, ite_true]; rfl
        refine ⟨m_ret, s_ret, ((((((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) ++ [mkEvent sD i_bltu_5_11]) ++ [mkEvent sE i_c_addi_5]) ++ [mkEvent sF i_beq_5]) ++ evsR,
          cRBridge_prepend hBrG hCR, hbR, hagR,
          by rw [hsR_pc, hsG_1], by rw [hsR_mem, hsG_mem], by rw [hsR_1, hsG_1],
          Or.inl (by simpa using hsR_10),
          fun r hr => by rw [hsR_pr r hr, hsG_pr r hr], ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, hLenA', hLenB', hLenR, hinfo_eq]
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            mkEvent, dataAccessesAt, hAccA', hAccB', hAccR, hinfo_eq, List.append_nil]
        · intro ev hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with ((((((hev | hev) | rfl) | rfl) | rfl) | rfl) | rfl) | hev
          · exact hEvA ev hev
          · exact ⟨(hEvB ev hev).1.trans hsA_2, (hEvB ev hev).2⟩
          · exact ⟨by change sB.reg 2#5 = s0.reg 2#5; rw [hsB_2, hsA_2], rfl⟩
          · exact ⟨hsC_2, rfl⟩
          · exact ⟨hsD_2, rfl⟩
          · exact ⟨hsE_2, rfl⟩
          · exact ⟨hsF_2, rfl⟩
          · exact ⟨(hEvR ev hev).1.trans hsG_2, (hEvR ev hev).2⟩
      · have hbr3 : ¬(sF.reg 5#5 = sF.reg 0#5) := by rw [hsF_5, hsF_0]; exact heqz
        have hsG_eq : sG = cpuAdvance sF 4 := by rw [hsG_def]; simp [cpuStep, hbr3]
        have hsG_pc : sG.pc = cBase + BitVec.ofNat 64 0x3c := by
          rw [hsG_eq, cpuAdvance_pc, hsF_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hsG_mem : sG.mem = s0.mem := by rw [hsG_eq, cpuAdvance_mem, hsF_mem]
        have hsG_cMem : ∀ i < 114, sG.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsG_mem] using hMem
        have hsG_1 : sG.reg 1#5 = s0.reg 1#5 := by rw [hsG_eq, cpuAdvance_reg, hsF_1]
        have hsG_2 : sG.reg 2#5 = s0.reg 2#5 := by rw [hsG_eq, cpuAdvance_reg, hsF_2]
        have hsG_5 : sG.reg 5#5 = s0.reg 11#5 + s0.reg 12#5 + 1#64 := by rw [hsG_eq, cpuAdvance_reg, hsF_5]
        have hsG_10 : sG.reg 10#5 = s0.reg 10#5 := by rw [hsG_eq, cpuAdvance_reg, hsF_10]
        have hsG_13 : sG.reg 13#5 = s0.reg 13#5 := by rw [hsG_eq, cpuAdvance_reg, hsF_13]
        have hsG_pr : ∀ r ∈ lp64dPreservedRegs, sG.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hsG_eq, cpuAdvance_reg, hsF_pr r hr]
        obtain ⟨mH, sH, evsH, hBrH, hbH, hagH, hsH_pc, hsH_mem, hsH_1, hsH_2, hsH_10, _, _, hsH_13, hsH_14,
            hsH_pr, hLenH, hAccH, hEvH⟩ :=
          eval_c_mulsat cBase 0x3c (Or.inr rfl) 5#5 rfl mG sG hagG hbG hwinBase hBase4 hsG_cMem hImgRead hPad114 hPad115
            (by rw [hsG_10]; exact hDurOk.1) (by rw [hsG_10]; exact hDurOk.2.1) (by rw [hsG_10]; exact hDurOk.2.2)
            (by rw [hsG_10]; exact hGenOk.1) (by rw [hsG_10]; exact hGenOk.2.1) (by rw [hsG_10]; exact hGenOk.2.2) hsG_pc
        have hsH_cMem : ∀ i < 114, sH.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsH_mem, hsG_mem] using hMem
        have hsH_pc' : sH.pc = cBase + BitVec.ofNat 64 0x58 := by rw [hsH_pc]
        obtain ⟨mI, sI, evsI, hBrI, hbI, hagI, hsI_pc, hsI_mem, hsI_1, hsI_2, hsI_10, _, _, hsI_13, hsI_14,
            hsI_15, hsI_pr, hLenI, hAccI, hEvI⟩ :=
          eval_c_dispadd cBase 0x58 (Or.inr rfl) 14#5 rfl mH sH hagH hbH hwinBase hBase4 hsH_cMem hImgRead hPad114 hPad115
            (by rw [hsH_10, hsG_10]; exact hDispOk.1) (by rw [hsH_10, hsG_10]; exact hDispOk.2.1)
            (by rw [hsH_10, hsG_10]; exact hDispOk.2.2) hsH_pc'
        have hsI_cMem : ∀ i < 114, sI.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsI_mem, hsH_mem, hsG_mem] using hMem
        have hbltu3_imm : (8#13 : BitVec 13).signExtend 64 = 8#64 := by decide
        obtain ⟨mJ, hmJ, hbJ, hagJ⟩ := c_step_bltu mI sI cBase 0x66 (by decide) (by decide)
          0x00d7e463#32 cw_66 c_not_rvc_66 8#13 13#5 15#5 8#64 hbltu3_imm (by decide)
          i_bltu_15_13 rfl (c_dec_bltu_15_13 mI hbI) hagI hbI hwinBase hBase4 hsI_cMem hImgRead hPad114 hPad115 hsI_pc
        obtain ⟨sJ, hsJ_def⟩ : ∃ sJ, sJ = cpuStep sI i_bltu_15_13 := ⟨_, rfl⟩
        have hBrG : CBridge canRead m0 s0 mG sG ((((((evsA ++ evsB) ++ [mkEvent sB i_bltu_15_14]) ++ [mkEvent sC i_add_5]) ++ [mkEvent sD i_bltu_5_11]) ++ [mkEvent sE i_c_addi_5]) ++ [mkEvent sF i_beq_5]) :=
          cBridge_trans hBrEF (cBridge_single (by simp) hmG hsG_def hagG)
        have hBrI : CBridge canRead m0 s0 mI sI _ := cBridge_trans hBrG (cBridge_trans hBrH hBrI)
        have hsI_1_eq : sI.reg 1#5 = s0.reg 1#5 := by rw [hsI_1, hsH_1, hsG_1]
        have hsI_2_eq : sI.reg 2#5 = s0.reg 2#5 := by rw [hsI_2, hsH_2, hsG_2]
        have hsI_mem_eq : sI.mem = s0.mem := by rw [hsI_mem, hsH_mem, hsG_mem]
        have hsI_pr_eq : ∀ r ∈ lp64dPreservedRegs, sI.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hsI_pr r hr, hsH_pr r hr, hsG_pr r hr]
        let m2_tr := cMulSatTrace (s0.reg 10#5) (s0.reg 11#5 + s0.reg 12#5 + 1#64) dur gen
        let d2_tr := cDispAddTrace (s0.reg 10#5) m2_tr.1 disp
        have hinfo_eq : info = (m1_tr.2.1 + d1.2.1 + m2_tr.2.1 + d2_tr.2.1 + 8,
            m1_tr.2.2 ++ d1.2.2 ++ m2_tr.2.2 ++ d2_tr.2.2) := by
          dsimp only [info, cTraceInfo]
          change (if d1.1.toNat < m1_tr.1.toNat then _ else
            if (s0.reg 11#5 + s0.reg 12#5).toNat < (s0.reg 11#5).toNat then _ else
            if s0.reg 11#5 + s0.reg 12#5 + 1#64 = 0#64 then _ else _) =
            (m1_tr.2.1 + d1.2.1 + m2_tr.2.1 + d2_tr.2.1 + 8, m1_tr.2.2 ++ d1.2.2 ++ m2_tr.2.2 ++ d2_tr.2.2)
          simp only [eq_false hlt1, eq_false hlt2, eq_false heqz, ite_false]; rfl
        have hLenH' : evsH.length = m2_tr.2.1 := by simpa [hsG_10, hsG_5, hsG_mem, m2_tr] using hLenH
        have hAccH' : evsH.flatMap Event.accesses = m2_tr.2.2 := by simpa [hsG_10, hsG_5, hsG_mem, m2_tr] using hAccH
        have hsH_14' : sH.reg 14#5 = m2_tr.1 := by simpa [hsG_10, hsG_5, hsG_mem, m2_tr] using hsH_14
        have hLenI' : evsI.length = d2_tr.2.1 := by simpa [hsH_10, hsG_10, hsH_14', hsH_mem, hsG_mem, d2_tr] using hLenI
        have hAccI' : evsI.flatMap Event.accesses = d2_tr.2.2 := by simpa [hsH_10, hsG_10, hsH_14', hsH_mem, hsG_mem, d2_tr] using hAccI
        by_cases hlt3 : (sI.reg 15#5).toNat < (sI.reg 13#5).toNat
        · have hsJ_eq : sJ = { sI with pc := sI.pc + 8#64 } := by rw [hsJ_def]; simp [cpuStep, hlt3, hbltu3_imm]
          have hagJ : StateAgrees canRead mJ sJ := by simpa [hsJ_eq, hlt3] using hagJ
          have hBrJ : CBridge canRead m0 s0 mJ sJ _ := cBridge_trans hBrI (cBridge_single (by simp) hmJ hsJ_def hagJ)
          have hsJ_pc : sJ.pc = cBase + BitVec.ofNat 64 0x6e := by
            rw [hsJ_eq, hsI_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hsJ_mem : sJ.mem = s0.mem := by rw [hsJ_eq, hsI_mem_eq]
          have hsJ_cMem : ∀ i < 114, sJ.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsJ_mem] using hMem
          have hsJ_1 : sJ.reg 1#5 = s0.reg 1#5 := by rw [hsJ_eq]; change sI.reg 1#5 = s0.reg 1#5; exact hsI_1_eq
          have hsJ_2 : sJ.reg 2#5 = s0.reg 2#5 := by rw [hsJ_eq]; change sI.reg 2#5 = s0.reg 2#5; exact hsI_2_eq
          have hsJ_pr : ∀ r ∈ lp64dPreservedRegs, sJ.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hsJ_eq]; change sI.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r); exact hsI_pr_eq r hr
          obtain ⟨m_ret, s_ret, evsR, hCR, hbR, hagR, hsR_pc, hsR_mem, hsR_1, hsR_10, hsR_pr, hLenR, hAccR, hEvR⟩ :=
            eval_c_ret cBase false mJ sJ hagJ hbJ hwinBase hBase4 hsJ_cMem hImgRead hPad114 hPad115
              hsJ_pc (by rw [hsJ_1]; exact hra)
          refine ⟨m_ret, s_ret, _ ++ evsR, cRBridge_prepend hBrJ hCR, hbR, hagR,
            by rw [hsR_pc, hsJ_1], by rw [hsR_mem, hsJ_mem], by rw [hsR_1, hsJ_1],
            Or.inr (by simpa using hsR_10),
            fun r hr => by rw [hsR_pr r hr, hsJ_pr r hr], ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton, hLenA', hLenB', hLenH', hLenI', hLenR, hinfo_eq]; omega
          · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              mkEvent, dataAccessesAt, hAccA', hAccB', hAccH', hAccI', hAccR, hinfo_eq, List.append_nil]
            simp only [List.append_assoc]
          · intro ev hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with ((((((((hev | hev) | rfl) | rfl) | rfl) | rfl) | rfl) | (hev | hev)) | rfl) | hev
            · exact hEvA ev hev
            · exact ⟨(hEvB ev hev).1.trans hsA_2, (hEvB ev hev).2⟩
            · exact ⟨by change sB.reg 2#5 = s0.reg 2#5; rw [hsB_2, hsA_2], rfl⟩
            · exact ⟨hsC_2, rfl⟩
            · exact ⟨hsD_2, rfl⟩
            · exact ⟨hsE_2, rfl⟩
            · exact ⟨hsF_2, rfl⟩
            · exact ⟨(hEvH ev hev).1.trans hsG_2, (hEvH ev hev).2⟩
            · exact ⟨(hEvI ev hev).1.trans (hsH_2.trans hsG_2), (hEvI ev hev).2⟩
            · exact ⟨hsI_2_eq, rfl⟩
            · exact ⟨(hEvR ev hev).1.trans hsJ_2, (hEvR ev hev).2⟩
        · have hsJ_eq : sJ = cpuAdvance sI 4 := by rw [hsJ_def]; simp [cpuStep, hlt3]
          have hagJ : StateAgrees canRead mJ sJ := by simpa [hsJ_eq, hlt3] using hagJ
          have hBrJ : CBridge canRead m0 s0 mJ sJ _ := cBridge_trans hBrI (cBridge_single (by simp) hmJ hsJ_def hagJ)
          have hsJ_pc : sJ.pc = cBase + BitVec.ofNat 64 0x6a := by
            rw [hsJ_eq, cpuAdvance_pc, hsI_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hsJ_mem : sJ.mem = s0.mem := by rw [hsJ_eq, cpuAdvance_mem, hsI_mem_eq]
          have hsJ_cMem : ∀ i < 114, sJ.mem (cBase + BitVec.ofNat 64 i) = cByte i := by simpa [hsJ_mem] using hMem
          have hsJ_1 : sJ.reg 1#5 = s0.reg 1#5 := by rw [hsJ_eq, cpuAdvance_reg, hsI_1_eq]
          have hsJ_2 : sJ.reg 2#5 = s0.reg 2#5 := by rw [hsJ_eq, cpuAdvance_reg, hsI_2_eq]
          have hsJ_pr : ∀ r ∈ lp64dPreservedRegs, sJ.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
            intro r hr; rw [hsJ_eq, cpuAdvance_reg, hsI_pr_eq r hr]
          obtain ⟨m_ret, s_ret, evsR, hCR, hbR, hagR, hsR_pc, hsR_mem, hsR_1, hsR_10, hsR_pr, hLenR, hAccR, hEvR⟩ :=
            eval_c_ret cBase true mJ sJ hagJ hbJ hwinBase hBase4 hsJ_cMem hImgRead hPad114 hPad115
              hsJ_pc (by rw [hsJ_1]; exact hra)
          refine ⟨m_ret, s_ret, _ ++ evsR, cRBridge_prepend hBrJ hCR, hbR, hagR,
            by rw [hsR_pc, hsJ_1], by rw [hsR_mem, hsJ_mem], by rw [hsR_1, hsJ_1],
            Or.inl (by simpa using hsR_10),
            fun r hr => by rw [hsR_pr r hr, hsJ_pr r hr], ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton, hLenA', hLenB', hLenH', hLenI', hLenR, hinfo_eq]; omega
          · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              mkEvent, dataAccessesAt, hAccA', hAccB', hAccH', hAccI', hAccR, hinfo_eq, List.append_nil]
            simp only [List.append_assoc]
          · intro ev hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with ((((((((hev | hev) | rfl) | rfl) | rfl) | rfl) | rfl) | (hev | hev)) | rfl) | hev
            · exact hEvA ev hev
            · exact ⟨(hEvB ev hev).1.trans hsA_2, (hEvB ev hev).2⟩
            · exact ⟨by change sB.reg 2#5 = s0.reg 2#5; rw [hsB_2, hsA_2], rfl⟩
            · exact ⟨hsC_2, rfl⟩
            · exact ⟨hsD_2, rfl⟩
            · exact ⟨hsE_2, rfl⟩
            · exact ⟨hsF_2, rfl⟩
            · exact ⟨(hEvH ev hev).1.trans hsG_2, (hEvH ev hev).2⟩
            · exact ⟨(hEvI ev hev).1.trans (hsH_2.trans hsG_2), (hEvI ev hev).2⟩
            · exact ⟨hsI_2_eq, rfl⟩
            · exact ⟨(hEvR ev hev).1.trans hsJ_2, (hEvR ev hev).2⟩

/-! ## Callee Contract Adapter & Full Function Evaluation -/

private theorem invoke_iwsr_equal {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {m' : Lantern.Reference.Memory} {aC : IsWithinSlotRange.Args} {cBase : Addr}
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEntC : IsWithinSlotRange.spec.entry m' aC)
    (hStoreEq : aC.store = a.store)
    (mC : SailMachine) (sC : CPU)
    (hPlacedC : Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase sC)
    (hPad114 : e.canRead (cBase + 114#64) 1 = true) (hPad115 : e.canRead (cBase + 115#64) 1 = true)
    (hImgReadC : ∀ p, Within cBase.toNat 114 p → e.canRead p 1 = true)
    (hAllRW : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hBoardC : ScalarBoard mC) (hViewC : StateAgrees e.canRead mC sC)
    (hMemC : ∀ p, sC.mem p = m' p)
    (hpcC : sC.pc = cBase)
    (ha0C : sC.reg 10#5 = addr aC.store) (ha1C : sC.reg 11#5 = BitVec.ofNat 64 aC.slot)
    (ha2C : sC.reg 12#5 = BitVec.ofNat 64 aC.slot_range) (ha3C : sC.reg 13#5 = BitVec.ofNat 64 aC.current_time_ms)
    (hspAl : (sC.reg 2#5).toNat % 16 = 0)
    (hspRAM : 0x80000000 ≤ (sC.reg 2#5).toNat ∧ (sC.reg 2#5).toNat ≤ 0x100000000)
    (hraEven : (sC.reg 1#5).toNat % 2 = 0)
    (m_ret : SailMachine) (s_ret : CPU) (evsC : List Event)
    (hWalkC : Lantern.RISCV64.lantern_is_within_slot_range.SailWalk e.canRead mC sC m_ret s_ret evsC) :
    (s_ret.reg 10#5).toNat = IsWithinSlotRange.expectedFlag m' aC := by
  let eC : Env :=
    { sail := mC
      cpu := sC
      base := cBase
      textBytes := 114
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees e.canRead mC sC
      board := ScalarBoard mC
      placed := Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase sC ∧
        e.canRead (cBase + 114#64) 1 = true ∧ e.canRead (cBase + 115#64) 1 = true
      imageRead := ∀ p, Within cBase.toNat 114 p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.RISCV64.lantern_is_within_slot_range.SailWalk e.canRead }
  have hHasImgC : Lantern.RISCV64.lantern_is_within_slot_range.HasImage eC ⟨none, .mainnet, some .fulu, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hAllRW, rfl⟩
  have hFixC : Lantern.RISCV64.lantern_is_within_slot_range.fixEnv eC :=
    ⟨⟨none, .mainnet, some .fulu, 0⟩, by simp [Lantern.Models.RISCV64.lantern_is_within_slot_range.variants], hHasImgC⟩
  have hAdmC : Lantern.RISCV64.lantern_is_within_slot_range.machine.admissible eC m' aC := by
    refine ⟨hFixC, ?_⟩
    refine
      { board := hBoardC
        view := hViewC
        placed := ⟨hPlacedC, hPad114, hPad115⟩
        imageRead := hImgReadC
        memory := hMemC
        pc := by change sC.pc = cBase + BitVec.ofNat 64 0; simpa using hpcC
        argCount := by simp [IsWithinSlotRange.argsList]
        argRegs := fun i hi => by
          simp only [IsWithinSlotRange.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
          · simpa [IsWithinSlotRange.argsList, addr] using ha0C
          · simpa [IsWithinSlotRange.argsList] using ha1C
          · simpa [IsWithinSlotRange.argsList] using ha2C
          · simpa [IsWithinSlotRange.argsList] using ha3C
        argFit := fun x hx => by
          simp only [IsWithinSlotRange.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · have := hEntC.2.1; unfold Fits STORE_FIXED IsWithinSlotRange.STORE_CONFIG CONFIG_SIZE at this
            rw [hStoreEq] at this; omega
          · exact hEntC.2.2.1
          · exact hEntC.2.2.2.1
          · exact hEntC.2.2.2.2.1
        spAligned := hspAl
        stackBound := rfl
        stackRAM := by have h0 : IsWithinSlotRange.spec.stackBound Models.Isa.riscv64 m' aC = 0 := rfl; rw [h0]; omega
        raEven := hraEven
        stackApart := fun p hp => by simp [eC, stack] at hp; omega
        dataApart := fun p hp => by cases hp
        stackPerm := fun p hp => by simp [eC, stack] at hp; omega
        readPerm := fun p hp => by
          have hst : IsWithinSlotRange.spec.readable m' aC p := hp
          have hsub : Within aC.store STORE_FIXED p := hst
          rw [hStoreEq] at hsub
          exact hAdm.readPerm p hsub
        writePerm := fun p hp => by cases hp }
  have hCEq := Lantern.RISCV64.lantern_is_within_slot_range.equal eC m' aC hEntC hAdmC
  have hCExec : Lantern.RISCV64.lantern_is_within_slot_range.machine.exec eC ⟨m_ret, s_ret⟩
      (Contract.project eC s_ret evsC) := ⟨evsC, hWalkC, rfl⟩
  simpa [IsWithinSlotRange.spec, Contract.project] using
    (hCEq.2 ⟨m_ret, s_ret⟩ (Contract.project eC s_ret evsC) hCExec).1.result.2

private theorem u64At_readable_eq {e : Env} {m1 m2 : Lantern.Reference.Memory} {off : Nat}
    (_hfit : Fits off 8) (hSub : ∀ j < 8, ¬stack e (addr (off + j)))
    (hMem : ∀ q, ¬stack e q → m2 q = m1 q) :
    u64At m2 off = u64At m1 off := by
  unfold u64At
  suffices ∀ w k, k + w ≤ 8 → readLE m2 (off + k) w = readLE m1 (off + k) w by
    simpa using this 8 0 (by omega)
  intro w; induction w with
  | zero => intro _ _; rfl
  | succ w ih =>
    intro k hk; unfold readLE
    have hb : byteAt m2 (off + k) = byteAt m1 (off + k) := by
      have hm := hMem (addr (off + k)) (hSub k (by omega))
      simp [byteAt, hm]
    rw [hb, show off + k + 1 = off + (k + 1) from by omega, ih (k + 1) (by omega)]

private theorem cTraceInfo_of_mem {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hEnt : spec.entry m a) (mem : Lantern.Reference.Memory)
    (hOut : ∀ q, ¬stack e q → mem q = m q)
    (hApart : ∀ p, stack e p → ¬spec.readable m a p) :
    let dur := read64Mem mem (addr a.store + 416#64)
    let gen := read64Mem mem (addr a.store + 16#64)
    let disp := read64Mem mem (addr a.store + 640#64)
    dur = BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS)) ∧
    gen = BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS)) ∧
    disp = BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) := by
  have hFit := hEnt.2.1
  have hField : ∀ off, off + 8 ≤ STORE_FIXED →
      read64Mem mem (addr a.store + BitVec.ofNat 64 off) = BitVec.ofNat 64 (u64At m (a.store + off)) := by
    intro off hoff
    have ha : addr a.store + BitVec.ofNat 64 off = addr (a.store + off) := by
      apply BitVec.eq_of_toNat_eq
      have : a.store + off < 2 ^ 64 := by unfold Fits at hFit; omega
      simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [ha, read64Mem_eq_ofNat_u64At mem (a.store + off) (by unfold Fits at hFit ⊢; omega)]
    congr 1
    apply u64At_readable_eq (e := e) (by unfold Fits at hFit ⊢; omega)
    · intro j hj hst
      apply hApart _ hst
      change Within a.store STORE_FIXED (addr (a.store + off + j))
      have : a.store + off + j < 2 ^ 64 := by unfold Fits at hFit; omega
      unfold Within
      simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
      omega
    · exact hOut
  refine ⟨hField 416 (by decide), hField 16 (by decide), hField 640 (by decide)⟩

private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hWin : RAMWindow e.base fetchTextBytes) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true)
    (hPad48 : e.canRead (e.base + 48#64) 1 = true) (hPad49 : e.canRead (e.base + 49#64) 1 = true)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (hag0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 0x2a)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 48#64)
    (hpr0 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra_saved : read64Mem s0.mem (s0.reg 2#5 + 32#64) = e.cpu.reg 1#5)
    (hcode0 : ∀ i < 48, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    ∃ mf f evsEnd,
      SailDWalk e.canRead 0 m0 s0 mf f evsEnd ∧
      evsEnd.length = 3 ∧
      f.pc = e.cpu.reg 1#5 ∧
      f.reg 10#5 = s0.reg 10#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.mem = s0.mem ∧
      (∀ ev ∈ evsEnd, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      Contract.dataBytes e false evsEnd = [] ∧
      Contract.dataBytes e true evsEnd = [] ∧
      Contract.calls e evsEnd = [] := by
  have hBound : e.bound = 48 := hAdm.stackBound
  have hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hAdm.stackRAM
  have hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hAdm.spAligned
  have hPerm := hAdm.stackPerm
  have hSlot32 := ramWindow_stack_slot hBound hRam hSpAl 32 (by decide) (by decide)
  have hSpan32 := canReadSpan_stack_slot hBound hRam hPerm 32 (by decide)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_ldsp_at m0 s0 e.base hi1 lo1 hi2 lo2 hb0 hag0 hWin hBase4 hImgRead
    hPad48 hPad49 hcode0 0x2a (by decide) (by decide) (by decide) hpc0 0x7082#16 (by simp [linkedByte]; decide) 1#5 4#6 32#12 (by decide)
    (decLdsp 0x7082#16 4#6 1#5 m0 hb0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) (by decide) rfl
    (by rw [hsp0]; exact hSlot32.1) (by rw [hsp0]; exact hSlot32.2) (by rw [hsp0]; exact hSpan32) rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 inst2a := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance s0 2) 1#5 (read64Mem s0.mem (s0.reg 2#5 + 32#64)) := by
    rw [hs1_def]; rfl
  rw [← hs1_def] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2c := by
    rw [hs1_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hpc0
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_code : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs1_mem] using hcode0
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuPut_reg_eq _ (by decide), hra_saved]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs1_eq, cpuPut_reg]; simp [hsp0]
  have hs1_10 : s1.reg 10#5 = s0.reg 10#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 1 → r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne1 hne2
    have hne1' : BitVec.ofNat 5 r ≠ 1#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
    have hne0 := (lp64d_preserved_ne hr).1
    rw [hs1_eq, cpuPut_reg_ne _ hne0 hne1', cpuAdvance_reg]; exact hpr0 r hr hne2
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_2c m1 s1 e.base hi1 lo1 hi2 lo2 hb1 hag1 hWin hBase4 hImgRead
    hPad48 hPad49 hs1_code hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 inst2c := ⟨_, rfl⟩
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 2) 2#5 (s1.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) := by
    rw [hs2_def]; rfl
  rw [← hs2_def] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x2e := by
    rw [hs2_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs1_pc
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_code : ∀ i < 48, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs2_mem] using hcode0
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_1]
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuPut_reg_eq _ (by decide), hs1_2, show (0x030#12 : BitVec 12).signExtend 64 = 48#64 by decide,
      BitVec.sub_add_cancel]
  have hs2_10 : s2.reg 10#5 = s0.reg 10#5 := by rw [hs2_eq, cpuPut_reg]; simp [hs1_10]
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases h2 : r = 2
    · subst h2; exact hs2_2
    · by_cases h1 : r = 1
      · subst h1; exact hs2_1
      · have hne := lp64d_preserved_ne hr
        have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
          intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
        rw [hs2_eq, cpuPut_reg_ne _ hne.1 hne2, cpuAdvance_reg]; exact hs1_pr r hr h1 h2
  obtain ⟨mf, hm3, _, hag3⟩ := step_2e_jr m2 s2 e.base hi1 lo1 hi2 lo2 hb2 hag2 hWin hBase4 hImgRead
    hPad48 hPad49 hs2_code hs2_pc (by rw [hs2_1]; exact hAdm.raEven)
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep s2 instJr := ⟨_, rfl⟩
  rw [← hf_def] at hag3
  let evsEnd := [mkEvent s0 inst2a, mkEvent s1 inst2c, mkEvent s2 instJr]
  have hWalk : SailDWalk e.canRead 0 m0 s0 mf f evsEnd :=
    SailDWalk.step rfl rfl hm1 hs1_def hag1
      (SailDWalk.step rfl rfl hm2 hs2_def hag2
        (SailDWalk.done rfl hm3 hf_def hag3))
  have h48_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat ≤ 48 := by
    have ⟨hsub48, _, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl
    have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := by
      show (e.cpu.reg 2#5 - 48#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega
    rw [BitVec.toNat_sub_of_le hle, hsub48]; omega
  refine ⟨mf, f, evsEnd, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_def]; change s2.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
    rw [hs2_1]; exact mask1_eq_of_even_local _ hAdm.raEven
  · rw [hf_def]; exact hs2_10
  · intro r hr; rw [hf_def]; exact hs2_pr r hr
  · rw [hf_def]; exact hs2_mem
  · intro ev hev
    simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · change (e.cpu.reg 2#5 - s0.reg 2#5).toNat ≤ 48; rw [hsp0]; exact h48_le
    · change (e.cpu.reg 2#5 - s1.reg 2#5).toNat ≤ 48; rw [hs1_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s2.reg 2#5).toNat ≤ 48; rw [hs2_2, BitVec.sub_self]; decide
  · have hstk : ∀ j < 8, stack e ((s0.reg 2#5 + 32#64) + BitVec.ofNat 64 j) := fun j hj => by
      rw [hsp0]; exact within_stack48 hBound hRam 32 (by decide) j hj
    have hEmpty : ([⟨false, s0.reg 2#5 + 32#64, 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.mem_map,
        List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      simp [hstk j hj]
    rw [show Contract.dataBytes e false evsEnd =
        ([⟨false, s0.reg 2#5 + 32#64, 8⟩].flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (image e p)) by
        simp [evsEnd, Contract.dataBytes, mkEvent, dataAccessesAt], hEmpty]
  · simp [evsEnd, Contract.dataBytes, mkEvent, dataAccessesAt]
  · simp [evsEnd, Contract.calls, mkEvent, targetAt]

private theorem haw_nrvc (hi : BitVec 20) :
    isRVC (((auipcWord hi).extractLsb' 8 8).append ((auipcWord hi).extractLsb' 0 8)) = false := by
  have hlsb0 : (((auipcWord hi).extractLsb' 8 8).append ((auipcWord hi).extractLsb' 0 8)).extractLsb' 0 2 =
      (auipcWord hi).extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']; simp [hk, show k < 8 by omega]
  have h11 : (auipcWord hi).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, auipcWord_toNat, BitVec.toNat_ofNat]; omega
  unfold isRVC
  have hext : Sail.BitVec.extractLsb (((auipcWord hi).extractLsb' 8 8).append ((auipcWord hi).extractLsb' 0 8)) 1 0 = 3#2 := by
    change (((auipcWord hi).extractLsb' 8 8).append ((auipcWord hi).extractLsb' 0 8)).extractLsb' 0 2 = 3#2
    exact hlsb0.trans h11
  rw [hext]; rfl

private theorem hjw_nrvc (lo : BitVec 12) :
    isRVC (((jalrWord lo).extractLsb' 8 8).append ((jalrWord lo).extractLsb' 0 8)) = false := by
  have hlsb0 : (((jalrWord lo).extractLsb' 8 8).append ((jalrWord lo).extractLsb' 0 8)).extractLsb' 0 2 =
      (jalrWord lo).extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']; simp [hk, show k < 8 by omega]
  have h11 : (jalrWord lo).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, jalrWord_toNat, BitVec.toNat_ofNat]; omega
  unfold isRVC
  have hext : Sail.BitVec.extractLsb (((jalrWord lo).extractLsb' 8 8).append ((jalrWord lo).extractLsb' 0 8)) 1 0 = 3#2 := by
    change (((jalrWord lo).extractLsb' 8 8).append ((jalrWord lo).extractLsb' 0 8)).extractLsb' 0 2 = 3#2
    exact hlsb0.trans h11
  rw [hext]; rfl

private theorem eval_fn_prologue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (v : Variant) (_hv : v ∈ variants) (hImg : HasImage e v)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hEnt : spec.entry m a) :
    ∃ (cBase : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
      (m9 : SailMachine) (s9 : CPU) (evsPre : List Event),
      e.textBytes = 48 ∧ e.entryOffset = 0 ∧
      e.calleeName cBase = "lantern_is_within_slot_range" ∧
      (e.base + 34#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = cBase ∧
      RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      (∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true) ∧
      e.canRead (e.base + 48#64) 1 = true ∧ e.canRead (e.base + 49#64) 1 = true ∧
      Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase e.cpu ∧
      e.canRead (cBase + 114#64) 1 = true ∧ e.canRead (cBase + 115#64) 1 = true ∧
      (∀ p, Within cBase.toNat 114 p → e.canRead p 1 = true) ∧
      (∀ q, Within cBase.toNat 114 q → e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
      ScalarBoard m9 ∧ StateAgrees e.canRead m9 s9 ∧
      s9.pc = cBase ∧ s9.reg 1#5 = e.base + BitVec.ofNat 64 0x16 ∧ (s9.reg 1#5).toNat % 2 = 0 ∧
      s9.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s9.reg 10#5 = addr a.store ∧ s9.reg 11#5 = BitVec.ofNat 64 a.slot ∧
      s9.reg 12#5 = 0#64 ∧ s9.reg 13#5 = BitVec.ofNat 64 a.current_time_ms ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ q, ¬stack e q → s9.mem q = m q) ∧
      (∀ i < 48, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 32#64) = e.cpu.reg 1#5 ∧
      read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 0#64) = addr a.store ∧
      read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 8#64) = BitVec.ofNat 64 a.slot ∧
      read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 16#64) = BitVec.ofNat 64 a.current_time_ms ∧
      Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase s9 ∧
      (s9.reg 2#5).toNat % 16 = 0 ∧ (0x80000000 ≤ (s9.reg 2#5).toNat ∧ (s9.reg 2#5).toNat ≤ 0x100000000) ∧
      (∀ {mf f evsRest}, SailDWalk e.canRead 1 m9 s9 mf f evsRest →
        SailDWalk e.canRead 0 e.sail e.cpu mf f (evsPre ++ evsRest)) ∧
      evsPre.length = 9 ∧
      (∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      (∃ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat = 48) ∧
      Contract.dataBytes e false evsPre = [] ∧
      Contract.dataBytes e true evsPre = [] ∧
      Contract.calls e evsPre = ["lantern_is_within_slot_range"] := by
  rcases hImg with ⟨hText, hEntry, hBoardEq, hViewEq, hImgProp, hAllRW, _, _,
    cBase, hi1, hi2, lo1, lo2, hCallee, hAuipc1, hAuipc2, hPlacedProp, hPlacedC, hPad114, hPad115, hCProps⟩
  have hBoard : ScalarBoard e.sail := hBoardEq ▸ hAdm.board
  have hView : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hAdm.view
  have hPlaced0 : RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 48#64) 1 = true ∧ e.canRead (e.base + 49#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i :=
    hPlacedProp ▸ hAdm.placed
  have hWin := hPlaced0.1
  have hBase4 := hPlaced0.2.1
  have hPad48 := hPlaced0.2.2.1
  have hPad49 := hPlaced0.2.2.2.1
  have hCode0 : ∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i :=
    hPlaced0.2.2.2.2
  have hImgRead0 : ∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true := fun p hp =>
    (hImgProp ▸ hAdm.imageRead) p (by unfold image Within; rw [hText]; exact hp)
  have hImgReadC : ∀ p, Within cBase.toNat 114 p → e.canRead p 1 = true := fun p hp => (hCProps p hp).1
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntry]
  have hBound : e.bound = 48 := hAdm.stackBound
  have hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hAdm.stackRAM
  have hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hAdm.spAligned
  have hPerm := hAdm.stackPerm
  have ha0_0 : e.cpu.reg 10#5 = addr a.store := hAdm.argRegs 0 (by change 0 < 3; decide)
  have ha1_0 : e.cpu.reg 11#5 = BitVec.ofNat 64 a.slot := hAdm.argRegs 1 (by change 1 < 3; decide)
  have ha2_0 : e.cpu.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := hAdm.argRegs 2 (by change 2 < 3; decide)
  have hSlot32 := ramWindow_stack_slot hBound hRam hSpAl 32 (by decide) (by decide)
  have hSlot0  := ramWindow_stack_slot hBound hRam hSpAl 0  (by decide) (by decide)
  have hSlot8  := ramWindow_stack_slot hBound hRam hSpAl 8  (by decide) (by decide)
  have hSlot16 := ramWindow_stack_slot hBound hRam hSpAl 16 (by decide) (by decide)
  have hSpan0  := canReadSpan_stack_slot hBound hRam hPerm 0  (by decide)
  have hSpan8  := canReadSpan_stack_slot hBound hRam hPerm 8  (by decide)
  have hSpan16 := canReadSpan_stack_slot hBound hRam hPerm 16 (by decide)
  have h48_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat ≤ 48 := by
    have ⟨hsub48, _, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl
    have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := by
      show (e.cpu.reg 2#5 - 48#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega
    rw [BitVec.toNat_sub_of_le hle, hsub48]; omega
  have hStackSub : ∀ off, off + 8 ≤ 48 → (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat + 8 ≤ 2 ^ 64 := by
    intro off hoff
    have ⟨hsub, _, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- Prologue 0x00..0x12
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base hi1 lo1 hi2 lo2 hBoard hView hWin hBase4
    hImgRead0 hPad48 hPad49 hCode0 hPc0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu inst00 := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 - 48#64) := by
    rw [hs1_def]; change cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) = _
    rw [show (0xfd0#12 : BitVec 12).signExtend 64 = -48#64 by decide, BitVec.sub_eq_add_neg]
  rw [← hs1_def] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by rw [hs1_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hPc0
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuPut_mem, cpuAdvance_mem]
  have hs1_code : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs1_mem] using hCode0
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuPut_reg]; simp
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs1_eq, cpuPut_reg_eq _ (by decide)]
  have hs1_10 : s1.reg 10#5 = addr a.store := by rw [hs1_eq, cpuPut_reg]; simp [ha0_0]
  have hs1_11 : s1.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs1_eq, cpuPut_reg]; simp [ha1_0]
  have hs1_12 : s1.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs1_eq, cpuPut_reg]; simp [ha2_0]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    have hne2' : BitVec.ofNat 5 r ≠ 2#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    rw [hs1_eq, cpuPut_reg_ne _ hne.1 hne2', cpuAdvance_reg]
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_sdsp_at m1 s1 e.base hi1 lo1 hi2 lo2 hb1 hag1 hWin hBase4
    hImgRead0 hPad48 hPad49 hs1_code 2 (by decide) (by decide) (by decide) hs1_pc 0xf006#16 (by simp [linkedByte]; decide)
    1#5 4#6 32#12 (by decide) (decSdsp 0xf006#16 4#6 1#5 m1 hb1 (Or.inl ⟨rfl, rfl, rfl⟩)) (by decide) rfl
    (by rw [hs1_2]; exact hSlot32.1) (by rw [hs1_2]; exact hSlot32.2) rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 inst02 := ⟨_, rfl⟩
  have hs2_eq : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) } := by rw [hs2_def]; rfl
  rw [← hs2_def] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_eq, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs1_pc
  have hs2_out : ∀ q, ¬stack e q → s2.mem q = m q := fun q hq => by
    rw [hs2_eq]; change store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) q = m q
    rw [hs1_2, store64Mem_outside_stack hBound hRam _ 32 (by decide) _ q hq, hs1_mem, hAdm.memory]
  have hs2_code : ∀ i < 48, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hns : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst => (hAdm.stackApart _ hst).1
      (by unfold image Within; rw [show e.textBytes = 48 from by rw [hText]; rfl]; have hlt : e.base.toNat + i < 2 ^ 64 := by unfold RAMWindow at hWin; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega)
    rw [hs2_out _ hns, ← hAdm.memory]; exact hCode0 i hi
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs2_eq]; exact hs1_2
  have hs2_10 : s2.reg 10#5 = addr a.store := by rw [hs2_eq]; exact hs1_10
  have hs2_11 : s2.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs2_eq]; exact hs1_11
  have hs2_12 : s2.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs2_eq]; exact hs1_12
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs2_eq]; exact hs1_pr r hr hne2
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_sdsp_at m2 s2 e.base hi1 lo1 hi2 lo2 hb2 hag2 hWin hBase4
    hImgRead0 hPad48 hPad49 hs2_code 4 (by decide) (by decide) (by decide) hs2_pc 0xe02a#16 (by simp [linkedByte]; decide)
    10#5 0#6 0#12 (by decide) (decSdsp 0xe02a#16 0#6 10#5 m2 hb2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (by decide) rfl
    (by rw [hs2_2]; exact hSlot0.1) (by rw [hs2_2]; exact hSlot0.2) (by simp [cpuStep, BitVec.add_zero])
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 inst04 := ⟨_, rfl⟩
  have hs3_eq : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + 0#64) (s2.reg 10#5) } := by
    rw [hs3_def]; simp [cpuStep, BitVec.add_zero]
  rw [← hs3_def] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by rw [hs3_eq, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs2_pc
  have hs3_out : ∀ q, ¬stack e q → s3.mem q = m q := fun q hq => by
    rw [hs3_eq]; change store64Mem s2.mem (s2.reg 2#5 + BitVec.ofNat 64 0) (s2.reg 10#5) q = m q
    rw [hs2_2, store64Mem_outside_stack hBound hRam _ 0 (by decide) _ q hq, hs2_out q hq]
  have hs3_code : ∀ i < 48, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hns : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst => (hAdm.stackApart _ hst).1
      (by unfold image Within; rw [show e.textBytes = 48 from by rw [hText]; rfl]; have hlt : e.base.toNat + i < 2 ^ 64 := by unfold RAMWindow at hWin; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega)
    rw [hs3_out _ hns, ← hAdm.memory]; exact hCode0 i hi
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs3_eq]; exact hs2_2
  have hs3_10 : s3.reg 10#5 = addr a.store := by rw [hs3_eq]; exact hs2_10
  have hs3_11 : s3.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs3_eq]; exact hs2_11
  have hs3_12 : s3.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs3_eq]; exact hs2_12
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs3_eq]; exact hs2_pr r hr hne2
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_sdsp_at m3 s3 e.base hi1 lo1 hi2 lo2 hb3 hag3 hWin hBase4
    hImgRead0 hPad48 hPad49 hs3_code 6 (by decide) (by decide) (by decide) hs3_pc 0xe42e#16 (by simp [linkedByte]; decide)
    11#5 1#6 8#12 (by decide) (decSdsp 0xe42e#16 1#6 11#5 m3 hb3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (by decide) rfl
    (by rw [hs3_2]; exact hSlot8.1) (by rw [hs3_2]; exact hSlot8.2) rfl
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 inst06 := ⟨_, rfl⟩
  have hs4_eq : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) } := by rw [hs4_def]; rfl
  rw [← hs4_def] at hag4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by rw [hs4_eq, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs3_pc
  have hs4_out : ∀ q, ¬stack e q → s4.mem q = m q := fun q hq => by
    rw [hs4_eq]; change store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) q = m q
    rw [hs3_2, store64Mem_outside_stack hBound hRam _ 8 (by decide) _ q hq, hs3_out q hq]
  have hs4_code : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hns : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst => (hAdm.stackApart _ hst).1
      (by unfold image Within; rw [show e.textBytes = 48 from by rw [hText]; rfl]; have hlt : e.base.toNat + i < 2 ^ 64 := by unfold RAMWindow at hWin; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega)
    rw [hs4_out _ hns, ← hAdm.memory]; exact hCode0 i hi
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs4_eq]; exact hs3_2
  have hs4_10 : s4.reg 10#5 = addr a.store := by rw [hs4_eq]; exact hs3_10
  have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs4_eq]; exact hs3_11
  have hs4_12 : s4.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs4_eq]; exact hs3_12
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs4_eq]; exact hs3_pr r hr hne2
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_sdsp_at m4 s4 e.base hi1 lo1 hi2 lo2 hb4 hag4 hWin hBase4
    hImgRead0 hPad48 hPad49 hs4_code 8 (by decide) (by decide) (by decide) hs4_pc 0xe832#16 (by simp [linkedByte]; decide)
    12#5 2#6 16#12 (by decide) (decSdsp 0xe832#16 2#6 12#5 m4 hb4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) (by decide) rfl
    (by rw [hs4_2]; exact hSlot16.1) (by rw [hs4_2]; exact hSlot16.2) rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 inst08 := ⟨_, rfl⟩
  have hs5_eq : s5 = { cpuAdvance s4 2 with mem := store64Mem s4.mem (s4.reg 2#5 + 16#64) (s4.reg 12#5) } := by rw [hs5_def]; rfl
  rw [← hs5_def] at hag5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0xa := by rw [hs5_eq, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs4_pc
  have hs5_out : ∀ q, ¬stack e q → s5.mem q = m q := fun q hq => by
    rw [hs5_eq]; change store64Mem s4.mem (s4.reg 2#5 + 16#64) (s4.reg 12#5) q = m q
    rw [hs4_2, store64Mem_outside_stack hBound hRam _ 16 (by decide) _ q hq, hs4_out q hq]
  have hs5_code : ∀ i < 48, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hns : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst => (hAdm.stackApart _ hst).1
      (by unfold image Within; rw [show e.textBytes = 48 from by rw [hText]; rfl]; have hlt : e.base.toNat + i < 2 ^ 64 := by unfold RAMWindow at hWin; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega)
    rw [hs5_out _ hns, ← hAdm.memory]; exact hCode0 i hi
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs5_eq]; exact hs4_2
  have hs5_10 : s5.reg 10#5 = addr a.store := by rw [hs5_eq]; exact hs4_10
  have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs5_eq]; exact hs4_11
  have hs5_12 : s5.reg 12#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs5_eq]; exact hs4_12
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs5_eq]; exact hs4_pr r hr hne2
  have hDisjStack : ∀ o1 o2, o1 + 8 ≤ 48 → o2 + 8 ≤ 48 → (o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) →
      (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 o1).toNat + 8 ≤ (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 o2).toNat ∨
      (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 o2).toNat + 8 ≤ (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 o1).toNat := by
    intro o1 o2 ho1 ho2 hne
    have ⟨hsub, _, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl
    have hn1 : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 o1).toNat = (e.cpu.reg 2#5).toNat - 48 + o1 := by
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hn2 : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 o2).toNat = (e.cpu.reg 2#5).toNat - 48 + o2 := by
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [hn1, hn2]; omega
  have hs5_ra_saved : read64Mem s5.mem (e.cpu.reg 2#5 - 48#64 + 32#64) = e.cpu.reg 1#5 := by
    rw [hs5_eq]; dsimp only
    rw [hs4_2, store64Mem_disjoint _ _ _ (hStackSub 16 (by decide)) (hStackSub 32 (by decide))
      (hDisjStack 32 16 (by decide) (by decide) (by decide))]
    rw [hs4_eq]; dsimp only
    rw [hs3_2, store64Mem_disjoint _ _ _ (hStackSub 8 (by decide)) (hStackSub 32 (by decide))
      (hDisjStack 32 8 (by decide) (by decide) (by decide))]
    rw [hs3_eq]; dsimp only
    rw [hs2_2, store64Mem_disjoint _ _ _ (hStackSub 0 (by decide)) (hStackSub 32 (by decide))
      (hDisjStack 32 0 (by decide) (by decide) (by decide))]
    rw [hs2_eq]; dsimp only
    rw [hs1_2, read64Mem_store64Mem_eq _ _ (hStackSub 32 (by decide)) _, hs1_1]
  have hs5_a0_saved : read64Mem s5.mem (e.cpu.reg 2#5 - 48#64 + 0#64) = addr a.store := by
    rw [hs5_eq]; dsimp only
    rw [hs4_2, store64Mem_disjoint _ _ _ (hStackSub 16 (by decide)) (hStackSub 0 (by decide))
      (hDisjStack 0 16 (by decide) (by decide) (by decide))]
    rw [hs4_eq]; dsimp only
    rw [hs3_2, store64Mem_disjoint _ _ _ (hStackSub 8 (by decide)) (hStackSub 0 (by decide))
      (hDisjStack 0 8 (by decide) (by decide) (by decide))]
    rw [hs3_eq]; dsimp only
    rw [hs2_2, read64Mem_store64Mem_eq _ _ (hStackSub 0 (by decide)) _, hs2_10]
  have hs5_a1_saved : read64Mem s5.mem (e.cpu.reg 2#5 - 48#64 + 8#64) = BitVec.ofNat 64 a.slot := by
    rw [hs5_eq]; dsimp only
    rw [hs4_2, store64Mem_disjoint _ _ _ (hStackSub 16 (by decide)) (hStackSub 8 (by decide))
      (hDisjStack 8 16 (by decide) (by decide) (by decide))]
    rw [hs4_eq]; dsimp only
    rw [hs3_2, read64Mem_store64Mem_eq _ _ (hStackSub 8 (by decide)) _, hs3_11]
  have hs5_a2_saved : read64Mem s5.mem (e.cpu.reg 2#5 - 48#64 + 16#64) = BitVec.ofNat 64 a.current_time_ms := by
    rw [hs5_eq]; dsimp only
    rw [hs4_2, read64Mem_store64Mem_eq _ _ (hStackSub 16 (by decide)) _, hs4_12]
  obtain ⟨m6, hm6, hb6, hag6⟩ := step_0a m5 s5 e.base hi1 lo1 hi2 lo2 hb5 hag5 hWin hBase4
    hImgRead0 hPad48 hPad49 hs5_code hs5_pc
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 inst0a := ⟨_, rfl⟩
  have hs6_eq : s6 = cpuPut (cpuAdvance s5 2) 13#5 (s5.reg 12#5) := by rw [hs6_def]; rfl
  rw [← hs6_def] at hag6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0xc := by rw [hs6_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs5_pc
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq, cpuPut_mem, cpuAdvance_mem]
  have hs6_code : ∀ i < 48, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs6_mem] using hs5_code
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs6_eq, cpuPut_reg]; simp [hs5_2]
  have hs6_10 : s6.reg 10#5 = addr a.store := by rw [hs6_eq, cpuPut_reg]; simp [hs5_10]
  have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs6_eq, cpuPut_reg]; simp [hs5_11]
  have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs6_eq, cpuPut_reg_eq _ (by decide), hs5_12]
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hne := lp64d_preserved_ne hr
    rw [hs6_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance_reg]; exact hs5_pr r hr hne2
  obtain ⟨m7, hm7, hb7, hag7⟩ := step_li12_at m6 s6 e.base hi1 lo1 hi2 lo2 hb6 hag6 hWin hBase4
    hImgRead0 hPad48 hPad49 hs6_code 0xc (Or.inl rfl) hs6_pc
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 instLi12 := ⟨_, rfl⟩
  have hs7_eq : s7 = cpuPut (cpuAdvance s6 2) 12#5 0#64 := by rw [hs7_def]; rfl
  rw [← hs7_def] at hag7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0xe := by rw [hs7_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs6_pc
  have hs7_mem : s7.mem = s5.mem := by rw [hs7_eq, cpuPut_mem, cpuAdvance_mem, hs6_mem]
  have hs7_code : ∀ i < 48, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs7_mem, hs6_mem] using hs5_code
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs7_eq, cpuPut_reg]; simp [hs6_2]
  have hs7_10 : s7.reg 10#5 = addr a.store := by rw [hs7_eq, cpuPut_reg]; simp [hs6_10]
  have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs7_eq, cpuPut_reg]; simp [hs6_11]
  have hs7_12 : s7.reg 12#5 = 0#64 := by rw [hs7_eq, cpuPut_reg_eq _ (by decide)]
  have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs7_eq, cpuPut_reg]; simp [hs6_13]
  have hs7_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hne := lp64d_preserved_ne hr
    rw [hs7_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]; exact hs6_pr r hr hne2
  have haw1_32 : readValue s7.mem s7.pc 4 = auipcWord hi1 := by
    rw [hs7_pc, readValue_code_4 s7 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0xe (by decide) hs7_code]
    exact word32_bytes_roundtrip _
  have haw1_nrvc : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hs7_pc, readValue_code_2 s7 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0xe (by decide) hs7_code]
    exact haw_nrvc hi1
  obtain ⟨m8, hm8, hb8, hag8⟩ := step_auipc_at m7 s7 e.base hi1 lo1 hi2 lo2 hb7 hag7 hWin hBase4
    hImgRead0 hPad48 hPad49 0xe (by decide) (by decide) hs7_pc hi1 haw1_32 haw1_nrvc
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 (instAuipc hi1) := ⟨_, rfl⟩
  have hs8_eq : s8 = cpuPut (cpuAdvance s7 4) 1#5 (s7.pc + (hi1 +++ 0#12).signExtend 64) := by rw [hs8_def]; rfl
  rw [← hs8_def] at hag8
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x12 := by rw [hs8_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs7_pc
  have hs8_mem : s8.mem = s5.mem := by rw [hs8_eq, cpuPut_mem, cpuAdvance_mem, hs7_mem]
  have hs8_code : ∀ i < 48, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs8_mem] using hs5_code
  have hs8_1 : s8.reg 1#5 = e.base + 14#64 + (hi1.signExtend 64 <<< 12) := by
    rw [hs8_eq, cpuPut_reg_eq _ (by decide), hs7_pc, auipc_imm_eq]
  have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_2]
  have hs8_10 : s8.reg 10#5 = addr a.store := by rw [hs8_eq, cpuPut_reg]; simp [hs7_10]
  have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs8_eq, cpuPut_reg]; simp [hs7_11]
  have hs8_12 : s8.reg 12#5 = 0#64 := by rw [hs8_eq, cpuPut_reg]; simp [hs7_12]
  have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs8_eq, cpuPut_reg]; simp [hs7_13]
  have hs8_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hne := lp64d_preserved_ne hr
    rw [hs8_eq, cpuPut_reg_ne _ hne.1 (by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), cpuAdvance_reg]
    exact hs7_pr r hr hne2
  have hjw1_32 : readValue s8.mem s8.pc 4 = jalrWord lo1 := by
    rw [hs8_pc, readValue_code_4 s8 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0x12 (by decide) hs8_code]
    exact word32_bytes_roundtrip _
  have hjw1_nrvc : isRVC (readValue s8.mem s8.pc 2) = false := by
    rw [hs8_pc, readValue_code_2 s8 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0x12 (by decide) hs8_code]
    exact hjw_nrvc lo1
  have hcBase4 : cBase.toNat % 4 = 0 := hPlacedC.2.1
  have hTarget1 : s8.reg 1#5 + lo1.signExtend 64 = cBase := by rw [hs8_1]; exact hAuipc1
  have hTarget1_mod2 : (s8.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [hTarget1]; omega
  obtain ⟨m9, hm9, hb9, hag9⟩ := step_jalr_at m8 s8 e.base hi1 lo1 hi2 lo2 hb8 hag8 hWin hBase4
    hImgRead0 hPad48 hPad49 0x12 (by decide) (by decide) hs8_pc lo1 hjw1_32 hjw1_nrvc hTarget1_mod2
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 (instJalr lo1) := ⟨_, rfl⟩
  have hs9_eq : s9 = cpuPut { s8 with pc := cBase } 1#5 (e.base + BitVec.ofNat 64 0x16) := by
    rw [hs9_def]; change cpuPut { s8 with pc := Sail.BitVec.update (s8.reg 1#5 + lo1.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s8 4).pc = _
    rw [sail_update_even _ hTarget1_mod2, hTarget1, cpuAdvance_pc, pc_add_off hWin (by decide) hs8_pc]
  rw [← hs9_def] at hag9
  have hs9_pc : s9.pc = cBase := by rw [hs9_eq, cpuPut_pc]
  have hs9_mem : s9.mem = s5.mem := by rw [hs9_eq, cpuPut_mem, hs8_mem]
  have hs9_1 : s9.reg 1#5 = e.base + BitVec.ofNat 64 0x16 := by rw [hs9_eq, cpuPut_reg_eq _ (by decide)]
  have hs9_ra_even : (s9.reg 1#5).toNat % 2 = 0 := by
    rw [hs9_1]; exact pc_mod2_at e.base hBase4 hWin 0x16 (by decide) (by decide)
  have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
  have hs9_10 : s9.reg 10#5 = addr a.store := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_10
  have hs9_11 : s9.reg 11#5 = BitVec.ofNat 64 a.slot := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_11
  have hs9_12 : s9.reg 12#5 = 0#64 := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_12
  have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs9_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_13
  have hs9_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hne := lp64d_preserved_ne hr
    have hne1 : BitVec.ofNat 5 r ≠ 1#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
    rw [hs9_eq, cpuPut_reg_ne _ hne.1 hne1]; exact hs8_pr r hr hne2
  have hs9_cPlaced : Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase s9 := by
    refine ⟨hPlacedC.1, hPlacedC.2.1, fun i hi => ?_⟩
    have hin : Within cBase.toNat 114 (cBase + BitVec.ofNat 64 i) := by
      have hlt : cBase.toNat + i < 2 ^ 64 := by have := hPlacedC.1; unfold RAMWindow at this; omega
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega
    have hns : ¬stack e (cBase + BitVec.ofNat 64 i) := (hCProps _ hin).2.1
    rw [hs9_mem, hs5_out _ hns, ← hAdm.memory]; exact hPlacedC.2.2 i hi
  have hs9_spAl : (s9.reg 2#5).toNat % 16 = 0 := by rw [hs9_2]; exact (bv_sub_stack48 _ hRam hSpAl).2.1
  have hs9_spRAM : 0x80000000 ≤ (s9.reg 2#5).toNat ∧ (s9.reg 2#5).toNat ≤ 0x100000000 := by
    rw [hs9_2]; have h := bv_sub_stack48 _ hRam hSpAl; exact ⟨h.2.2.1, h.2.2.2⟩
  have hs9_out : ∀ q, ¬stack e q → s9.mem q = m q := fun q hq => by rw [hs9_mem]; exact hs5_out q hq
  have hs9_code : ∀ i < 48, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs9_mem] using hs5_code
  have hs9_ra_saved : read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 32#64) = e.cpu.reg 1#5 := by
    rw [hs9_mem]; exact hs5_ra_saved
  have hs9_a0_saved : read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 0#64) = addr a.store := by
    rw [hs9_mem]; exact hs5_a0_saved
  have hs9_a1_saved : read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 8#64) = BitVec.ofNat 64 a.slot := by
    rw [hs9_mem]; exact hs5_a1_saved
  have hs9_a2_saved : read64Mem s9.mem (e.cpu.reg 2#5 - 48#64 + 16#64) = BitVec.ofNat 64 a.current_time_ms := by
    rw [hs9_mem]; exact hs5_a2_saved
  let evsPre := [mkEvent e.cpu inst00, mkEvent s1 inst02, mkEvent s2 inst04, mkEvent s3 inst06,
    mkEvent s4 inst08, mkEvent s5 inst0a, mkEvent s6 instLi12, mkEvent s7 (instAuipc hi1), mkEvent s8 (instJalr lo1)]
  have hPreWalk : ∀ {mf f evsRest}, SailDWalk e.canRead 1 m9 s9 mf f evsRest →
      SailDWalk e.canRead 0 e.sail e.cpu mf f (evsPre ++ evsRest) := fun hRest =>
    SailDWalk.step rfl rfl hm1 hs1_def hag1 <|
    SailDWalk.step rfl rfl hm2 hs2_def hag2 <|
    SailDWalk.step rfl rfl hm3 hs3_def hag3 <|
    SailDWalk.step rfl rfl hm4 hs4_def hag4 <|
    SailDWalk.step rfl rfl hm5 hs5_def hag5 <|
    SailDWalk.step rfl rfl hm6 hs6_def hag6 <|
    SailDWalk.step rfl rfl hm7 hs7_def hag7 <|
    SailDWalk.step rfl rfl hm8 hs8_def hag8 <|
    SailDWalk.call rfl hm9 hs9_def hag9 hRest
  have hPreSp : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
    intro ev hev
    simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat ≤ 48; simp
    · change (e.cpu.reg 2#5 - s1.reg 2#5).toNat ≤ 48; rw [hs1_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s2.reg 2#5).toNat ≤ 48; rw [hs2_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s3.reg 2#5).toNat ≤ 48; rw [hs3_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s4.reg 2#5).toNat ≤ 48; rw [hs4_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s5.reg 2#5).toNat ≤ 48; rw [hs5_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s6.reg 2#5).toNat ≤ 48; rw [hs6_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s7.reg 2#5).toNat ≤ 48; rw [hs7_2]; exact h48_le
    · change (e.cpu.reg 2#5 - s8.reg 2#5).toNat ≤ 48; rw [hs8_2]; exact h48_le
  have hPreRd : Contract.dataBytes e false evsPre = [] := by
    simp [evsPre, Contract.dataBytes, mkEvent, dataAccessesAt]
  have hPreWr : Contract.dataBytes e true evsPre = [] := by
    have hstk : ∀ off, off + 8 ≤ 48 → ∀ j < 8,
        stack e (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun off hoff j hj =>
      within_stack48 hBound hRam off hoff j hj
    unfold Contract.dataBytes
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [evsPre, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt,
      hs4_2, hs3_2, hs2_2, hs1_2] at hp
    change p ∈ List.flatMap DataAccess.addresses
      [⟨true, e.cpu.reg 2#5 - 48#64 + 32#64, 8⟩, ⟨true, e.cpu.reg 2#5 - 48#64, 8⟩,
       ⟨true, e.cpu.reg 2#5 - 48#64 + 8#64, 8⟩, ⟨true, e.cpu.reg 2#5 - 48#64 + 16#64, 8⟩] at hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · have hst := hstk 32 (by decide) j hj; simp [hst]
    · have hst := hstk 0 (by decide) j hj; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst; simp [hst]
    · have hst := hstk 8 (by decide) j hj; simp [hst]
    · have hst := hstk 16 (by decide) j hj; simp [hst]
  have hPreCalls : Contract.calls e evsPre = ["lantern_is_within_slot_range"] := by
    have ht1 : Sail.BitVec.update (s8.reg 1#5 + lo1.signExtend 64) 0 0#1 = cBase := by
      rw [sail_update_even _ hTarget1_mod2, hTarget1]
    simp [evsPre, Contract.calls, mkEvent, targetAt, ht1, hCallee]
  have hPreMem48 : ∃ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat = 48 := by
    refine ⟨mkEvent s1 inst02, by simp [evsPre], ?_⟩
    change (e.cpu.reg 2#5 - s1.reg 2#5).toNat = 48
    have h48 := (bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl).1
    have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := by
      show (e.cpu.reg 2#5 - 48#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega
    rw [hs1_2, BitVec.toNat_sub_of_le hle, h48]; omega
  exact ⟨cBase, hi1, lo1, hi2, lo2, m9, s9, evsPre,
    hText, hEntry, hCallee, hAuipc2, hWin, hBase4, hImgRead0, hPad48, hPad49,
    hPlacedC, hPad114, hPad115, hImgReadC, hCProps, hAllRW,
    hb9, hag9, hs9_pc, hs9_1, hs9_ra_even, hs9_2, hs9_10, hs9_11, hs9_12, hs9_13, hs9_pr,
    hs9_out, hs9_code, hs9_ra_saved, hs9_a0_saved, hs9_a1_saved, hs9_a2_saved,
    hs9_cPlaced, hs9_spAl, hs9_spRAM, hPreWalk, rfl, hPreSp, hPreMem48, hPreRd, hPreWr, hPreCalls⟩

private theorem eval_fn_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (v : Variant) (hv : v ∈ variants) (hImg : HasImage e v)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    let dur := BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS))
    let gen := BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS))
    let disp := BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    let flg1 := IsWithinSlotRange.expectedFlag m (toCurrArgs a)
    let info1 := cTraceInfo (addr a.store) (BitVec.ofNat 64 a.slot) 0#64 (BitVec.ofNat 64 a.current_time_ms) dur gen disp
    ∃ (cBase : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
      (mc1 : SailMachine) (fc1 : CPU) (evsPre evsC1 : List Event),
      e.textBytes = 48 ∧ e.entryOffset = 0 ∧
      e.calleeName cBase = "lantern_is_within_slot_range" ∧
      (e.base + 34#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = cBase ∧
      RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      (∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true) ∧
      e.canRead (e.base + 48#64) 1 = true ∧ e.canRead (e.base + 49#64) 1 = true ∧
      Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase e.cpu ∧
      e.canRead (cBase + 114#64) 1 = true ∧ e.canRead (cBase + 115#64) 1 = true ∧
      (∀ p, Within cBase.toNat 114 p → e.canRead p 1 = true) ∧
      (∀ q, Within cBase.toNat 114 q → e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
      ScalarBoard mc1 ∧ StateAgrees e.canRead mc1 fc1 ∧
      fc1.pc = e.base + BitVec.ofNat 64 0x16 ∧
      fc1.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      (fc1.reg 10#5).toNat = flg1 ∧
      (fc1.reg 10#5 = 1#64 ∨ fc1.reg 10#5 = 0#64) ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ q, ¬stack e q → fc1.mem q = m q) ∧
      (∀ i < 48, fc1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      read64Mem fc1.mem (fc1.reg 2#5 + 32#64) = e.cpu.reg 1#5 ∧
      read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64 + 0#64) = addr a.store ∧
      read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64 + 8#64) = BitVec.ofNat 64 a.slot ∧
      read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64 + 16#64) = BitVec.ofNat 64 a.current_time_ms ∧
      (∀ {mf f evsRest}, SailDWalk e.canRead 0 mc1 fc1 mf f evsRest →
        SailDWalk e.canRead 0 e.sail e.cpu mf f (evsPre ++ (evsC1 ++ evsRest))) ∧
      evsPre.length = 9 ∧
      (∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      (∃ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat = 48) ∧
      Contract.dataBytes e false evsPre = [] ∧
      Contract.dataBytes e true evsPre = [] ∧
      Contract.calls e evsPre = ["lantern_is_within_slot_range"] ∧
      evsC1.length = info1.1 ∧
      (∀ ev ∈ evsC1, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      Contract.dataBytes e false evsC1 =
        (info1.2.flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      Contract.dataBytes e true evsC1 = [] ∧
      Contract.calls e evsC1 = [] := by
  intro dur gen disp flg1 info1
  obtain ⟨cBase, hi1, lo1, hi2, lo2, m9, s9, evsPre,
    hText, hEntry, hCallee, hAuipc2, hWin, hBase4, hImgRead0, hPad48, hPad49,
    hPlacedC, hPad114, hPad115, hImgReadC, hCProps, hAllRW,
    hb9, hag9, hs9_pc, hs9_1, hs9_ra_even, hs9_2, hs9_10, hs9_11, hs9_12, hs9_13, hs9_pr,
    hs9_out, hs9_code, hs9_ra_saved, hs9_a0_saved, hs9_a1_saved, hs9_a2_saved,
    hs9_cPlaced, hs9_spAl, hs9_spRAM, hPreWalk, hPreLen, hPreSp, hPreMem48, hPreRd, hPreWr, hPreCalls⟩ :=
    eval_fn_prologue e m a v hv hImg hAdm hEnt
  have h48_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat ≤ 48 := by
    have h48 := (bv_sub_stack48 (e.cpu.reg 2#5) hAdm.stackRAM hAdm.spAligned).1
    have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := by
      show (e.cpu.reg 2#5 - 48#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega
    rw [BitVec.toNat_sub_of_le hle, h48]; omega
  have hFields9 := cTraceInfo_of_mem hEnt s9.mem hs9_out (fun p hst => (hAdm.stackApart p hst).2.1)
  have hEntC1 : IsWithinSlotRange.spec.entry s9.mem (toCurrArgs a) := by
    have he := entry_toCurr hEnt
    have hdur_eq : slotDurationMs s9.mem (toCurrArgs a) = slotDurationMs m (toCurrArgs a) :=
      u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toCurrArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega)
        (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
          have hlt : a.store + STORE_SLOT_DURATION_MS + j < 2 ^ 64 := by
            have := hEnt.2.1; unfold Fits at this
            unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega
          change Within a.store STORE_FIXED _; unfold Within
          dsimp only [toCurrArgs]
          simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega))
        hs9_out
    have hdisp_eq : disparity s9.mem (toCurrArgs a) = disparity m (toCurrArgs a) :=
      u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toCurrArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega)
        (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
          have hlt : a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + j < 2 ^ 64 := by
            have := hEnt.2.1; unfold Fits at this
            unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega
          change Within a.store STORE_FIXED _; unfold Within
          dsimp only [toCurrArgs]
          simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega))
        hs9_out
    exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, by rw [hdur_eq]; exact he.2.2.2.2.2.1,
      by rw [hdisp_eq]; exact he.2.2.2.2.2.2⟩
  have hFlagC1_eq : IsWithinSlotRange.expectedFlag s9.mem (toCurrArgs a) = flg1 := by
    have he := entry_toCurr hEnt
    dsimp only [flg1]
    rw [IsWithinSlotRange.expectedFlag_eq s9.mem (toCurrArgs a) hEntC1.2.2.1 hEntC1.2.2.2.1 hEntC1.2.2.2.2.1,
      IsWithinSlotRange.expectedFlag_eq m (toCurrArgs a) he.2.2.1 he.2.2.2.1 he.2.2.2.2.1]
    have hdur_eq : slotDurationMs s9.mem (toCurrArgs a) = slotDurationMs m (toCurrArgs a) :=
      u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toCurrArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega)
        (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
          have hlt : a.store + STORE_SLOT_DURATION_MS + j < 2 ^ 64 := by
            have := hEnt.2.1; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega
          change Within a.store STORE_FIXED _; unfold Within
          dsimp only [toCurrArgs]
          simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega))
        hs9_out
    have hgen_eq : genesisTimeMs s9.mem (toCurrArgs a) = genesisTimeMs m (toCurrArgs a) :=
      u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toCurrArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_GENESIS_TIME_MS at *; omega)
        (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
          have hlt : a.store + STORE_GENESIS_TIME_MS + j < 2 ^ 64 := by
            have := hEnt.2.1; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_GENESIS_TIME_MS at *; omega
          change Within a.store STORE_FIXED _; unfold Within
          dsimp only [toCurrArgs]
          simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega))
        hs9_out
    have hdisp_eq : disparity s9.mem (toCurrArgs a) = disparity m (toCurrArgs a) :=
      u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toCurrArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega)
        (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
          have hlt : a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + j < 2 ^ 64 := by
            have := hEnt.2.1; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega
          change Within a.store STORE_FIXED _; unfold Within
          dsimp only [toCurrArgs]
          simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega))
        hs9_out
    simp [IsWithinSlotRange.isWithinSlotRangeNat, hdur_eq, hgen_eq, hdisp_eq]
  have hStorePerm : ∀ j < STORE_FIXED, e.canRead (addr a.store + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    apply hAdm.readPerm
    change Within a.store STORE_FIXED (addr a.store + BitVec.ofNat 64 j)
    have : a.store + j < 2 ^ 64 := by have := hEnt.2.1; unfold Fits at this; omega
    unfold Within; simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hEnt.2.1; unfold Fits at this; omega : a.store < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt this]; omega
  -- Call 1
  obtain ⟨mc1, fc1, evsC1, hCR1, hbc1, hagc1, hfc1_pc, hfc1_mem, _, hfc1_10_opts, hfc1_pr, hLenC1, hAccC1, hEvC1⟩ :=
    eval_callee cBase (toCurrArgs a) m9 s9 hag9 hb9 hs9_cPlaced hImgReadC hAllRW hPad114 hPad115
      hEnt.2.1 hEnt.1 hStorePerm hs9_pc hs9_10 hs9_11 hs9_12 hs9_13 hs9_ra_even
  have hfc1_10_nat : (fc1.reg 10#5).toNat = flg1 := by
    rw [← hFlagC1_eq]
    exact invoke_iwsr_equal hAdm hEntC1 rfl m9 s9 hs9_cPlaced hPad114 hPad115 hImgReadC hAllRW
      hb9 hag9 (fun _ => rfl) hs9_pc hs9_10 hs9_11 hs9_12 hs9_13
      hs9_spAl hs9_spRAM hs9_ra_even mc1 fc1 evsC1 hCR1.1
  have hfc1_pc' : fc1.pc = e.base + BitVec.ofNat 64 0x16 := by rw [hfc1_pc, hs9_1]
  have hfc1_2 : fc1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    have h := hfc1_pr 2 (by simp [lp64dPreservedRegs]); rw [h, hs9_2]
  have hfc1_pr' : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hfc1_pr r hr, hs9_pr r hr hne2]
  have hfc1_code : ∀ i < 48, fc1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hfc1_mem] using hs9_code
  have hfc1_ra_saved : read64Mem fc1.mem (fc1.reg 2#5 + 32#64) = e.cpu.reg 1#5 := by
    rw [hfc1_mem, hfc1_2]; exact hs9_ra_saved
  have hLenC1' : evsC1.length = info1.1 := by
    simpa [info1, hs9_10, hs9_11, hs9_12, hs9_13, hFields9.1, hFields9.2.1, hFields9.2.2] using hLenC1
  have hAccC1' : evsC1.flatMap Event.accesses = info1.2 := by
    simpa [info1, hs9_10, hs9_11, hs9_12, hs9_13, hFields9.1, hFields9.2.1, hFields9.2.2] using hAccC1
  have hC1Rd : Contract.dataBytes e false evsC1 =
      (info1.2.flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hRdF : (info1.2.filter fun a => a.write == false) = info1.2 := by
      rw [List.filter_eq_self]
      intro x hx; rcases cTraceInfo_acc_in _ _ _ _ _ _ _ hx with rfl | rfl | rfl <;> simp
    rw [Contract.dataBytes, hAccC1', hRdF]
  have hC1Wr : Contract.dataBytes e true evsC1 = [] := by
    have hWrNil : (info1.2.filter fun a => a.write == true) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; rcases cTraceInfo_acc_in _ _ _ _ _ _ _ hx with rfl | rfl | rfl <;> simp
    rw [Contract.dataBytes, hAccC1', hWrNil]; rfl
  have hC1Calls : Contract.calls e evsC1 = [] := by
    have : ∀ l : List Event, (∀ ev ∈ l, ev.target = none) → Contract.calls e l = [] := by
      intro l hl; induction l with
      | nil => rfl
      | cons hd tl ih =>
        have hhd := hl hd List.mem_cons_self
        have htl := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        unfold Contract.calls at *
        simp only [List.filterMap_cons, hhd, Option.map_none]
        exact htl
    exact this evsC1 fun ev hev => (hEvC1 ev hev).2
  have hC1Sp : ∀ ev ∈ evsC1, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := fun ev hev => by
    rw [(hEvC1 ev hev).1, hs9_2]; exact h48_le
  have hfc1_out : ∀ q, ¬stack e q → fc1.mem q = m q := fun q hq => by
    rw [hfc1_mem]; exact hs9_out q hq
  have hfc1_a0_saved : read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64 + 0#64) = addr a.store := by
    rw [hfc1_mem]; exact hs9_a0_saved
  have hfc1_a1_saved : read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64 + 8#64) = BitVec.ofNat 64 a.slot := by
    rw [hfc1_mem]; exact hs9_a1_saved
  have hfc1_a2_saved : read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64 + 16#64) = BitVec.ofNat 64 a.current_time_ms := by
    rw [hfc1_mem]; exact hs9_a2_saved
  exact ⟨cBase, hi1, lo1, hi2, lo2, mc1, fc1, evsPre, evsC1,
    hText, hEntry, hCallee, hAuipc2, hWin, hBase4, hImgRead0, hPad48, hPad49,
    hPlacedC, hPad114, hPad115, hImgReadC, hCProps, hAllRW,
    hbc1, hagc1, hfc1_pc', hfc1_2, hfc1_10_nat, hfc1_10_opts, hfc1_pr', hfc1_out, hfc1_code,
    hfc1_ra_saved, hfc1_a0_saved, hfc1_a1_saved, hfc1_a2_saved,
    fun hRest => hPreWalk (hCR1.2 _ _ _ hRest),
    hPreLen, hPreSp, hPreMem48, hPreRd, hPreWr, hPreCalls, hLenC1', hC1Sp, hC1Rd, hC1Wr, hC1Calls⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (v : Variant) (hv : v ∈ variants) (hImg : HasImage e v)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    let dur := BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS))
    let gen := BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS))
    let disp := BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    let flg1 := IsWithinSlotRange.expectedFlag m (toCurrArgs a)
    let info1 := cTraceInfo (addr a.store) (BitVec.ofNat 64 a.slot) 0#64 (BitVec.ofNat 64 a.current_time_ms) dur gen disp
    let info2 := cTraceInfo (addr a.store) (BitVec.ofNat 64 (a.slot - 1)) 0#64 (BitVec.ofNat 64 a.current_time_ms) dur gen disp
    ∃ mf f evs,
      SailDWalk e.canRead 0 e.sail e.cpu mf f evs ∧
      (f.reg 10#5).toNat = expectedFlag m a ∧
      Returned e ⟨mf, f⟩ ∧
      (∀ q, ¬stack e q → f.mem q = m q) ∧
      evs.length = (if flg1 ≠ 0 then 13 + info1.1 else 20 + info1.1 + info2.1) ∧
      Contract.dataBytes e false evs =
        (if flg1 ≠ 0 then info1.2.flatMap DataAccess.addresses else (info1.2 ++ info2.2).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.calls e evs = (if flg1 ≠ 0 then ["lantern_is_within_slot_range"] else ["lantern_is_within_slot_range", "lantern_is_within_slot_range"]) ∧
      Contract.stackUse e evs = 48 := by
  intro dur gen disp flg1 info1 info2
  obtain ⟨cBase, hi1, lo1, hi2, lo2, mc1, fc1, evsPre, evsC1,
      hText, hEntry, hCallee, hAuipc2, hWin, hBase4, hImgRead0, hPad48, hPad49,
      hPlacedC, hPad114, hPad115, hImgReadC, hCProps, hAllRW,
      hbc1, hagc1, hfc1_pc', hfc1_2, hfc1_10_nat, hfc1_10_opts, hfc1_pr', hfc1_out, hfc1_code,
      hfc1_ra_saved, hfc1_a0_saved, hfc1_a1_saved, hfc1_a2_saved,
      hPreWalk', hPreLen, hPreSp, hPreMem48, hPreRd, hPreWr, hPreCalls, hLenC1', hC1Sp, hC1Rd, hC1Wr, hC1Calls⟩ :=
    eval_fn_pre e m a v hv hImg hAdm hEnt
  have hPlacedC1 : RAMWindow cBase 116 := hPlacedC.1
  have hPlacedC21 : cBase.toNat % 4 = 0 := hPlacedC.2.1
  have hcBase4 : cBase.toNat % 4 = 0 := hPlacedC21
  have hBound : e.bound = 48 := hAdm.stackBound
  have hRam : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hAdm.stackRAM
  have hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hAdm.spAligned
  have hPerm := hAdm.stackPerm
  have hSlot0  := ramWindow_stack_slot hBound hRam hSpAl 0  (by decide) (by decide)
  have hSlot8  := ramWindow_stack_slot hBound hRam hSpAl 8  (by decide) (by decide)
  have hSlot16 := ramWindow_stack_slot hBound hRam hSpAl 16 (by decide) (by decide)
  have hSpan0  := canReadSpan_stack_slot hBound hRam hPerm 0  (by decide)
  have hSpan8  := canReadSpan_stack_slot hBound hRam hPerm 8  (by decide)
  have hSpan16 := canReadSpan_stack_slot hBound hRam hPerm 16 (by decide)
  have h48_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat ≤ 48 := by
    have ⟨hsub48, _, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hRam hSpAl
    have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := by
      show (e.cpu.reg 2#5 - 48#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega
    rw [BitVec.toNat_sub_of_le hle, hsub48]; omega
  have hStorePerm : ∀ j < STORE_FIXED, e.canRead (addr a.store + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    apply hAdm.readPerm
    change Within a.store STORE_FIXED (addr a.store + BitVec.ofNat 64 j)
    have : a.store + j < 2 ^ 64 := by have := hEnt.2.1; unfold Fits at this; omega
    unfold Within; simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hEnt.2.1; unfold Fits at this; omega : a.store < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt this]; omega
  -- 0x16: c.bnez a0, +20
  obtain ⟨m10, hm10, hb10, hag10⟩ := step_16 mc1 fc1 e.base hi1 lo1 hi2 lo2 hbc1 hagc1 hWin hBase4
    hImgRead0 hPad48 hPad49 hfc1_code hfc1_pc'
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep fc1 inst16 := ⟨_, rfl⟩
  rw [← hs10_def] at hag10
  by_cases hflg1 : flg1 ≠ 0
  · have ha10_nz : fc1.reg 10#5 ≠ 0#64 := by
      intro h0; apply hflg1; dsimp only [flg1]; rw [← hfc1_10_nat, h0]; rfl
    have ha10_1 : fc1.reg 10#5 = 1#64 := by
      rcases hfc1_10_opts with h1 | h0
      · exact h1
      · exact absurd h0 ha10_nz
    have hs10_eq : s10 = { fc1 with pc := fc1.pc + 20#64 } := by rw [hs10_def]; simp [cpuStep, ha10_nz]
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x2a := by
      rw [hs10_eq, hfc1_pc', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs10_eq]; change fc1.reg 2#5 = e.cpu.reg 2#5 - 48#64; exact hfc1_2
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hs10_eq]; exact hfc1_pr' r hr hne2
    have hs10_mem : s10.mem = fc1.mem := by rw [hs10_eq]
    obtain ⟨mf, f, evsEnd, hEndWalk, hEndLen, hf_pc, hf_10, hf_pr, hf_mem, hEndSp, hEndRd, hEndWr, hEndCalls⟩ :=
      eval_epilogue e m a hAdm hWin hBase4 hImgRead0 hPad48 hPad49 hi1 hi2 lo1 lo2 m10 s10 hb10 hag10
        hs10_pc hs10_2 hs10_pr (by rw [hs10_mem, hs10_2, ← hfc1_2]; exact hfc1_ra_saved)
        (by simpa [hs10_mem] using hfc1_code)
    let evsMid := [mkEvent fc1 inst16]
    have hMidWalk : SailDWalk e.canRead 0 mc1 fc1 mf f (evsMid ++ evsEnd) :=
      SailDWalk.step rfl rfl hm10 hs10_def hag10 hEndWalk
    have hFullWalk := hPreWalk' hMidWalk
    have hf_10_nat : (f.reg 10#5).toNat = expectedFlag m a := by
      rw [hf_10, hs10_eq]; change (fc1.reg 10#5).toNat = _; rw [ha10_1]
      rw [expectedFlag_eq_compose m a hEnt.2.2.1 hEnt.2.2.2.1 hEnt.2.2.2.2.1]
      simp [flg1, hflg1]
    have hf_out : ∀ q, ¬stack e q → f.mem q = m q := fun q hq => by
      rw [hf_mem, hs10_mem]; exact hfc1_out q hq
    refine ⟨mf, f, evsPre ++ (evsC1 ++ (evsMid ++ evsEnd)), hFullWalk, hf_10_nat, ⟨hf_pc, hf_pr⟩, hf_out, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [eq_true hflg1, ite_true]; simp only [List.length_append, hPreLen, hLenC1', hEndLen, evsMid]; dsimp only [info1, dur, gen, disp]; simp; omega
    · simp only [eq_true hflg1, ite_true]; simp only [dataBytes_append, hPreRd, hC1Rd, hEndRd, List.nil_append, List.append_nil]
      dsimp only [info1, dur, gen, disp]; simp [evsMid, Contract.dataBytes, mkEvent, dataAccessesAt]
    · simp only [dataBytes_append, hPreWr, hC1Wr, hEndWr, List.nil_append, List.append_nil]
      simp [evsMid, Contract.dataBytes, mkEvent, dataAccessesAt]
    · simp only [eq_true hflg1, ite_true]; simp only [calls_append, hPreCalls, hC1Calls, hEndCalls, List.append_nil]
      simp [evsMid, Contract.calls, mkEvent, targetAt]
    · unfold Contract.stackUse
      apply Nat.le_antisymm
      · suffices hfold : ∀ (l : List Nat) acc, acc ≤ 48 → (∀ x ∈ l, x ≤ 48) → l.foldl max acc ≤ 48 by
          apply hfold _ 0 (by decide)
          intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨ev, hev, rfl⟩
          simp only [evsMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with hev | hev | rfl | hev
          · exact hPreSp ev hev
          · exact hC1Sp ev hev
          · change (e.cpu.reg 2#5 - fc1.reg 2#5).toNat ≤ 48; rw [hfc1_2]; exact h48_le
          · exact hEndSp ev hev
        intro (l : List Nat); induction l with
        | nil => intro acc hacc _; exact hacc
        | cons hd tl ih =>
          intro acc hacc hl; simp only [List.foldl_cons]
          exact ih _ (Nat.max_le.mpr ⟨hacc, hl hd List.mem_cons_self⟩) fun y hy => hl y (List.mem_cons_of_mem _ hy)
      · have hmem48 : 48 ∈ (evsPre ++ (evsC1 ++ (evsMid ++ evsEnd))).map
            (fun ev => (e.cpu.reg 2 - ev.sp).toNat) := by
          rcases hPreMem48 with ⟨ev0, hev0, hsp48⟩
          rw [List.mem_map]
          exact ⟨ev0, by simp [hev0], hsp48⟩
        have hfg : ∀ (l : List Nat) acc x, x ∈ l → x ≤ l.foldl max acc := by
          intro (l : List Nat); induction l with
          | nil => intro _ _ h; cases h
          | cons hd tl ih =>
            intro acc x hx; simp only [List.foldl_cons]
            rcases List.mem_cons.mp hx with rfl | htl
            · have hmono : ∀ (ys : List Nat) b, b ≤ ys.foldl max b := by
                intro (ys : List Nat); induction ys with
                | nil => intro _; exact Nat.le_refl _
                | cons _ _ ih' => intro b; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
              exact Nat.le_trans (Nat.le_max_right _ _) (hmono _ _)
            · exact ih _ _ htl
        exact hfg _ 0 48 hmem48
  · have hflg1_eq0 : flg1 = 0 := Classical.byContradiction hflg1
    have ha10_z : fc1.reg 10#5 = 0#64 := by
      rcases hfc1_10_opts with h1 | h0
      · exfalso; dsimp only [flg1] at hflg1_eq0; have := congrArg BitVec.toNat h1; rw [hfc1_10_nat, hflg1_eq0] at this; simp at this
      · exact h0
    have hbr_nz : ¬(fc1.reg 10#5 ≠ 0#64) := fun h => h ha10_z
    have hs10_eq : s10 = cpuAdvance fc1 2 := by rw [hs10_def]; simp [cpuStep, hbr_nz]
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x18 := by
      rw [hs10_eq, cpuAdvance_pc, hfc1_pc', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs10_mem : s10.mem = fc1.mem := by rw [hs10_eq, cpuAdvance_mem]
    have hs10_code : ∀ i < 48, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
      simpa [hs10_mem] using hfc1_code
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs10_eq, cpuAdvance_reg, hfc1_2]
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hs10_eq, cpuAdvance_reg]; exact hfc1_pr' r hr hne2
    -- 0x18: c.ldsp a0, 0(sp)
    obtain ⟨m11, hm11, hb11, hag11⟩ := step_ldsp_at m10 s10 e.base hi1 lo1 hi2 lo2 hb10 hag10 hWin hBase4
      hImgRead0 hPad48 hPad49 hs10_code 0x18 (by decide) (by decide) (by decide) hs10_pc 0x6502#16 (by simp [linkedByte]; decide) 10#5 0#6 0#12 (by decide)
      (decLdsp 0x6502#16 0#6 10#5 m10 hb10 (Or.inl ⟨rfl, rfl, rfl⟩)) (by decide) rfl
      (by rw [hs10_2]; exact hSlot0.1) (by rw [hs10_2]; exact hSlot0.2) (by rw [hs10_2]; exact hSpan0) (by simp [cpuStep, BitVec.add_zero])
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 inst18 := ⟨_, rfl⟩
    have hs11_eq : s11 = cpuPut (cpuAdvance s10 2) 10#5 (read64Mem s10.mem (s10.reg 2#5 + 0#64)) := by
      rw [hs11_def]; simp [cpuStep, BitVec.add_zero]
    rw [← hs11_def] at hag11
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x1a := by rw [hs11_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs10_pc
    have hs11_mem : s11.mem = fc1.mem := by rw [hs11_eq, cpuPut_mem, cpuAdvance_mem, hs10_mem]
    have hs11_code : ∀ i < 48, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs11_mem] using hfc1_code
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs11_eq, cpuPut_reg]; simp [hs10_2]
    have hs11_10 : s11.reg 10#5 = addr a.store := by
      rw [hs11_eq, cpuPut_reg_eq _ (by decide), hs10_mem, hs10_2]; exact hfc1_a0_saved
    have hs11_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      rw [hs11_eq, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs10_pr r hr hne2
    -- 0x1a: c.ldsp a1, 8(sp)
    obtain ⟨m12, hm12, hb12, hag12⟩ := step_ldsp_at m11 s11 e.base hi1 lo1 hi2 lo2 hb11 hag11 hWin hBase4
      hImgRead0 hPad48 hPad49 hs11_code 0x1a (by decide) (by decide) (by decide) hs11_pc 0x65a2#16 (by simp [linkedByte]; decide) 11#5 1#6 8#12 (by decide)
      (decLdsp 0x65a2#16 1#6 11#5 m11 hb11 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (by decide) rfl
      (by rw [hs11_2]; exact hSlot8.1) (by rw [hs11_2]; exact hSlot8.2) (by rw [hs11_2]; exact hSpan8) rfl
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 inst1a := ⟨_, rfl⟩
    have hs12_eq : s12 = cpuPut (cpuAdvance s11 2) 11#5 (read64Mem s11.mem (s11.reg 2#5 + 8#64)) := by
      rw [hs12_def]; rfl
    rw [← hs12_def] at hag12
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x1c := by rw [hs12_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs11_pc
    have hs12_mem : s12.mem = fc1.mem := by rw [hs12_eq, cpuPut_mem, cpuAdvance_mem, hs11_mem]
    have hs12_code : ∀ i < 48, s12.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs12_mem] using hfc1_code
    have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs12_eq, cpuPut_reg]; simp [hs11_2]
    have hs12_10 : s12.reg 10#5 = addr a.store := by rw [hs12_eq, cpuPut_reg]; simp [hs11_10]
    have hs12_11 : s12.reg 11#5 = BitVec.ofNat 64 a.slot := by
      rw [hs12_eq, cpuPut_reg_eq _ (by decide), hs11_mem, hs11_2]; exact hfc1_a1_saved
    have hs12_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      rw [hs12_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs11_pr r hr hne2
    -- 0x1c: c.addi a1, -1
    obtain ⟨m13, hm13, hb13, hag13⟩ := step_1c m12 s12 e.base hi1 lo1 hi2 lo2 hb12 hag12 hWin hBase4
      hImgRead0 hPad48 hPad49 hs12_code hs12_pc
    obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = cpuStep s12 inst1c := ⟨_, rfl⟩
    have hs13_eq : s13 = cpuPut (cpuAdvance s12 2) 11#5 (s12.reg 11#5 + (0xfff#12 : BitVec 12).signExtend 64) := by
      rw [hs13_def]; rfl
    rw [← hs13_def] at hag13
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x1e := by rw [hs13_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs12_pc
    have hs13_mem : s13.mem = fc1.mem := by rw [hs13_eq, cpuPut_mem, cpuAdvance_mem, hs12_mem]
    have hs13_code : ∀ i < 48, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs13_mem] using hfc1_code
    have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs13_eq, cpuPut_reg]; simp [hs12_2]
    have hs13_10 : s13.reg 10#5 = addr a.store := by rw [hs13_eq, cpuPut_reg]; simp [hs12_10]
    have hs13_11 : s13.reg 11#5 = BitVec.ofNat 64 (a.slot - 1) := by
      rw [hs13_eq, cpuPut_reg_eq _ (by decide), hs12_11, show (0xfff#12 : BitVec 12).signExtend 64 = -1#64 by decide,
        ← BitVec.sub_eq_add_neg]
      apply BitVec.eq_of_toNat_eq
      have hpos : 0 < a.slot := hEnt.2.2.1
      have hlt : a.slot < 2 ^ 64 := hEnt.2.2.2.1
      have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 a.slot := by
        show 1 ≤ (BitVec.ofNat 64 a.slot).toNat; simp [Nat.mod_eq_of_lt hlt]; omega
      rw [BitVec.toNat_sub_of_le hle]
      simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : a.slot - 1 < 2 ^ 64)]
    have hs13_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      rw [hs13_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs12_pr r hr hne2
    -- 0x1e: c.li a2, 0
    obtain ⟨m14, hm14, hb14, hag14⟩ := step_li12_at m13 s13 e.base hi1 lo1 hi2 lo2 hb13 hag13 hWin hBase4
      hImgRead0 hPad48 hPad49 hs13_code 0x1e (Or.inr rfl) hs13_pc
    obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = cpuStep s13 instLi12 := ⟨_, rfl⟩
    have hs14_eq : s14 = cpuPut (cpuAdvance s13 2) 12#5 0#64 := by rw [hs14_def]; rfl
    rw [← hs14_def] at hag14
    have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 0x20 := by rw [hs14_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs13_pc
    have hs14_mem : s14.mem = fc1.mem := by rw [hs14_eq, cpuPut_mem, cpuAdvance_mem, hs13_mem]
    have hs14_code : ∀ i < 48, s14.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs14_mem] using hfc1_code
    have hs14_2 : s14.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs14_eq, cpuPut_reg]; simp [hs13_2]
    have hs14_10 : s14.reg 10#5 = addr a.store := by rw [hs14_eq, cpuPut_reg]; simp [hs13_10]
    have hs14_11 : s14.reg 11#5 = BitVec.ofNat 64 (a.slot - 1) := by rw [hs14_eq, cpuPut_reg]; simp [hs13_11]
    have hs14_12 : s14.reg 12#5 = 0#64 := by rw [hs14_eq, cpuPut_reg_eq _ (by decide)]
    have hs14_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      rw [hs14_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]; exact hs13_pr r hr hne2
    -- 0x20: c.ldsp a3, 16(sp)
    obtain ⟨m15, hm15, hb15, hag15⟩ := step_ldsp_at m14 s14 e.base hi1 lo1 hi2 lo2 hb14 hag14 hWin hBase4
      hImgRead0 hPad48 hPad49 hs14_code 0x20 (by decide) (by decide) (by decide) hs14_pc 0x66c2#16 (by simp [linkedByte]; decide) 13#5 2#6 16#12 (by decide)
      (decLdsp 0x66c2#16 2#6 13#5 m14 hb14 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (by decide) rfl
      (by rw [hs14_2]; exact hSlot16.1) (by rw [hs14_2]; exact hSlot16.2) (by rw [hs14_2]; exact hSpan16) rfl
    obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = cpuStep s14 inst20 := ⟨_, rfl⟩
    have hs15_eq : s15 = cpuPut (cpuAdvance s14 2) 13#5 (read64Mem s14.mem (s14.reg 2#5 + 16#64)) := by
      rw [hs15_def]; rfl
    rw [← hs15_def] at hag15
    have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 0x22 := by rw [hs15_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs14_pc
    have hs15_mem : s15.mem = fc1.mem := by rw [hs15_eq, cpuPut_mem, cpuAdvance_mem, hs14_mem]
    have hs15_code : ∀ i < 48, s15.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs15_mem] using hfc1_code
    have hs15_2 : s15.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs15_eq, cpuPut_reg]; simp [hs14_2]
    have hs15_10 : s15.reg 10#5 = addr a.store := by rw [hs15_eq, cpuPut_reg]; simp [hs14_10]
    have hs15_11 : s15.reg 11#5 = BitVec.ofNat 64 (a.slot - 1) := by rw [hs15_eq, cpuPut_reg]; simp [hs14_11]
    have hs15_12 : s15.reg 12#5 = 0#64 := by rw [hs15_eq, cpuPut_reg]; simp [hs14_12]
    have hs15_13 : s15.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by
      rw [hs15_eq, cpuPut_reg_eq _ (by decide), hs14_mem, hs14_2]; exact hfc1_a2_saved
    have hs15_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      rw [hs15_eq, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance_reg]; exact hs14_pr r hr hne2
    -- 0x22: auipc ra, hi2
    have haw2_32 : readValue s15.mem s15.pc 4 = auipcWord hi2 := by
      rw [hs15_pc, readValue_code_4 s15 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0x22 (by decide) hs15_code]
      exact word32_bytes_roundtrip _
    have haw2_nrvc : isRVC (readValue s15.mem s15.pc 2) = false := by
      rw [hs15_pc, readValue_code_2 s15 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0x22 (by decide) hs15_code]
      exact haw_nrvc hi2
    obtain ⟨m16, hm16, hb16, hag16⟩ := step_auipc_at m15 s15 e.base hi1 lo1 hi2 lo2 hb15 hag15 hWin hBase4
      hImgRead0 hPad48 hPad49 0x22 (by decide) (by decide) hs15_pc hi2 haw2_32 haw2_nrvc
    obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = cpuStep s15 (instAuipc hi2) := ⟨_, rfl⟩
    have hs16_eq : s16 = cpuPut (cpuAdvance s15 4) 1#5 (s15.pc + (hi2 +++ 0#12).signExtend 64) := by rw [hs16_def]; rfl
    rw [← hs16_def] at hag16
    have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 0x26 := by rw [hs16_eq, cpuPut_pc, cpuAdvance_pc]; exact pc_add_off hWin (by decide) hs15_pc
    have hs16_mem : s16.mem = fc1.mem := by rw [hs16_eq, cpuPut_mem, cpuAdvance_mem, hs15_mem]
    have hs16_code : ∀ i < 48, s16.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by simpa [hs16_mem] using hfc1_code
    have hs16_1 : s16.reg 1#5 = e.base + 34#64 + (hi2.signExtend 64 <<< 12) := by
      rw [hs16_eq, cpuPut_reg_eq _ (by decide), hs15_pc, auipc_imm_eq]
    have hs16_2 : s16.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs16_eq, cpuPut_reg]; simp [hs15_2]
    have hs16_10 : s16.reg 10#5 = addr a.store := by rw [hs16_eq, cpuPut_reg]; simp [hs15_10]
    have hs16_11 : s16.reg 11#5 = BitVec.ofNat 64 (a.slot - 1) := by rw [hs16_eq, cpuPut_reg]; simp [hs15_11]
    have hs16_12 : s16.reg 12#5 = 0#64 := by rw [hs16_eq, cpuPut_reg]; simp [hs15_12]
    have hs16_13 : s16.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs16_eq, cpuPut_reg]; simp [hs15_13]
    have hs16_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      rw [hs16_eq, cpuPut_reg_ne _ hne.1 (by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), cpuAdvance_reg]
      exact hs15_pr r hr hne2
    -- 0x26: jalr ra, lo2(ra)
    have hjw2_32 : readValue s16.mem s16.pc 4 = jalrWord lo2 := by
      rw [hs16_pc, readValue_code_4 s16 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0x26 (by decide) hs16_code]
      exact word32_bytes_roundtrip _
    have hjw2_nrvc : isRVC (readValue s16.mem s16.pc 2) = false := by
      rw [hs16_pc, readValue_code_2 s16 e.base 48 (linkedByte hi1 lo1 hi2 lo2) 0x26 (by decide) hs16_code]
      exact hjw_nrvc lo2
    have hTarget2 : s16.reg 1#5 + lo2.signExtend 64 = cBase := by rw [hs16_1]; exact hAuipc2
    have hTarget2_mod2 : (s16.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by rw [hTarget2]; omega
    obtain ⟨m17, hm17, hb17, hag17⟩ := step_jalr_at m16 s16 e.base hi1 lo1 hi2 lo2 hb16 hag16 hWin hBase4
      hImgRead0 hPad48 hPad49 0x26 (by decide) (by decide) hs16_pc lo2 hjw2_32 hjw2_nrvc hTarget2_mod2
    obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = cpuStep s16 (instJalr lo2) := ⟨_, rfl⟩
    have hs17_eq : s17 = cpuPut { s16 with pc := cBase } 1#5 (e.base + BitVec.ofNat 64 0x2a) := by
      rw [hs17_def]; change cpuPut { s16 with pc := Sail.BitVec.update (s16.reg 1#5 + lo2.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s16 4).pc = _
      rw [sail_update_even _ hTarget2_mod2, hTarget2, cpuAdvance_pc, pc_add_off hWin (by decide) hs16_pc]
    rw [← hs17_def] at hag17
    have hs17_pc : s17.pc = cBase := by rw [hs17_eq, cpuPut_pc]
    have hs17_mem : s17.mem = fc1.mem := by rw [hs17_eq, cpuPut_mem, hs16_mem]
    have hs17_1 : s17.reg 1#5 = e.base + BitVec.ofNat 64 0x2a := by rw [hs17_eq, cpuPut_reg_eq _ (by decide)]
    have hs17_ra_even : (s17.reg 1#5).toNat % 2 = 0 := by
      rw [hs17_1]; exact pc_mod2_at e.base hBase4 hWin 0x2a (by decide) (by decide)
    have hs17_2 : s17.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_2
    have hs17_10 : s17.reg 10#5 = addr a.store := by rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_10
    have hs17_11 : s17.reg 11#5 = BitVec.ofNat 64 (a.slot - 1) := by rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_11
    have hs17_12 : s17.reg 12#5 = 0#64 := by rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_12
    have hs17_13 : s17.reg 13#5 = BitVec.ofNat 64 a.current_time_ms := by rw [hs17_eq, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs16_13
    have hs17_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; have hne := lp64d_preserved_ne hr
      have hne1 : BitVec.ofNat 5 r ≠ 1#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
      rw [hs17_eq, cpuPut_reg_ne _ hne.1 hne1]; exact hs16_pr r hr hne2
    have hs17_cPlaced : Lantern.RISCV64.lantern_is_within_slot_range.Placed cBase s17 := by
      refine ⟨hPlacedC1, hPlacedC21, fun i hi => ?_⟩
      have hin : Within cBase.toNat 114 (cBase + BitVec.ofNat 64 i) := by
        have hlt : cBase.toNat + i < 2 ^ 64 := by unfold RAMWindow at hPlacedC1; omega
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]
        omega
      have hns : ¬stack e (cBase + BitVec.ofNat 64 i) := (hCProps _ hin).2.1
      rw [hs17_mem, hfc1_out _ hns, ← hAdm.memory]; exact hPlacedC.2.2 i hi
    have hs17_spAl : (s17.reg 2#5).toNat % 16 = 0 := by rw [hs17_2]; exact (bv_sub_stack48 _ hRam hSpAl).2.1
    have hs17_spRAM : 0x80000000 ≤ (s17.reg 2#5).toNat ∧ (s17.reg 2#5).toNat ≤ 0x100000000 := by
      rw [hs17_2]; have h := bv_sub_stack48 _ hRam hSpAl; exact ⟨h.2.2.1, h.2.2.2⟩
    have hFields17 := cTraceInfo_of_mem hEnt s17.mem (fun q hq => by rw [hs17_mem]; exact hfc1_out q hq)
      (fun p hst => (hAdm.stackApart p hst).2.1)
    have hEntC2 : IsWithinSlotRange.spec.entry s17.mem (toPrevArgs a) := by
      have he := entry_toPrev hEnt
      have hdur_eq : slotDurationMs s17.mem (toPrevArgs a) = slotDurationMs m (toPrevArgs a) :=
        u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toPrevArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega)
          (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
            have hlt : a.store + STORE_SLOT_DURATION_MS + j < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this
              unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega
            change Within a.store STORE_FIXED _; unfold Within
            dsimp only [toPrevArgs]
            simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega))
          (fun q hq => by rw [hs17_mem]; exact hfc1_out q hq)
      have hdisp_eq : disparity s17.mem (toPrevArgs a) = disparity m (toPrevArgs a) :=
        u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toPrevArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega)
          (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
            have hlt : a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + j < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this
              unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega
            change Within a.store STORE_FIXED _; unfold Within
            dsimp only [toPrevArgs]
            simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega))
          (fun q hq => by rw [hs17_mem]; exact hfc1_out q hq)
      exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, by rw [hdur_eq]; exact he.2.2.2.2.2.1,
        by rw [hdisp_eq]; exact he.2.2.2.2.2.2⟩
    have hFlagC2_eq : IsWithinSlotRange.expectedFlag s17.mem (toPrevArgs a) =
        IsWithinSlotRange.expectedFlag m (toPrevArgs a) := by
      have hslot2 : (toPrevArgs a).slot < 2 ^ 64 := hEntC2.2.2.1
      have hz : (0 : Nat) < 2 ^ 64 := by decide
      rw [IsWithinSlotRange.expectedFlag_eq s17.mem (toPrevArgs a) hslot2 hz hEntC2.2.2.2.2.1,
        IsWithinSlotRange.expectedFlag_eq m (toPrevArgs a) hslot2 hz hEntC2.2.2.2.2.1]
      have hdur_eq : slotDurationMs s17.mem (toPrevArgs a) = slotDurationMs m (toPrevArgs a) :=
        u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toPrevArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega)
          (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
            have hlt : a.store + STORE_SLOT_DURATION_MS + j < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this
              unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega
            change Within a.store STORE_FIXED _; unfold Within
            dsimp only [toPrevArgs]
            simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            unfold STORE_SLOT_DURATION_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_SLOT_DURATION_MS at *; omega))
          (fun q hq => by rw [hs17_mem]; exact hfc1_out q hq)
      have hgen_eq : genesisTimeMs s17.mem (toPrevArgs a) = genesisTimeMs m (toPrevArgs a) :=
        u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toPrevArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_GENESIS_TIME_MS at *; omega)
          (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
            have hlt : a.store + STORE_GENESIS_TIME_MS + j < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this
              unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG at *; omega
            change Within a.store STORE_FIXED _; unfold Within
            dsimp only [toPrevArgs]
            simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG at *; omega))
          (fun q hq => by rw [hs17_mem]; exact hfc1_out q hq)
      have hdisp_eq : disparity s17.mem (toPrevArgs a) = disparity m (toPrevArgs a) :=
        u64At_readable_eq (e := e) (by have := hEnt.2.1; dsimp only [toPrevArgs]; unfold Fits at this; (try unfold Fits at ⊢); unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at this; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega)
          (fun j hj hst => (hAdm.stackApart _ hst).2.1 (by
            have hlt : a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + j < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this
              unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega
            change Within a.store STORE_FIXED _; unfold Within
            dsimp only [toPrevArgs]
            simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED STORE_CONFIG CONFIG_SIZE CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega))
          (fun q hq => by rw [hs17_mem]; exact hfc1_out q hq)
      simp [IsWithinSlotRange.isWithinSlotRangeNat, hdur_eq, hgen_eq, hdisp_eq]
    -- Call 2
    obtain ⟨mc2, fc2, evsC2, hCR2, hbc2, hagc2, hfc2_pc, hfc2_mem, _, _, hfc2_pr, hLenC2, hAccC2, hEvC2⟩ :=
      eval_callee cBase (toPrevArgs a) m17 s17 hag17 hb17 hs17_cPlaced hImgReadC hAllRW hPad114 hPad115
        hEnt.2.1 hEnt.1 hStorePerm hs17_pc hs17_10 hs17_11 hs17_12 hs17_13 hs17_ra_even
    have hfc2_10_nat : (fc2.reg 10#5).toNat = IsWithinSlotRange.expectedFlag m (toPrevArgs a) := by
      rw [← hFlagC2_eq]
      exact invoke_iwsr_equal hAdm hEntC2 rfl m17 s17 hs17_cPlaced hPad114 hPad115 hImgReadC hAllRW
        hb17 hag17 (fun _ => rfl) hs17_pc hs17_10 hs17_11 hs17_12 hs17_13
        hs17_spAl hs17_spRAM hs17_ra_even mc2 fc2 evsC2 hCR2.1
    have hfc2_pc' : fc2.pc = e.base + BitVec.ofNat 64 0x2a := by rw [hfc2_pc, hs17_1]
    have hfc2_2 : fc2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      have h := hfc2_pr 2 (by simp [lp64dPreservedRegs]); rw [h, hs17_2]
    have hfc2_pr' : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hfc2_pr r hr, hs17_pr r hr hne2]
    have hfc2_code : ∀ i < 48, fc2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
      simpa [hfc2_mem, hs17_mem] using hfc1_code
    have hfc2_ra_saved : read64Mem fc2.mem (fc2.reg 2#5 + 32#64) = e.cpu.reg 1#5 := by
      rw [hfc2_mem, hs17_mem, hfc2_2, ← hfc1_2]; exact hfc1_ra_saved
    have hLenC2' : evsC2.length = info2.1 := by
      simpa [info2, hs17_10, hs17_11, hs17_12, hs17_13, hFields17.1, hFields17.2.1, hFields17.2.2] using hLenC2
    have hAccC2' : evsC2.flatMap Event.accesses = info2.2 := by
      simpa [info2, hs17_10, hs17_11, hs17_12, hs17_13, hFields17.1, hFields17.2.1, hFields17.2.2] using hAccC2
    have hC2Rd : Contract.dataBytes e false evsC2 =
        (info2.2.flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
      have hRdF : (info2.2.filter fun a => a.write == false) = info2.2 := by
        rw [List.filter_eq_self]
        intro x hx; rcases cTraceInfo_acc_in _ _ _ _ _ _ _ hx with rfl | rfl | rfl <;> simp
      rw [Contract.dataBytes, hAccC2', hRdF]
    have hC2Wr : Contract.dataBytes e true evsC2 = [] := by
      have hWrNil : (info2.2.filter fun a => a.write == true) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; rcases cTraceInfo_acc_in _ _ _ _ _ _ _ hx with rfl | rfl | rfl <;> simp
      rw [Contract.dataBytes, hAccC2', hWrNil]; rfl
    have hC2Calls : Contract.calls e evsC2 = [] := by
      have : ∀ l : List Event, (∀ ev ∈ l, ev.target = none) → Contract.calls e l = [] := by
        intro l hl; induction l with
        | nil => rfl
        | cons hd tl ih =>
          have hhd := hl hd List.mem_cons_self
          have htl := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          unfold Contract.calls at *
          simp only [List.filterMap_cons, hhd, Option.map_none]
          exact htl
      exact this evsC2 fun ev hev => (hEvC2 ev hev).2
    have hC2Sp : ∀ ev ∈ evsC2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := fun ev hev => by
      rw [(hEvC2 ev hev).1, hs17_2]; exact h48_le
    obtain ⟨mf, f, evsEnd, hEndWalk, hEndLen, hf_pc, hf_10, hf_pr, hf_mem, hEndSp, hEndRd, hEndWr, hEndCalls⟩ :=
      eval_epilogue e m a hAdm hWin hBase4 hImgRead0 hPad48 hPad49 hi1 hi2 lo1 lo2 mc2 fc2 hbc2 hagc2
        hfc2_pc' hfc2_2 hfc2_pr' hfc2_ra_saved hfc2_code
    let evsMid := [mkEvent fc1 inst16, mkEvent s10 inst18, mkEvent s11 inst1a, mkEvent s12 inst1c,
      mkEvent s13 instLi12, mkEvent s14 inst20, mkEvent s15 (instAuipc hi2), mkEvent s16 (instJalr lo2)]
    have hMidWalk : SailDWalk e.canRead 0 mc1 fc1 mf f (evsMid ++ (evsC2 ++ evsEnd)) :=
      SailDWalk.step rfl rfl hm10 hs10_def hag10 <|
      SailDWalk.step rfl rfl hm11 hs11_def hag11 <|
      SailDWalk.step rfl rfl hm12 hs12_def hag12 <|
      SailDWalk.step rfl rfl hm13 hs13_def hag13 <|
      SailDWalk.step rfl rfl hm14 hs14_def hag14 <|
      SailDWalk.step rfl rfl hm15 hs15_def hag15 <|
      SailDWalk.step rfl rfl hm16 hs16_def hag16 <|
      SailDWalk.call rfl hm17 hs17_def hag17 (hCR2.2 mf f evsEnd hEndWalk)
    have hFullWalk := hPreWalk' hMidWalk
    have hf_10_nat : (f.reg 10#5).toNat = expectedFlag m a := by
      rw [hf_10]; change (fc2.reg 10#5).toNat = _; rw [hfc2_10_nat]
      rw [expectedFlag_eq_compose m a hEnt.2.2.1 hEnt.2.2.2.1 hEnt.2.2.2.2.1]
      simp [flg1, hflg1_eq0]
    have hf_out : ∀ q, ¬stack e q → f.mem q = m q := fun q hq => by
      rw [hf_mem, hfc2_mem, hs17_mem]; exact hfc1_out q hq
    have hMidRd : Contract.dataBytes e false evsMid = [] := by
      have hstk : ∀ off, off + 8 ≤ 48 → ∀ j < 8,
          stack e (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun off hoff j hj =>
        within_stack48 hBound hRam off hoff j hj
      unfold Contract.dataBytes
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [evsMid, List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccessesAt,
        hs11_2, hs14_2, hs10_2] at hp
      change p ∈ List.flatMap DataAccess.addresses
        [⟨false, e.cpu.reg 2#5 - 48#64, 8⟩, ⟨false, e.cpu.reg 2#5 - 48#64 + 8#64, 8⟩,
         ⟨false, e.cpu.reg 2#5 - 48#64 + 16#64, 8⟩] at hp
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
        List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have hst := hstk 0 (by decide) j hj; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst; simp [hst]
      · have hst := hstk 8 (by decide) j hj; simp [hst]
      · have hst := hstk 16 (by decide) j hj; simp [hst]
    have hMidWr : Contract.dataBytes e true evsMid = [] := by
      simp [evsMid, Contract.dataBytes, mkEvent, dataAccessesAt]
    have hMidCalls : Contract.calls e evsMid = ["lantern_is_within_slot_range"] := by
      have ht2 : Sail.BitVec.update (s16.reg 1#5 + lo2.signExtend 64) 0 0#1 = cBase := by
        rw [sail_update_even _ hTarget2_mod2, hTarget2]
      simp [evsMid, Contract.calls, mkEvent, targetAt, ht2, hCallee]
    refine ⟨mf, f, evsPre ++ (evsC1 ++ (evsMid ++ (evsC2 ++ evsEnd))), hFullWalk, hf_10_nat, ⟨hf_pc, hf_pr⟩, hf_out, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [eq_false hflg1, ite_false]; simp only [List.length_append, hPreLen, hLenC1', hLenC2', hEndLen, evsMid]; dsimp only [info1, info2, dur, gen, disp]; simp; omega
    · simp only [eq_false hflg1, ite_false]; simp only [dataBytes_append, hPreRd, hC1Rd, hMidRd, hC2Rd, hEndRd, List.nil_append, List.append_nil]
      dsimp only [info1, info2, dur, gen, disp]; simp [List.flatMap_append, List.filter_append]
    · simp only [dataBytes_append, hPreWr, hC1Wr, hMidWr, hC2Wr, hEndWr, List.append_nil]
    · simp only [eq_false hflg1, ite_false]; simp only [calls_append, hPreCalls, hC1Calls, hMidCalls, hC2Calls, hEndCalls, List.append_nil]
      rfl
    · unfold Contract.stackUse
      apply Nat.le_antisymm
      · suffices hfold : ∀ (l : List Nat) acc, acc ≤ 48 → (∀ x ∈ l, x ≤ 48) → l.foldl max acc ≤ 48 by
          apply hfold _ 0 (by decide)
          intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨ev, hev, rfl⟩
          simp only [evsMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with hev | hev | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev | hev
          · exact hPreSp ev hev
          · exact hC1Sp ev hev
          · change (e.cpu.reg 2#5 - fc1.reg 2#5).toNat ≤ 48; rw [hfc1_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s10.reg 2#5).toNat ≤ 48; rw [hs10_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s11.reg 2#5).toNat ≤ 48; rw [hs11_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s12.reg 2#5).toNat ≤ 48; rw [hs12_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s13.reg 2#5).toNat ≤ 48; rw [hs13_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s14.reg 2#5).toNat ≤ 48; rw [hs14_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s15.reg 2#5).toNat ≤ 48; rw [hs15_2]; exact h48_le
          · change (e.cpu.reg 2#5 - s16.reg 2#5).toNat ≤ 48; rw [hs16_2]; exact h48_le
          · exact hC2Sp ev hev
          · exact hEndSp ev hev
        intro (l : List Nat); induction l with
        | nil => intro acc hacc _; exact hacc
        | cons hd tl ih =>
          intro acc hacc hl; simp only [List.foldl_cons]
          exact ih _ (Nat.max_le.mpr ⟨hacc, hl hd List.mem_cons_self⟩) fun y hy => hl y (List.mem_cons_of_mem _ hy)
      · have hmem48 : 48 ∈ (evsPre ++ (evsC1 ++ (evsMid ++ (evsC2 ++ evsEnd)))).map
            (fun ev => (e.cpu.reg 2 - ev.sp).toNat) := by
          rcases hPreMem48 with ⟨ev0, hev0, hsp48⟩
          rw [List.mem_map]
          exact ⟨ev0, by simp [hev0], hsp48⟩
        have hfg : ∀ (l : List Nat) acc x, x ∈ l → x ≤ l.foldl max acc := by
          intro (l : List Nat); induction l with
          | nil => intro _ _ h; cases h
          | cons hd tl ih =>
            intro acc x hx; simp only [List.foldl_cons]
            rcases List.mem_cons.mp hx with rfl | htl
            · have hmono : ∀ (ys : List Nat) b, b ≤ ys.foldl max b := by
                intro (ys : List Nat); induction ys with
                | nil => intro _; exact Nat.le_refl _
                | cons _ _ ih' => intro b; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
              exact Nat.le_trans (Nat.le_max_right _ _) (hmono _ _)
            · exact ih _ _ htl
        exact hfg _ 0 48 hmem48

/-! ## Top-Level Equivalence, Public Trace, & Non-Vacuity -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hAdm
  rcases hAdm with ⟨⟨v, hv, hImg⟩, hAdmBase⟩
  obtain ⟨mf, f, evs, hWalk, hStatus, hRet, hMemOut, hLen, hRd, hWr, hCalls, hStk⟩ :=
    eval_fn e m a v hv hImg hAdmBase hEnt
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, ?_, rfl⟩⟩, ?_⟩
  · have hExecEq : e.execRun = SailDWalk e.canRead 0 := hImg.2.2.2.2.2.2.1
    simpa [hExecEq] using hWalk
  · intro f' r' hExec'
    rcases f' with ⟨mf', f'cpu⟩
    rcases hExec' with ⟨evs', hWalk', rfl⟩
    have hExecEq : e.execRun = SailDWalk e.canRead 0 := hImg.2.2.2.2.2.2.1
    rw [hExecEq] at hWalk'
    obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hWalk hWalk'
    exact ⟨by refine
      { result := hStatus
        writes := fun q hq => by
          change q ∈ Contract.dataBytes e true evs at hq; rw [hWr] at hq; cases hq
        reads := fun q hq => by
          change q ∈ Contract.dataBytes e false evs at hq
          rw [hRd] at hq
          have hq' := (List.mem_filter.mp hq).1
          have hFit := hEnt.2.1
          have hOff : ∀ off, off + 8 ≤ STORE_FIXED →
              q ∈ DataAccess.addresses ⟨false, addr a.store + BitVec.ofNat 64 off, 8⟩ →
              Within a.store STORE_FIXED q := fun off hoff hQ' => by
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hQ'
            rcases hQ' with ⟨j, hj, rfl⟩
            have hlt : a.store + off + j < 2 ^ 64 := by unfold Fits at hFit; omega
            have hnat : (addr a.store + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = a.store + off + j := by
              simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Fits at hFit; omega : a.store < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : a.store + off < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt hlt]
            unfold Within; rw [hnat]; omega
          have hAccMem : ∃ acc, (acc ∈ (cTraceInfo (addr a.store) (BitVec.ofNat 64 a.slot) 0#64 (BitVec.ofNat 64 a.current_time_ms)
              (BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS)))
              (BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS)))
              (BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)))).2 ∨
              acc ∈ (cTraceInfo (addr a.store) (BitVec.ofNat 64 (a.slot - 1)) 0#64 (BitVec.ofNat 64 a.current_time_ms)
              (BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS)))
              (BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS)))
              (BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)))).2) ∧
              q ∈ DataAccess.addresses acc := by
            by_cases hfl : IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0
            · simp only [eq_true hfl, ite_true, List.mem_flatMap] at hq'
              rcases hq' with ⟨acc, hacc, hm⟩; exact ⟨acc, Or.inl hacc, hm⟩
            · simp only [eq_false hfl, ite_false, List.mem_flatMap, List.mem_append] at hq'
              rcases hq' with ⟨acc, hacc, hm⟩; exact ⟨acc, hacc, hm⟩
          rcases hAccMem with ⟨acc, hacc, hmem_acc⟩
          have hAccIn : acc = ⟨false, addr a.store + 416#64, 8⟩ ∨
              acc = ⟨false, addr a.store + 16#64, 8⟩ ∨
              acc = ⟨false, addr a.store + 640#64, 8⟩ := by
            rcases hacc with hacc | hacc <;> exact cTraceInfo_acc_in _ _ _ _ _ _ _ hacc
          rcases hAccIn with rfl | rfl | rfl
          · exact Or.inl (hOff 416 (by decide) hmem_acc)
          · exact Or.inl (hOff 16 (by decide) hmem_acc)
          · exact Or.inl (hOff 640 (by decide) hmem_acc)
        unchanged := fun q _ _ hNotS => hMemOut q hNotS
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ Contract.calls e evs at hc; rw [hCalls] at hc
          by_cases hfl : IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0 <;>
            simp [hfl] at hc <;> subst hc <;> simp [spec, IsCurrentOrNextSlot.spec]
        stack := by change Contract.stackUse e evs ≤ 48; rw [hStk]; decide
        steps := by
          change evs.length ≤ stepBound m a; rw [hLen]; unfold stepBound
          have h1 := cTraceInfo_len_le (addr a.store) (BitVec.ofNat 64 a.slot) 0#64 (BitVec.ofNat 64 a.current_time_ms)
            (BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS)))
            (BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS)))
            (BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)))
          have h2 := cTraceInfo_len_le (addr a.store) (BitVec.ofNat 64 (a.slot - 1)) 0#64 (BitVec.ofNat 64 a.current_time_ms)
            (BitVec.ofNat 64 (u64At m (a.store + STORE_SLOT_DURATION_MS)))
            (BitVec.ofNat 64 (u64At m (a.store + STORE_GENESIS_TIME_MS)))
            (BitVec.ofNat 64 (u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)))
          by_cases hfl : IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0 <;> simp [hfl] <;> omega
        effects := rfl }, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  rcases hadm1 with ⟨⟨v1, hv1, hImg1⟩, hAdm1⟩
  rcases hadm2 with ⟨⟨v2, hv2, hImg2⟩, hAdm2⟩
  obtain ⟨mf1, f1', evs1, hw1, _, _, _, hlen1, hrd1, hwr1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a v1 hv1 hImg1 hAdm1 he1
  obtain ⟨mf2, f2', evs2, hw2, _, _, _, hlen2, hrd2, hwr2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a v2 hv2 hImg2 hAdm2 he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 : e₁.execRun = SailDWalk e₁.canRead 0 := hImg1.2.2.2.2.2.2.1
  have hExecEq2 : e₂.execRun = SailDWalk e₂.canRead 0 := hImg2.2.2.2.2.2.2.1
  rw [hExecEq1] at hw1'
  rw [hExecEq2] at hw2'
  obtain ⟨_, rfl, rfl⟩ := SailDWalk.unique hw1 hw1'
  obtain ⟨_, rfl, rfl⟩ := SailDWalk.unique hw2 hw2'
  have hFieldEq : ∀ off, off + 8 ≤ STORE_FIXED → u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
    intro off hoff
    unfold u64At
    suffices ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w by
      simpa using this 8 0 (by omega)
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro k hk; unfold readLE
      have hwithin : Within a.store STORE_FIXED (addr (a.store + off + k)) := by
        have hlt : a.store + off + k < 2 ^ 64 := by have := he1.2.1; unfold Fits at this; omega
        unfold Within; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      have hmem := hmemPub (addr (a.store + off + k)) hwithin (fun h => False.elim h)
      have hb : byteAt m₁ (a.store + off + k) = byteAt m₂ (a.store + off + k) := by simp [byteAt, hmem]
      rw [hb, show a.store + off + k + 1 = a.store + off + (k + 1) from by omega, ih (k + 1) (by omega)]
  have hdur_eq := hFieldEq STORE_SLOT_DURATION_MS (by decide)
  have hgen_eq := hFieldEq STORE_GENESIS_TIME_MS (by decide)
  have hdisp_eq := hFieldEq STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY (by decide)
  have hflg1_eq : IsWithinSlotRange.expectedFlag m₁ (toCurrArgs a) =
      IsWithinSlotRange.expectedFlag m₂ (toCurrArgs a) := by
    have he1' := entry_toCurr he1
    have he2' := entry_toCurr he2
    rw [IsWithinSlotRange.expectedFlag_eq _ _ he1'.2.2.1 he1'.2.2.2.1 he1'.2.2.2.2.1,
      IsWithinSlotRange.expectedFlag_eq _ _ he2'.2.2.1 he2'.2.2.2.1 he2'.2.2.2.2.1]
    simp only [IsWithinSlotRange.isWithinSlotRangeNat, slotDurationMs, genesisTimeMs, disparity,
      toCurrArgs, hdur_eq, hgen_eq, hdisp_eq]
    by_cases hc : a.slot * u64At m₂ (a.store + STORE_SLOT_DURATION_MS) +
        u64At m₂ (a.store + STORE_GENESIS_TIME_MS) ≤
        a.current_time_ms + u64At m₂ (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) ∧
      a.current_time_ms ≤ (a.slot + 1) * u64At m₂ (a.store + STORE_SLOT_DURATION_MS) +
        u64At m₂ (a.store + STORE_GENESIS_TIME_MS) +
        u64At m₂ (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) <;> simp [hc]
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hstack_eq : ∀ p, stack e₁' p ↔ stack e₂' p := fun p => by unfold stack; rw [hsp, hbound]
  have himg_eq : ∀ p, image e₁' p ↔ image e₂' p := fun p => by unfold image; rw [hbase, htext]
  have hpred : (fun p => !decide (stack e₁' p) && !decide (image e₁' p)) =
      (fun p => !decide (stack e₂' p) && !decide (image e₂' p)) := by
    funext p
    have h1 : decide (stack e₁' p) = decide (stack e₂' p) := decide_eq_decide.mpr (hstack_eq p)
    have h2 : decide (image e₁' p) = decide (image e₂' p) := decide_eq_decide.mpr (himg_eq p)
    rw [h1, h2]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change Contract.dataBytes e₁' false evs1 = Contract.dataBytes e₂' false evs2
    rw [hrd1, hrd2, hflg1_eq, hdur_eq, hgen_eq, hdisp_eq]; dsimp only [e₁', e₂'] at hpred; rw [hpred]
  · change Contract.dataBytes e₁' true evs1 = Contract.dataBytes e₂' true evs2; rw [hwr1, hwr2]
  · change Contract.calls e₁' evs1 = Contract.calls e₂' evs2; rw [hcalls1, hcalls2, hflg1_eq]
  · change evs1.length = evs2.length; rw [hlen1, hlen2, hflg1_eq, hdur_eq, hgen_eq, hdisp_eq]

/-! ### Non-Vacuity Witness -/

private def nvBase : Addr := 0x80000000#64
private def nvCBase : Addr := 0x80000100#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80000800#64
private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0x0f2#12
private def nvHi2 : BitVec 20 := 0#20
private def nvLo2 : BitVec 12 := 0x0de#12
private def nvArgs : Args := ⟨0x80002000, 10, 200000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < 48 then linkedByte nvHi1 nvLo1 nvHi2 nvLo2 (p - nvBase).toNat
  else if (p - nvCBase).toNat < 114 then cByte (p - nvCBase).toNat
  else if p = BitVec.ofNat 64 (0x80002000 + STORE_SLOT_DURATION_MS) then 1#8
  else 0#8

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80000000 ≤ q && q < 0x80000000 + fetchTextBytes) ||
    (0x80000100 ≤ q && q < 0x80000174) ||
    (0x80002000 ≤ q && q < 0x80002000 + STORE_FIXED) ||
    (0x90000000 - 48 ≤ q && q < 0x90000000)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    0x90000000 - 48 ≤ q && q < 0x90000000

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.slot
      else if r = 12#5 then BitVec.ofNat 64 nvArgs.current_time_ms
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range fetchTextBytes).map (0x80000000 + ·) ++
  (List.range 116).map (0x80000100 + ·) ++
  (List.range STORE_FIXED).map (0x80002000 + ·) ++
  (List.range 48).map (0x8fffffd0 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    have hdisj : ∀ a1 l1 a2 l2, a1 + l1 ≤ a2 →
        ∀ x ∈ (List.range l1).map (a1 + ·), ∀ y ∈ (List.range l2).map (a2 + ·), (x == y) = false := by
      intro a1 l1 a2 l2 hle x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩; simp; omega
    have p1 : ((List.range fetchTextBytes).map (0x80000000 + ·) ++
        (List.range 116).map (0x80000100 + ·)).Pairwise (fun x y => (x == y) = false) := by
      rw [List.pairwise_append]
      exact ⟨pairwise_range_map _ _, pairwise_range_map _ _, hdisj _ _ _ _ (by decide)⟩
    have p2 : (((List.range fetchTextBytes).map (0x80000000 + ·) ++
        (List.range 116).map (0x80000100 + ·)) ++
        (List.range STORE_FIXED).map (0x80002000 + ·)).Pairwise (fun x y => (x == y) = false) := by
      rw [List.pairwise_append]
      refine ⟨p1, pairwise_range_map _ _, fun x hx y hy => ?_⟩
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hdisj 0x80000000 fetchTextBytes 0x80002000 STORE_FIXED (by decide) x hx y hy
      · exact hdisj 0x80000100 116 0x80002000 STORE_FIXED (by decide) x hx y hy
    rw [List.pairwise_append]
    refine ⟨p2, pairwise_range_map _ _, fun x hx y hy => ?_⟩
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hdisj 0x80000000 fetchTextBytes 0x8fffffd0 48 (by decide) x hx y hy
    · exact hdisj 0x80000100 116 0x8fffffd0 48 (by decide) x hx y hy
    · exact hdisj 0x80002000 STORE_FIXED 0x8fffffd0 48 (by unfold STORE_FIXED CONFIG_SIZE; decide) x hx y hy
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (((0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + fetchTextBytes) ∨
                 (0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000174)) ∨
                (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED)) ∨
               (0x90000000 - 48 ≤ p.toNat ∧ p.toNat < 0x90000000) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with ((h | h) | h) | h
      · left; left; left; exact ⟨p.toNat - 0x80000000, by omega, by omega⟩
      · left; left; right; exact ⟨p.toNat - 0x80000100, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x8fffffd0, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 48
      calleeName := fun a => if a = nvCBase then "lantern_is_within_slot_range" else ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase fetchTextBytes ∧ nvBase.toNat % 4 = 0 ∧
        nvCanRead (nvBase + 48#64) 1 = true ∧ nvCanRead (nvBase + 49#64) 1 = true ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailDWalk nvCanRead 0 }
  have hplaced : RAMWindow nvBase fetchTextBytes ∧ nvBase.toNat % 4 = 0 ∧
      nvCanRead (nvBase + 48#64) 1 = true ∧ nvCanRead (nvBase + 49#64) 1 = true ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i := by
    refine ⟨by decide, by decide, by decide, by decide, fun i hi => ?_⟩
    have hi48 : i < 48 := hi
    have hsub : (nvBase + BitVec.ofNat 64 i - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [nvCpu, nvMem, hsub, hi48]
  have hplacedC : Lantern.RISCV64.lantern_is_within_slot_range.Placed nvCBase nvCpu := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hsub : (nvCBase + BitVec.ofNat 64 i - nvCBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsubB : ¬((nvCBase + BitVec.ofNat 64 i - nvBase).toNat < 48) := by
      have hnat : (nvCBase + BitVec.ofNat 64 i - nvBase).toNat = 0x100 + i := by
        have : (nvCBase + BitVec.ofNat 64 i - nvBase) = BitVec.ofNat 64 (0x100 + i) := by
          apply BitVec.eq_of_toNat_eq; simp [nvCBase, nvBase]; omega
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    change nvMem (nvCBase + BitVec.ofNat 64 i) = _
    dsimp only [nvMem]
    simp only [hsubB, ↓reduceIte, hsub, hi]
    rfl
  have hv : ⟨none, .mainnet, some .gloas, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .gloas, 0⟩ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, by decide, nvCBase, nvHi1, nvHi2, nvLo1, nvLo2,
      by simp [e], by decide, by decide, rfl, hplacedC, by decide, by decide, fun q hq => ?_⟩
    · intro p hp
      have hp' : (((0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + fetchTextBytes) ∨
                   (0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000174)) ∨
                  (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED)) ∨
                 (0x90000000 - 48 ≤ p.toNat ∧ p.toNat < 0x90000000) := by
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
      rcases hp' with ((h | h) | h) | h
      · exact ⟨by unfold fetchTextBytes at h; omega, by unfold fetchTextBytes at h; omega⟩
      · exact ⟨by omega, by omega⟩
      · unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at h; exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · unfold Within at hq
      have hcb : nvCBase.toNat = 0x80000100 := rfl
      rw [hcb] at hq
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt q.isLt] using
          Or.inl (Or.inl (Or.inr ⟨hq.1, by omega⟩))
      · simp [e, stack, nvCpu, nvSp, CPU.reg]; omega
      · simp [e, image, Within, nvBase]; rw [show bytes0.size = 48 from rfl]; omega
      · simp [e, nvCanWrite, Nat.mod_eq_of_lt q.isLt]; omega
  have hdur_pos : 0 < slotDurationMs nvMem (toCurrArgs nvArgs) := by
    unfold slotDurationMs u64At readLE byteAt nvMem nvBase nvCBase toCurrArgs nvArgs
      STORE_SLOT_DURATION_MS CONFIG_SLOT_DURATION_MS
    decide
  have hclk_lt : nvArgs.current_time_ms + disparity nvMem (toCurrArgs nvArgs) < 2 ^ 64 - 1 := by
    unfold disparity u64At readLE byteAt nvMem nvBase nvCBase toCurrArgs nvArgs
      STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY
    decide
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by unfold Fits STORE_FIXED CONFIG_SIZE nvArgs; decide,
    by decide, by decide, by decide, hdur_pos, hclk_lt⟩, ⟨⟨_, hv, him⟩, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        unfold Within at hp
        have hsz : bytes0.size = 48 := rfl
        rw [hsz] at hp
        have hft : fetchTextBytes = 50 := by unfold fetchTextBytes; rfl
        have hnb : nvBase.toNat = 0x80000000 := rfl
        rw [hnb] at hp
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, nvBase] using
          Or.inl (Or.inl (Or.inl ⟨hp.1, by rw [hft]; omega⟩))
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        change i < 3 at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        change x ∈ [nvArgs.store, nvArgs.slot, nvArgs.current_time_ms] at hx
        cases hx with
        | head => dsimp only [nvArgs]; decide
        | tail _ hx => cases hx with
          | head => dsimp only [nvArgs]; decide
          | tail _ hx => cases hx with
            | head => dsimp only [nvArgs]; decide
            | tail _ hx => cases hx
      spAligned := by decide
      stackBound := rfl
      stackRAM := by change 0x80000000 + 48 ≤ nvSp.toNat ∧ nvSp.toNat ≤ 0x100000000; decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp : e.cpu.reg 2 = 0x90000000#64 := rfl
        simp only [stack] at hp
        rw [hsp, show (0x90000000#64 : Addr).toNat = 0x90000000 from rfl, show e.bound = 48 from rfl] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [show e.textBytes = 48 from rfl, show nvBase.toNat = 0x80000000 from rfl]; omega
        · change ¬Within nvArgs.store STORE_FIXED p; unfold Within STORE_FIXED STORE_CONFIG CONFIG_SIZE nvArgs; dsimp only; omega
        · intro h; cases h
      dataApart := fun p hp => by cases hp
      stackPerm := fun p hp => by
        simp only [e, stack, nvCpu, nvSp, CPU.reg] at hp
        refine ⟨?_, ?_⟩
        · simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using
            Or.inr hp
        · simpa [e, nvCanWrite, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
      readPerm := fun p hp => by
        change Within nvArgs.store STORE_FIXED p at hp
        unfold Within nvArgs at hp
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using
          Or.inl (Or.inr hp)
      writePerm := fun p hp => by cases hp }

end Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot

namespace Lantern.RISCV64.lantern_is_current_or_next_slot

abbrev spec := Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot.spec
abbrev machine := Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot.stepBound

theorem equal : Lantern.Reference.IsCurrentOrNextSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot.equal

theorem publicTrace : Lantern.Reference.IsCurrentOrNextSlot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot.publicTrace

theorem nonVacuity : ∃ e m a,
    Lantern.Reference.IsCurrentOrNextSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_current_or_next_slot.nonVacuity

end Lantern.RISCV64.lantern_is_current_or_next_slot

end
