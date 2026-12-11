import LanternReference.GetValidatorChurnLimit
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_validator_churn_limitImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_get_validator_churn_limit`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetValidatorChurnLimit.spec` (backed by
`EthLib.Consensus.Accessors.getValidatorChurnLimit`) across `.mainnet` and `.minimal`
presets and `phase0..deneb` on RISC-V (`linux` and `macos`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_validator_churn_limit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_validator_churn_limit
open Lantern.Reference
open Lantern.Reference.GetValidatorChurnLimit
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetValidatorChurnLimit.spec
abbrev argsList := Lantern.Reference.GetValidatorChurnLimit.argsList

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 90
  | .minimal => 86

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

def loopOff : Preset → Nat
  | .mainnet => 36
  | .minimal => 32

def tailOff (p : Preset) : Nat := loopOff p + 28

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  match p with
  | .mainnet =>
    let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
    let patched : UInt8 :=
      if relocations0 = [
          ⟨0x24, ".local+0x40", "R_RISCV_RVC_JUMP"⟩,
          ⟨0x2e, ".local+0x38", "R_RISCV_BRANCH"⟩,
          ⟨0x32, ".local+0x38", "R_RISCV_BRANCH"⟩,
          ⟨0x3e, ".local+0x24", "R_RISCV_RVC_BRANCH"⟩,
          ⟨0x4c, ".local+0x52", "R_RISCV_BRANCH"⟩] then
        if i = 0x24 then 0x91
        else if i = 0x25 then 0xcf
        else if i = 0x2f then 0xe5
        else if i = 0x33 then 0xf3
        else if i = 0x3e then 0xdd
        else if i = 0x3f then 0xb7
        else if i = 0x4d then 0xf3
        else raw
      else raw
    BitVec.ofNat 8 patched.toNat
  | .minimal =>
    let raw : UInt8 := if h : i < bytes1.size then bytes1[i] else 0
    let patched : UInt8 :=
      if relocations1 = [
          ⟨0x20, ".local+0x3c", "R_RISCV_RVC_JUMP"⟩,
          ⟨0x2a, ".local+0x34", "R_RISCV_BRANCH"⟩,
          ⟨0x2e, ".local+0x34", "R_RISCV_BRANCH"⟩,
          ⟨0x3a, ".local+0x20", "R_RISCV_RVC_BRANCH"⟩,
          ⟨0x48, ".local+0x4e", "R_RISCV_BRANCH"⟩] then
        if i = 0x20 then 0x91
        else if i = 0x21 then 0xcf
        else if i = 0x2b then 0xe5
        else if i = 0x2f then 0xf3
        else if i = 0x3a then 0xdd
        else if i = 0x3b then 0xb7
        else if i = 0x49 then 0xf3
        else raw
      else raw
    BitVec.ofNat 8 patched.toNat

def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1) +++ linkedByte p off)

def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3) +++ linkedByte p (off + 2)) +++
    linkedByte p (off + 1)) +++ linkedByte p off)

private theorem presetText_le_fetchText (p : Preset) :
    presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

/-! ### Exact Byte Checks -/

private theorem ch_00 (p : Preset) : lHalf p 0 = 0x7914#16          := by cases p <;> decide
private theorem ch_m_02 : lHalf .mainnet 2 = 0x8295#16             := by decide
private theorem cw_m_04 : lWord .mainnet 4 = 0x000808b7#32         := by decide
private theorem cw_m_08 : lWord .mainnet 8 = 0x13088893#32         := by decide
private theorem ch_m_0c : lHalf .mainnet 12 = 0x98aa#16            := by decide
private theorem cw_m_0e : lWord .mainnet 14 = 0x0008b783#32        := by decide
private theorem cw_m_12 : lWord .mainnet 18 = 0x000808b7#32        := by decide
private theorem cw_m_16 : lWord .mainnet 22 = 0x12888893#32        := by decide
private theorem ch_m_1a : lHalf .mainnet 26 = 0x98aa#16            := by decide
private theorem cw_m_1c : lWord .mainnet 28 = 0x0008b703#32        := by decide
private theorem ch_m_20 : lHalf .mainnet 32 = 0x972a#16            := by decide
private theorem ch_m_22 : lHalf .mainnet 34 = 0x4281#16            := by decide

private theorem ch_n_02 : lHalf .minimal 2 = 0x828d#16             := by decide
private theorem ch_n_04 : lHalf .minimal 4 = 0x6885#16             := by decide
private theorem cw_n_06 : lWord .minimal 6 = 0x13088893#32         := by decide
private theorem ch_n_0a : lHalf .minimal 10 = 0x98aa#16            := by decide
private theorem cw_n_0c : lWord .minimal 12 = 0x0008b783#32        := by decide
private theorem ch_n_10 : lHalf .minimal 16 = 0x6885#16            := by decide
private theorem cw_n_12 : lWord .minimal 18 = 0x12888893#32        := by decide
private theorem ch_n_16 : lHalf .minimal 22 = 0x98aa#16            := by decide
private theorem cw_n_18 : lWord .minimal 24 = 0x0008b703#32        := by decide
private theorem ch_n_1c : lHalf .minimal 28 = 0x972a#16            := by decide
private theorem ch_n_1e : lHalf .minimal 30 = 0x4281#16            := by decide

private theorem ch_lp_00 (p : Preset) : lHalf p (loopOff p) = 0xcf91#16         := by cases p <;> decide
private theorem cw_lp_02 (p : Preset) : lWord p (loopOff p + 2) = 0x06873303#32 := by cases p <;> decide
private theorem cw_lp_06 (p : Preset) : lWord p (loopOff p + 6) = 0x07073383#32 := by cases p <;> decide
private theorem cw_lp_0a (p : Preset) : lWord p (loopOff p + 10) = 0x0066e563#32 := by cases p <;> decide
private theorem cw_lp_0e (p : Preset) : lWord p (loopOff p + 14) = 0x0076f363#32 := by cases p <;> decide
private theorem ch_lp_12 (p : Preset) : lHalf p (loopOff p + 18) = 0x0285#16     := by cases p <;> decide
private theorem cw_lp_14 (p : Preset) : lWord p (loopOff p + 20) = 0x08070713#32 := by cases p <;> decide
private theorem ch_lp_18 (p : Preset) : lHalf p (loopOff p + 24) = 0x17fd#16     := by cases p <;> decide
private theorem ch_lp_1a (p : Preset) : lHalf p (loopOff p + 26) = 0xb7dd#16     := by cases p <;> decide

private theorem cw_tl_00 (p : Preset) : lWord p (tailOff p) = 0x0a05b303#32      := by cases p <;> decide
private theorem cw_tl_04 (p : Preset) : lWord p (tailOff p + 4) = 0x0262d2b3#32  := by cases p <;> decide
private theorem cw_tl_08 (p : Preset) : lWord p (tailOff p + 8) = 0x0985b303#32  := by cases p <;> decide
private theorem cw_tl_0c (p : Preset) : lWord p (tailOff p + 12) = 0x0062f363#32 := by cases p <;> decide
private theorem ch_tl_10 (p : Preset) : lHalf p (tailOff p + 16) = 0x829a#16     := by cases p <;> decide
private theorem cw_tl_12 (p : Preset) : lWord p (tailOff p + 18) = 0x00563023#32 := by cases p <;> decide
private theorem ch_tl_16 (p : Preset) : lHalf p (tailOff p + 22) = 0x4501#16     := by cases p <;> decide
private theorem ch_tl_18 (p : Preset) : lHalf p (tailOff p + 24) = 0x8082#16     := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iCldSlot : instruction := .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev iCsrli5  : instruction := .Make_instruction_C (.C_SRLI (5#6, .Cregidx 5#3))
private abbrev iCsrli3  : instruction := .Make_instruction_C (.C_SRLI (3#6, .Cregidx 5#3))
private abbrev iLui80   : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev iClui1   : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi17  (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd15    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))
private abbrev iLd14    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev iCadd14  : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))
private abbrev iCli5    : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))

private abbrev iBeqz    : instruction := .Make_instruction_C (.C_BEQZ (14#8, .Cregidx 7#3))
private abbrev iLdAct   : instruction := .Make_instruction_L (.LOAD (0x068#12, .Regidx 14#5, .Regidx 6#5, false, 8))
private abbrev iLdExit  : instruction := .Make_instruction_L (.LOAD (0x070#12, .Regidx 14#5, .Regidx 7#5, false, 8))
private abbrev iBltu    : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 6#5, .Regidx 13#5, .BLTU))
private abbrev iBgeuLp  : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 13#5, .BGEU))
private abbrev iCaddi5  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 5#5))
private abbrev iAddi14  : instruction := .Make_instruction_I (.ITYPE (0x080#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
private abbrev iCaddi15 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev iCj      : instruction := .Make_instruction_C (.C_J (0x7f3#11))

private abbrev iLdQuot  : instruction := .Make_instruction_L (.LOAD (0x0a0#12, .Regidx 11#5, .Regidx 6#5, false, 8))
private abbrev iDivu    : instruction := .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, true))
private abbrev iLdMin   : instruction := .Make_instruction_L (.LOAD (0x098#12, .Regidx 11#5, .Regidx 6#5, false, 8))
private abbrev iBgeuTl  : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 5#5, .BGEU))
private abbrev iCmv     : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5))
private abbrev iSd      : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev iCli10   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet     : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem dec_cldSlot (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7914#16).run m = .ok iCldSlot m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldSlot
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csrli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8295#16).run m = .ok iCsrli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsrli5
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csrli3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x828d#16).run m = .ok iCsrli3 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsrli3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000808b7#32).run m = .ok iLui80 m := by
  unfold ext_decode encdec_backwards iLui80
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok iClui1 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_130 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x13088893#32).run m = .ok (iAddi17 0x130#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_128 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x12888893#32).run m = .ok (iAddi17 0x128#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd17 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd17
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b783#32).run m = .ok iLd15 m := by
  unfold ext_decode encdec_backwards iLd15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok iLd14 m := by
  unfold ext_decode encdec_backwards iLd14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x972a#16).run m = .ok iCadd14 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4281#16).run m = .ok iCli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_beqz (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcf91#16).run m = .ok iBeqz m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqz
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldAct (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06873303#32).run m = .ok iLdAct m := by
  unfold ext_decode encdec_backwards iLdAct
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldExit (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07073383#32).run m = .ok iLdExit m := by
  unfold ext_decode encdec_backwards iLdExit
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0066e563#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeuLp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0076f363#32).run m = .ok iBgeuLp m := by
  unfold ext_decode encdec_backwards iBgeuLp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0285#16).run m = .ok iCaddi5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08070713#32).run m = .ok iAddi14 m := by
  unfold ext_decode encdec_backwards iAddi14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok iCaddi15 m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7dd#16).run m = .ok iCj m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCj
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldQuot (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a05b303#32).run m = .ok iLdQuot m := by
  unfold ext_decode encdec_backwards iLdQuot
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_divu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0262d2b3#32).run m = .ok iDivu m := by
  unfold ext_decode encdec_backwards iDivu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldMin (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0985b303#32).run m = .ok iLdMin m := by
  unfold ext_decode encdec_backwards iLdMin
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeuTl (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062f363#32).run m = .ok iBgeuTl m := by
  unfold ext_decode encdec_backwards iBgeuTl
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmv (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x829a#16).run m = .ok iCmv m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

/-! ## Contract Machine Setup -/

def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = linkedByte p i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      [{ write := false, address := s.reg 10#5 + 0x30#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64))
  | .Make_instruction_C (.C_SRLI (shamt, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> shamt.toNat)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (14#8, .Cregidx 7#3)) =>
      { s with pc := if s.reg 15#5 = 0#64
          then s.pc + 28#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_B (.BTYPE (10#13, .Regidx 6#5, .Regidx 13#5, .BLTU)) =>
      { s with pc := if (s.reg 13#5).toNat < (s.reg 6#5).toNat
          then s.pc + 10#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 13#5, .BGEU)) =>
      { s with pc := if (s.reg 7#5).toNat ≤ (s.reg 13#5).toNat
          then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J (0x7f3#11)) =>
      { s with pc := s.pc + (-26#64 : Addr) }
  | .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, true)) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat))
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 5#5, .BGEU)) =>
      { s with pc := if (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat
          then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cldSlot (s : CPU) :
    cpuStep s iCldSlot = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64)) := rfl
private theorem cpuStep_csrli5 (s : CPU) :
    cpuStep s iCsrli5 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> 5) := rfl
private theorem cpuStep_csrli3 (s : CPU) :
    cpuStep s iCsrli3 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> 3) := rfl
private theorem cpuStep_lui80 (s : CPU) : cpuStep s iLui80 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_clui1 (s : CPU) : cpuStep s iClui1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_addi17 (s : CPU) (imm12 : BitVec 12) :
    cpuStep s (iAddi17 imm12) = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64) := rfl
private theorem cpuStep_cadd17 (s : CPU) :
    cpuStep s iCadd17 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_ld15 (s : CPU) :
    cpuStep s iLd15 = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ld14 (s : CPU) :
    cpuStep s iLd14 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_cadd14 (s : CPU) :
    cpuStep s iCadd14 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 10#5) := rfl
private theorem cpuStep_cli5 (s : CPU) :
    cpuStep s iCli5 = cpuPut (cpuAdvance s 2) 5#5 ((0#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_beqz (s : CPU) :
    cpuStep s iBeqz = { s with pc := if s.reg 15#5 = 0#64 then s.pc + 28#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_ldAct (s : CPU) :
    cpuStep s iLdAct = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ldExit (s : CPU) :
    cpuStep s iLdExit = cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_bltu (s : CPU) :
    cpuStep s iBltu = { s with pc := if (s.reg 13#5).toNat < (s.reg 6#5).toNat then s.pc + 10#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_bgeuLp (s : CPU) :
    cpuStep s iBgeuLp = { s with pc := if (s.reg 7#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_caddi5 (s : CPU) :
    cpuStep s iCaddi5 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 + (1#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_addi14 (s : CPU) :
    cpuStep s iAddi14 = cpuPut (cpuAdvance s 4) 14#5 (s.reg 14#5 + (0x080#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_caddi15 (s : CPU) :
    cpuStep s iCaddi15 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + (0x3f#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_cj (s : CPU) :
    cpuStep s iCj = { s with pc := s.pc + (-26#64 : Addr) } := rfl
private theorem cpuStep_ldQuot (s : CPU) :
    cpuStep s iLdQuot = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_divu (s : CPU) :
    cpuStep s iDivu = cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) := rfl
private theorem cpuStep_ldMin (s : CPU) :
    cpuStep s iLdMin = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_bgeuTl (s : CPU) :
    cpuStep s iBgeuTl = { s with pc := if (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cmv (s : CPU) :
    cpuStep s iCmv = cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5) := rfl
private theorem cpuStep_sd (s : CPU) :
    cpuStep s iSd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) } := rfl
private theorem cpuStep_cli10 (s : CPU) :
    cpuStep s iCli10 = cpuPut (cpuAdvance s 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      instRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      instRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (h1 : SailWalk canRead m0 s0 m1 s1 evs1)
    (h2 : SailWalk canRead m0 s0 m2 s2 evs2) :
    m1 = m2 ∧ s1 = s2 ∧ evs1 = evs2 := by
  induction h1 generalizing m2 s2 evs2 with
  | last hr1 hs1 hcpu1 _ =>
    cases h2 with
    | last hr2 hs2 hcpu2 _ =>
      rw [hs1] at hs2
      injection hs2 with hopt hm
      injection hopt with hi
      subst hi; subst hm; subst hcpu1; subst hcpu2
      exact ⟨rfl, rfl, rfl⟩
    | step hr2 hs2 _ _ _ =>
      rw [hs1] at hs2
      injection hs2 with hopt _
      injection hopt with hi
      subst hi; rw [hr1] at hr2; contradiction
  | step hr1 hs1 hcpu1 _ _ ih =>
    cases h2 with
    | last hr2 hs2 _ _ =>
      rw [hs1] at hs2
      injection hs2 with hopt _
      injection hopt with hi
      subst hi; rw [hr1] at hr2; contradiction
    | step hr2 hs2 hcpu2 _ hrest2 =>
      rw [hs1] at hs2
      injection hs2 with hopt hm
      injection hopt with hi
      subst hi; subst hm; subst hcpu1; subst hcpu2
      obtain ⟨rfl, rfl, rfl⟩ := ih hrest2
      exact ⟨rfl, rfl, rfl⟩

inductive SailSeg (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil (m : SailMachine) (s : CPU) : SailSeg canRead m s m s []
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      instRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailSeg canRead m1 s1 m' s' evs →
      SailSeg canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailSeg.toWalk {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (a : SailSeg canRead m0 s0 m1 s1 evs1)
    (b : SailWalk canRead m1 s1 m2 s2 evs2) :
    SailWalk canRead m0 s0 m2 s2 (evs1 ++ evs2) := by
  induction a with
  | nil => exact b
  | step hr hs hcpu hst _ ih => exact .step hr hs hcpu hst (ih b)

def HasImage (e : Env) (v : Variant) : Prop :=
  e.textBytes = fetchTextBytes v.preset ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced v.preset e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes v.preset) q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

/-- Worst-case step bound for `lantern_get_validator_churn_limit` on RISC-V:
    12 prelude + `(1 + 9 * validatorsCount m a)` loop + 8 tail = `21 + 9 * validatorsCount m a`. -/
def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  21 + 9 * validatorsCount m a

/-! ## General Helper Lemmas -/

private theorem pc_step (base : Addr) (off delta : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 delta = base + BitVec.ofNat 64 (off + delta) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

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

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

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
    simp [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hj' := h (j + 1) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact hj'

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]
  rfl

private theorem code_readValue_4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p off := by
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
  rw [ha1, ha2, ha3, h0, h1, h2, h3]
  rfl

private theorem code_canReadSpan {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes p) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hno := hwin.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : j < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hsum2 : base.toNat + off + j < 2 ^ 64 := by omega
  have hadd : ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  unfold Within
  rw [hadd]
  omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (hba : base.toNat % 4 = 0)
    {off : Nat} (hev : off % 2 = 0) (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem base_pre {p : Preset} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hle := presetText_le_fetchText p
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (k := off) (size := 4) (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => ?_⟩
  rw [hpc, pc_step]
  exact code_canReadSpan him hpl.1 (by omega)

private theorem rvc_pre {p : Preset} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hfetch4 : off + 4 ≤ fetchTextBytes p := by
    cases p <;> simp [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (k := off) (size := 2) (by omega),
    fun _ => hpc ▸ hpl.1.offset hfetch4,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 hfetch4⟩

/-! ## Footprint & Alignment Helpers -/

private theorem state_slot_fits (p : Preset) : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem config_min_churn_fits :
    minPerEpochChurnLimitOffset + 8 ≤ configSize := by decide

private theorem config_churn_quotient_fits :
    churnLimitQuotientOffset + 8 ≤ configSize := by decide

private theorem fits_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) :
    Fits (a.state + off) 8 := by
  unfold Fits at *; omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub hfit hoff hj

private theorem fits_config_field (a : Args) (hfit : Fits a.config configSize)
    (off : Nat) (hoff : off + 8 ≤ configSize) :
    Fits (a.config + off) 8 := by
  unfold Fits at *; omega

private theorem within_config_field (a : Args) (hfit : Fits a.config configSize)
    (off : Nat) (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub hfit hoff hj

private theorem fits_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a) (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) :
    Fits (validatorAddr m a k + off) 8 := by
  unfold Fits at hfit ⊢
  unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  have hmul : 128 * (k + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hk
  rw [Nat.mul_succ] at hmul
  omega

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a) (off : Nat) (hoff : off + 8 ≤ validatorMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a k + off) + BitVec.ofNat 64 j) := by
  have hmul : validatorMemBytes * k + off + 8 ≤ validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (k + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left validatorMemBytes hk
    rw [Nat.mul_succ] at this
    omega
  unfold Fits at hfit
  unfold validatorAddr validatorAddrAt validatorsPartOffset
  rw [show a.state + validatorsPartOffsetAt a.preset m a.state + validatorMemBytes * k + off =
      (a.state + validatorsPartOffsetAt a.preset m a.state) + (validatorMemBytes * k + off) from by omega]
  exact addr_within_sub
    (base := a.state + validatorsPartOffsetAt a.preset m a.state)
    (off := validatorMemBytes * k + off)
    (j := j) (len := validatorMemBytes * validatorsCount m a) hfit hmul hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.out = a.out + 0 from (Nat.add_zero a.out).symm]
  exact addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr b + BitVec.ofNat 64 j) = m₂ (addr b + BitVec.ofNat 64 j)) :
    Lantern.Reference.u64At m₁ b = Lantern.Reference.u64At m₂ b := by
  change readLE m₁ b 8 = readLE m₂ b 8
  have hgen : ∀ w ≤ 8, ∀ off,
      (∀ j < w, m₁ (addr (b + off) + BitVec.ofNat 64 j) = m₂ (addr (b + off) + BitVec.ofNat 64 j)) →
      readLE m₁ (b + off) w = readLE m₂ (b + off) w := by
    intro w; induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [BitVec.add_zero] at h0
      have hb : byteAt m₁ (b + off) = byteAt m₂ (b + off) := by
        unfold byteAt; rw [h0]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hk := hsub (j + 1) (by omega)
        have ha1 : addr (b + off) + BitVec.ofNat 64 (j + 1) =
            addr (b + (off + 1)) + BitVec.ofNat 64 j := by
          simp only [addr]
          rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
          bv_omega
        rwa [← ha1])
      have hrest' : readLE m₁ (b + off + 1) w = readLE m₂ (b + off + 1) w := by
        simpa [Nat.add_assoc] using hrest
      simp [readLE, hb, hrest']
  have h0 : ∀ j < 8, m₁ (addr (b + 0) + BitVec.ofNat 64 j) = m₂ (addr (b + 0) + BitVec.ofNat 64 j) := by
    simpa only [Nat.add_zero] using h
  simpa only [Nat.add_zero] using hgen 8 (Nat.le_refl 8) 0 h0

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  funext p
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp [hs, hi]

/-! ## Generic Step Lemmas -/

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem step_cldSlot {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x7914#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 10#5 + 0x30#64) 8)
    (hal : (s.reg 10#5 + 0x30#64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 10#5 + 0x30#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldSlot) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldSlot) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x7914#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (0x30#12, .Regidx 10#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldSlot).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have himm : (0x30#12 : BitVec 12).signExtend 64 = 0x30#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64))) := by
    have he := execute_LOAD8_RAM next s 10#5 13#5 0x30#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (himm ▸ hwin) (himm ▸ hal) (himm ▸ hspan)
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldSlot exp 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x7914#16 hread2 (by decide) iCldSlot (dec_cldSlot m hboard) hret, hb', hag'⟩

private theorem step_csrli {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (shamt : BitVec 6) (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_SRLI (shamt, .Cregidx 5#3))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_SRLI (shamt, .Cregidx 5#3))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (shamt, .Regidx 13#5, .Regidx 13#5, .SRLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 >>> shamt.toNat)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') shamt 13#5 13#5 .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp 13#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_lui {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm : BitVec 20) (rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd ((imm +++ 0#12).signExtend 64)) :=
    exec_UTYPE_LUI next imm rd
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_clui1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iClui1) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm20 : BitVec 20 := (1#6 : BitVec 6).signExtend 20
  let exp : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui1).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iClui1, exp, imm20]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : (imm20 +++ 0#12).signExtend 64 = 0x1000#64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, himm] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) iClui1 (dec_clui1 m hboard) hret, hb', hag'⟩

private theorem step_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm12.signExtend 64)) := by
    simpa [ins] using exec_ITYPE next s (hagree.regs.next pc') imm12 rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rsd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_i_ld_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8)
    (hal : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) := by
    simpa [ins] using execute_LOAD8_RAM next s rs1 rd imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin hal hspan
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LI (imm6, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_LI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm_ext : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
    by_cases hi12 : i < 12
    · simp [hi12]
    · simp only [hi12, ↓reduceIte]
      have hnot6 : ¬(i < 6) := by omega
      simp only [hnot6, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      simp [show 11 < 12 by omega, show ¬(11 < 6) by omega, BitVec.msb_eq_getLsbD_last]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm6.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) 0#5 rd .ADDI
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he
    rw [hz, BitVec.zero_add, himm_ext] at he
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xcf91#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBeqz) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBeqz) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xcf91#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm9 : BitVec 9 := (14#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 15#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBeqz).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBeqz, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 28#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 = 0#64) then setNextPC next (s.pc + 28#64) else next) := by
    have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 15#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 15#5 = 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 iBeqz exp (decide (s.reg 15#5 = 0#64)) (s.pc + 28#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 15#5 = 0#64) = true then s.pc + 28#64 else pc' } = cpuStep s iBeqz := by
    rw [cpuStep_beqz]
    by_cases hc : s.reg 15#5 = 0#64 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xcf91#16 hread2 (by decide) iBeqz (dec_beqz m hboard) hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 10 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0066e563#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc (by omega) hev
  have hread4 : readValue s.mem s.pc 4 = 0x0066e563#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [himm, hpc, pc_step]
    have hno := hpl.1.noWrap
    have hltF : presetTextBytes p < fetchTextBytes p := by cases p <;> decide
    have hsz : presetTextBytes p ≤ 90 := by cases p <;> decide
    have hft : off + 10 < 2 ^ 64 := by omega
    have hsum : base.toNat + (off + 10) < 2 ^ 64 := by omega
    have hnat : (base + BitVec.ofNat 64 (off + 10)).toNat = base.toNat + (off + 10) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hft, Nat.mod_eq_of_lt hsum]
    have hev0 : (base + BitVec.ofNat 64 (off + 10))[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
      have h4 := hpl.2.1
      exact decide_eq_false (by omega)
    simp [Sail.BitVec.access, hev0]
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 10#13 6#5 13#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported iBltu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 13#5).toNat < (s.reg 6#5).toNat) = true then
          setNextPC next (s.pc + 10#64)
        else next) := by
    simpa [iBltu, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltu (decide ((s.reg 13#5).toNat < (s.reg 6#5).toNat))
      (s.pc + 10#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 13#5).toNat < (s.reg 6#5).toNat) = true
        then s.pc + 10#64 else pc' } = cpuStep s iBltu := by
    rw [cpuStep_bltu]
    by_cases hcmp : (s.reg 13#5).toNat < (s.reg 6#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0066e563#32 hread4 hnrvc' iBltu (dec_bltu m hboard) hret, hb', hag'⟩

private theorem step_bgeu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 6 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (rs2 rs1 : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (6#13, .Regidx rs2, .Regidx rs1, .BGEU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (6#13, .Regidx rs2, .Regidx rs1, .BGEU))
    let s' : CPU := { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' s' := by
  intro ins s'
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc (by omega) hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true then
          setNextPC next (s.pc + 6#64)
        else next) := by
    have he := run_BTYPE_BGEU next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 6#13 himm2 hm2
    rw [himm_eq] at he
    by_cases hc : (s.reg rs2).toNat ≤ (s.reg rs1).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat))
      (s.pc + 6#64) hexec
  have hcpu : { s with pc := if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true
        then s.pc + 6#64 else pc' } = s' := by
    by_cases hc : (s.reg rs2).toNat ≤ (s.reg rs1).toNat <;> simp [hc, s', pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_caddi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm_ext : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
    by_cases hi12 : i < 12
    · simp [hi12]
    · simp only [hi12, ↓reduceIte]
      have hnot6 : ¬(i < 6) := by omega
      simp only [hnot6, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      simp [show 11 < 12 by omega, show ¬(11 < 6) by omega, BitVec.msb_eq_getLsbD_last]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    simpa [exp, himm_ext] using exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) rd rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xb7dd#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCj) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCj) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7dd#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCj).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-26#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCj exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7dd#16 hread2 (by decide) iCj (dec_cj m hboard) hret, hb', hag'⟩

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem step_divu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0262d2b3#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnz : s.reg 6#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iDivu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iDivu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0262d2b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iDivu).run next =
      .ok (.Retire_Success ())
        (writeGpr next 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat))) := by
    simpa [iDivu] using exec_DIVU next s (hagree.regs.next pc') 6#5 5#5 5#5 hnz
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iDivu 5#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0262d2b3#32 hread4 hnrvc' iDivu (dec_divu m hboard) hret, hb', hag'⟩

private theorem step_cmv {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x829a#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCmv) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x829a#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, zreg, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 6#5)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') 6#5 0#5 5#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he
    rw [hz, BitVec.zero_add] at he
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCmv exp 5#5 (s.reg 6#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x829a#16 hread2 (by decide) iCmv (dec_cmv m hboard) hret, hb', hag'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00563023#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha12 : s.reg 12#5 = addr a.out)
    (hfit : Fits a.out 8) (hal : a.out % 8 = 0)
    (hwin : RAMWindow (addr a.out) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00563023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [h0, BitVec.add_zero, ha12]
  have hal_a : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.out < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 5#5 12#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00563023#32 hread4 hnrvc' iSd (dec_sd m hboard) hret, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hra
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s iRet := by
    rw [cpuStep_ret, mask1_eq_of_even _ hra]
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag'⟩

/-! ## Access Trace, Step Count, and Symbolic Execution -/

def preludeAccesses (a : Args) : List DataAccess :=
  [{ write := false, address := addr (a.state + beaconStateSlotOffset), bytes := 8 },
   { write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
   { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }]

def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List DataAccess
  | 0 => []
  | rem + 1 =>
    { write := false, address := addr (validatorAddr m a idx + validatorActivationEpochOffset), bytes := 8 } ::
    { write := false, address := addr (validatorAddr m a idx + validatorExitEpochOffset), bytes := 8 } ::
    loopAccesses m a (idx + 1) rem

def tailAccesses (a : Args) : List DataAccess :=
  [{ write := false, address := addr (a.config + churnLimitQuotientOffset), bytes := 8 },
   { write := false, address := addr (a.config + minPerEpochChurnLimitOffset), bytes := 8 },
   { write := true, address := addr a.out, bytes := 8 }]

def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  preludeAccesses a ++ loopAccesses m a 0 (validatorsCount m a) ++ tailAccesses a

def loopSteps (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 =>
    (if currentEpoch m a < validatorActivationEpoch m a idx then 7
     else if validatorExitEpoch m a idx ≤ currentEpoch m a then 8
     else 9) + loopSteps m a (idx + 1) rem

def fullSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  12 + loopSteps m a 0 (validatorsCount m a) +
    (if minPerEpochChurnLimit m a ≤ activeCount m a / churnLimitQuotient m a then 7 else 8)

private theorem loopSteps_bound (m : Lantern.Reference.Memory) (a : Args) (idx rem : Nat) :
    loopSteps m a idx rem ≤ 1 + 9 * rem := by
  induction rem generalizing idx with
  | zero => simp [loopSteps]
  | succ rem ih =>
    simp only [loopSteps]
    have hih := ih (idx + 1)
    split
    · omega
    · split <;> omega

private theorem fullSteps_le_bound (m : Lantern.Reference.Memory) (a : Args) :
    fullSteps m a ≤ stepBound m a := by
  unfold fullSteps stepBound
  have hl := loopSteps_bound m a 0 (validatorsCount m a)
  split <;> omega

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) (rem idx : Nat)
    (acc : DataAccess) (h : acc ∈ loopAccesses m a idx rem) : acc.write = false := by
  induction rem generalizing idx with
  | zero => simp [loopAccesses] at h
  | succ rem ih =>
    simp only [loopAccesses, List.mem_cons] at h
    rcases h with rfl | rfl | hrest
    · rfl
    · rfl
    · exact ih (idx + 1) hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (rem idx : Nat) (hsum : idx + rem = validatorsCount m a)
    (acc : DataAccess) (h : acc ∈ loopAccesses m a idx rem) (p : Addr)
    (hp : p ∈ acc.addresses) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p := by
  induction rem generalizing idx with
  | zero => simp [loopAccesses] at h
  | succ rem ih =>
    have hk : idx < validatorsCount m a := by omega
    simp only [loopAccesses, List.mem_cons] at h
    rcases h with rfl | rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact within_validator_field m a hfit_part hk validatorActivationEpochOffset (by decide) j hj
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact within_validator_field m a hfit_part hk validatorExitEpochOffset (by decide) j hj
    · exact ih (idx + 1) (by omega) hrest

private theorem eval_prelude (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ mP sP evsP, SailSeg e.canRead e.sail e.cpu mP sP evsP ∧
      evsP.flatMap Event.accesses = preludeAccesses a ∧
      evsP.length = 12 ∧
      Contract.calls e evsP = [] ∧
      (∀ ev ∈ evsP, ev.sp = e.cpu.reg 2#5) ∧
      ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
      CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
      sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sP.reg 1#5 = e.cpu.reg 1#5 ∧
      sP.reg 11#5 = addr a.config ∧
      sP.reg 12#5 = addr a.out ∧
      sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
      sP.reg 14#5 = addr (validatorAddr m a 0) ∧
      sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      sP.reg 5#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hBoard0 : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := by
    rw [← hImg.2.2.2.1]; exact hadm.board
  have hRamAll := hBoard0.2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := by rw [← hImg.2.2.1]; exact hadm.view
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := by rw [← hImg.2.2.2.2.1]; exact hadm.placed
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hMem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hImg.2.1]
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    have h := hadm.argRegs 0 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argsList, GetValidatorChurnLimit.argsList, addr] using h
  have ha1 : e.cpu.reg 11#5 = addr a.config := by
    have h := hadm.argRegs 1 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argsList, GetValidatorChurnLimit.argsList, addr] using h
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    have h := hadm.argRegs 2 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argsList, GetValidatorChurnLimit.argsList, addr] using h
  have hPres0 : ∀ r ∈ lp64dPreservedRegs, e.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun _ _ => rfl
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hast8 : a.state % 8 = 0 := hEnt.1
  have hfit_slot := fits_state_field a hfit_st beaconStateSlotOffset (state_slot_fits a.preset)
  have hal_slot : (e.cpu.reg 10#5 + 0x30#64).toNat % 8 = 0 := by
    rw [ha0, show (0x30#64 : Addr) = BitVec.ofNat 64 beaconStateSlotOffset from rfl,
      addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hfit_slot; omega)]
    simp only [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_slot; omega : a.state + beaconStateSlotOffset < 2 ^ 64)]
    unfold beaconStateSlotOffset; omega
  have hslot_rd : ∀ j < 8, e.canRead (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (state_slot_fits a.preset) j hj))
  have hea_slot : e.cpu.reg 10#5 + 0x30#64 = addr (a.state + beaconStateSlotOffset) := by
    rw [ha0, show (0x30#64 : Addr) = BitVec.ofNat 64 beaconStateSlotOffset from rfl,
      addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hfit_slot; omega)]
  have hwin_slot : RAMWindow (e.cpu.reg 10#5 + 0x30#64) 8 :=
    hea_slot ▸ ramWindow_8_of_pointwise hRamAll _ hfit_slot hslot_rd
  have hspan_slot : canReadSpan e.canRead (e.cpu.reg 10#5 + 0x30#64) 8 = true :=
    hea_slot ▸ canReadSpan_of_all _ 8 hslot_rd
  -- Step 1: c.ld a3, 0x30(a0) at 0
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_cldSlot a.preset e.sail e.cpu e.base 0 (by cases a.preset <;> decide)
      (by decide) (ch_00 a.preset) hBoard0.1 hView0 hPl0 hHim hPc0 hwin_slot hal_slot hspan_slot
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCldSlot := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5 + 0x30#64)) := by
    rw [hs1]; exact cpuStep_cldSlot e.cpu
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_cpu]; simp [hPc0]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hPl0
  have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem, hMem0]
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha0
  have hs1_11 : s1.reg 11#5 = addr a.config := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha1
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha2
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (stateSlotAt m a.state) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), hea_slot]
    have hrm : read64Mem e.cpu.mem = read64Mem m := by congr 1; funext p; exact hMem0 p
    rw [hrm]; unfold stateSlotAt
    exact read64Mem_eq_ofNat_u64At m (a.state + beaconStateSlotOffset) hfit_slot
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]
  -- Shared helpers for steps 3..12 parameterized by state after step 2
  have restFrom2 : ∀ (m2 : SailMachine) (s2 : CPU),
      ScalarBoard m2 → StateAgrees e.canRead m2 s2 →
      CodePlaced a.preset e.base s2.mem → (∀ p, s2.mem p = m p) →
      s2.pc = e.base + BitVec.ofNat 64 4 →
      s2.reg 1#5 = e.cpu.reg 1#5 →
      s2.reg 10#5 = addr a.state →
      s2.reg 11#5 = addr a.config →
      s2.reg 12#5 = addr a.out →
      s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
      (∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mP sP evs, SailSeg e.canRead m2 s2 mP sP evs ∧
        evs.flatMap Event.accesses =
          [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
           { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] ∧
        evs.length = 10 ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
        CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
        sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
        sP.reg 1#5 = e.cpu.reg 1#5 ∧
        sP.reg 11#5 = addr a.config ∧
        sP.reg 12#5 = addr a.out ∧
        sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
        sP.reg 14#5 = addr (validatorAddr m a 0) ∧
        sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
        sP.reg 5#5 = 0#64 ∧
        (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
    intro m2 s2 hb2 hag2 hs2_pl hs2_memM hs2_pc hs2_ra hs2_10 hs2_11 hs2_12 hs2_13 hs2_pres
    have hfit_vc := fits_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset)
    have hfit_vo := fits_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset)
    have hvc_rd : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj))
    have hvo_rd : ∀ j < 8, e.canRead (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj))
    -- Steps 6..12
    have from6 : ∀ (off6 : Nat) (hoff6 : off6 + 4 ≤ presetTextBytes a.preset) (hev6 : off6 % 2 = 0)
        (hw6 : lWord a.preset off6 = 0x0008b783#32)
        (hnrvc6 : isRVC (lHalf a.preset off6) = false)
        (hoff6_add : off6 + 4 = match a.preset with | .mainnet => 18 | .minimal => 16)
        (m6 : SailMachine) (s6 : CPU),
        ScalarBoard m6 → StateAgrees e.canRead m6 s6 →
        CodePlaced a.preset e.base s6.mem → (∀ p, s6.mem p = m p) →
        s6.pc = e.base + BitVec.ofNat 64 off6 →
        s6.reg 1#5 = e.cpu.reg 1#5 →
        s6.reg 10#5 = addr a.state →
        s6.reg 11#5 = addr a.config →
        s6.reg 12#5 = addr a.out →
        s6.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
        s6.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) →
        (∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
        ∃ mP sP evs, SailSeg e.canRead m6 s6 mP sP evs ∧
          evs.flatMap Event.accesses =
            [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
             { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] ∧
          evs.length = 7 ∧
          Contract.calls e evs = [] ∧
          (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
          ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
          CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
          sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
          sP.reg 1#5 = e.cpu.reg 1#5 ∧
          sP.reg 11#5 = addr a.config ∧
          sP.reg 12#5 = addr a.out ∧
          sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
          sP.reg 14#5 = addr (validatorAddr m a 0) ∧
          sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
          sP.reg 5#5 = 0#64 ∧
          (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
      intro off6 hoff6 hev6 hw6 hnrvc6 hoff6_add m6 s6 hb6 hag6 hs6_pl hs6_memM hs6_pc hs6_ra hs6_10 hs6_11 hs6_12 hs6_13 hs6_17 hs6_pres
      have hea_vc : s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs6_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      have hal_vc : (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
        rw [hea_vc]
        simp only [addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hfit_vc; omega : a.state + validatorsCountOffset a.preset < 2 ^ 64)]
        cases hp : a.preset <;> simp only [validatorsCountOffset, validatorsOffset] <;> omega
      have hwin_vc : RAMWindow (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 :=
        hea_vc ▸ ramWindow_8_of_pointwise hRamAll _ hfit_vc hvc_rd
      have hspan_vc : canReadSpan e.canRead (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 = true :=
        hea_vc ▸ canReadSpan_of_all _ 8 hvc_rd
      -- Step 6: ld a5, 0(a7)
      obtain ⟨m7, hstep7, hb7, hag7⟩ :=
        step_i_ld_off a.preset m6 s6 e.base off6 hoff6 hev6 0x0008b783#32 hw6 hnrvc6
          0#12 17#5 15#5 (dec_ld15 m6 hb6) hb6 hag6 hs6_pl hHim hs6_pc hwin_vc hal_vc hspan_vc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iLd15 := ⟨_, rfl⟩
      rw [← hs7] at hag7
      have hs7_cpu : s7 = cpuPut (cpuAdvance s6 4) 15#5 (read64Mem s6.mem (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
        rw [hs7]; exact cpuStep_ld15 s6
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (off6 + 4) := by
        rw [hs7_cpu]; simp [hs6_pc, pc_step]
      have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
      have hs7_pl : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hs6_pl
      have hs7_memM (p : Addr) : s7.mem p = m p := by rw [hs7_mem, hs6_memM]
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_ra
      have hs7_10 : s7.reg 10#5 = addr a.state := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_10
      have hs7_11 : s7.reg 11#5 = addr a.config := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_11
      have hs7_12 : s7.reg 12#5 = addr a.out := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_12
      have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_13
      have hs7_15 : s7.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hea_vc]
        have hrm : read64Mem s6.mem = read64Mem m := by congr 1; funext p; exact hs6_memM p
        rw [hrm]
        exact read64Mem_eq_ofNat_u64At m _ hfit_vc
      have hs7_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs6_pres r hr
      -- Steps 10..12
      have from10 : ∀ (off10 : Nat) (hoff10 : off10 + 10 ≤ presetTextBytes a.preset) (hev10 : off10 % 2 = 0)
          (hw10 : lWord a.preset off10 = 0x0008b703#32)
          (hnrvc10 : isRVC (lHalf a.preset off10) = false)
          (hw10_4 : lHalf a.preset (off10 + 4) = 0x972a#16)
          (hw10_6 : lHalf a.preset (off10 + 6) = 0x4281#16)
          (hoff10_end : off10 + 8 = loopOff a.preset)
          (m10 : SailMachine) (s10 : CPU),
          ScalarBoard m10 → StateAgrees e.canRead m10 s10 →
          CodePlaced a.preset e.base s10.mem → (∀ p, s10.mem p = m p) →
          s10.pc = e.base + BitVec.ofNat 64 off10 →
          s10.reg 1#5 = e.cpu.reg 1#5 →
          s10.reg 10#5 = addr a.state →
          s10.reg 11#5 = addr a.config →
          s10.reg 12#5 = addr a.out →
          s10.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
          s10.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) →
          s10.reg 17#5 = addr (a.state + validatorsOffset a.preset) →
          (∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
          ∃ mP sP evs, SailSeg e.canRead m10 s10 mP sP evs ∧
            evs.flatMap Event.accesses =
              [{ write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] ∧
            evs.length = 3 ∧
            Contract.calls e evs = [] ∧
            (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
            ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
            CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
            sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
            sP.reg 1#5 = e.cpu.reg 1#5 ∧
            sP.reg 11#5 = addr a.config ∧
            sP.reg 12#5 = addr a.out ∧
            sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
            sP.reg 14#5 = addr (validatorAddr m a 0) ∧
            sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
            sP.reg 5#5 = 0#64 ∧
            (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
        intro off10 hoff10 hev10 hw10 hnrvc10 hw10_4 hw10_6 hoff10_end m10 s10 hb10 hag10 hs10_pl hs10_memM hs10_pc hs10_ra hs10_10 hs10_11 hs10_12 hs10_13 hs10_15 hs10_17 hs10_pres
        have hea_vo : s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset a.preset) := by
          rw [hs10_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
        have hal_vo : (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [hea_vo]
          simp only [addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold Fits at hfit_vo; omega : a.state + validatorsOffset a.preset < 2 ^ 64)]
          cases hp : a.preset <;> simp only [validatorsOffset] <;> omega
        have hwin_vo : RAMWindow (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 :=
          hea_vo ▸ ramWindow_8_of_pointwise hRamAll _ hfit_vo hvo_rd
        have hspan_vo : canReadSpan e.canRead (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 = true :=
          hea_vo ▸ canReadSpan_of_all _ 8 hvo_rd
        -- Step 10: ld a4, 0(a7)
        obtain ⟨m11, hstep11, hb11, hag11⟩ :=
          step_i_ld_off a.preset m10 s10 e.base off10 (by omega) hev10 0x0008b703#32 hw10 hnrvc10
            0#12 17#5 14#5 (dec_ld14 m10 hb10) hb10 hag10 hs10_pl hHim hs10_pc hwin_vo hal_vo hspan_vo
        obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iLd14 := ⟨_, rfl⟩
        rw [← hs11] at hag11
        have hs11_cpu : s11 = cpuPut (cpuAdvance s10 4) 14#5 (read64Mem s10.mem (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
          rw [hs11]; exact cpuStep_ld14 s10
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (off10 + 4) := by
          rw [hs11_cpu]; simp [hs10_pc, pc_step]
        have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu]; rfl
        have hs11_pl : CodePlaced a.preset e.base s11.mem := hs11_mem ▸ hs10_pl
        have hs11_memM (p : Addr) : s11.mem p = m p := by rw [hs11_mem, hs10_memM]
        have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_ra
        have hs11_10 : s11.reg 10#5 = addr a.state := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_10
        have hs11_11 : s11.reg 11#5 = addr a.config := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_11
        have hs11_12 : s11.reg 12#5 = addr a.out := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_12
        have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_13
        have hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
          rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hea_vo]
          have hrm : read64Mem s10.mem = read64Mem m := by congr 1; funext p; exact hs10_memM p
          rw [hrm]
          exact read64Mem_eq_ofNat_u64At m _ hfit_vo
        have hs11_15 : s11.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_15
        have hs11_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs10_pres r hr
        -- Step 11: c.add a4, a0
        obtain ⟨m12, hstep12, hb12, hag12⟩ :=
          step_c_add a.preset m11 s11 e.base (off10 + 4) (by omega) (by omega)
            0x972a#16 hw10_4 (by decide) 14#5 10#5 (dec_cadd14 m11 hb11) hb11 hag11 hs11_pl hHim hs11_pc
        obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 iCadd14 := ⟨_, rfl⟩
        rw [← hs12] at hag12
        have hs12_cpu : s12 = cpuPut (cpuAdvance s11 2) 14#5 (s11.reg 14#5 + s11.reg 10#5) := by
          rw [hs12]; exact cpuStep_cadd14 s11
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (off10 + 6) := by
          rw [hs12_cpu]; simp [hs11_pc, pc_step]
        have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu]; rfl
        have hs12_pl : CodePlaced a.preset e.base s12.mem := hs12_mem ▸ hs11_pl
        have hs12_memM (p : Addr) : s12.mem p = m p := by rw [hs12_mem, hs11_memM]
        have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_ra
        have hs12_11 : s12.reg 11#5 = addr a.config := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_11
        have hs12_12 : s12.reg 12#5 = addr a.out := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_12
        have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_13
        have hs12_14 : s12.reg 14#5 = addr (validatorAddr m a 0) := by
          rw [hs12_cpu, cpuPut_reg_eq _ (by decide), hs11_14, hs11_10]
          have hva0 : validatorAddr m a 0 = a.state + validatorsPartOffset m a := by
            unfold validatorAddr validatorAddrAt validatorsPartOffset; simp
          rw [hva0, BitVec.add_comm]
          exact (BitVec.ofNat_add a.state (validatorsPartOffset m a)).symm
        have hs12_15 : s12.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_15
        have hs12_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs12_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs11_pres r hr
        -- Step 12: c.li t0, 0
        obtain ⟨mP, hstep13, hbP, hagP⟩ :=
          step_c_li a.preset m12 s12 e.base (off10 + 6) (by omega) (by omega)
            0x4281#16 hw10_6 (by decide) 0#6 5#5 (dec_cli5 m12 hb12) hb12 hag12 hs12_pl hHim hs12_pc
        obtain ⟨sP, hsP⟩ : ∃ sP, sP = cpuStep s12 iCli5 := ⟨_, rfl⟩
        rw [← hsP] at hagP
        have hsP_cpu : sP = cpuPut (cpuAdvance s12 2) 5#5 ((0#6 : BitVec 6).signExtend 64) := by
          rw [hsP]; exact cpuStep_cli5 s12
        have hsP_pc : sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
          rw [hsP_cpu]; simp [hs12_pc, pc_step, hoff10_end]
        have hsP_mem : sP.mem = s12.mem := by rw [hsP_cpu]; rfl
        have hsP_pl : CodePlaced a.preset e.base sP.mem := hsP_mem ▸ hs12_pl
        have hsP_memM (p : Addr) : sP.mem p = m p := by rw [hsP_mem, hs12_memM]
        have hsP_ra : sP.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_ra
        have hsP_11 : sP.reg 11#5 = addr a.config := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_11
        have hsP_12 : sP.reg 12#5 = addr a.out := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_12
        have hsP_13 : sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_13
        have hsP_14 : sP.reg 14#5 = addr (validatorAddr m a 0) := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_14
        have hsP_15 : sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_15
        have hsP_5 : sP.reg 5#5 = 0#64 := by
          rw [hsP_cpu, cpuPut_reg_eq _ (by decide)]; rfl
        have hsP_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hsP_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs12_pres r hr
        refine ⟨mP, sP,
          [⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iLd14, none⟩,
           ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iCadd14, none⟩,
           ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 iCli5, none⟩],
          .step rfl hstep11 hs11 hag11 (.step rfl hstep12 hs12 hag12 (.step rfl hstep13 hsP hagP (.nil mP sP))),
          ?_, rfl, ?_, ?_, hbP, hagP, hsP_pl, hsP_memM, hsP_pc,
          hsP_ra, hsP_11, hsP_12, hsP_13, hsP_14, hsP_15, hsP_5, hsP_pres⟩
        · simp [dataAccessesAt, hs10_17]
        · simp [Contract.calls]
        · intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl
          · exact hs10_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs11_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs12_pres 2 (by simp [lp64dPreservedRegs])
      cases hp : a.preset
      · -- mainnet: off6 = 14, off7 = 18
        rw [hp] at hoff6 hoff6_add hw6 hnrvc6 hs7_pl
        have hoff7 : off6 + 4 = 18 := hoff6_add
        rw [hoff7] at hs7_pc
        -- Step 7 (mainnet): lui a7, 0x80 at 18
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_lui .mainnet m7 s7 e.base 18 (by decide) (by decide) 0x000808b7#32 cw_m_12 (by decide)
            0x00080#20 17#5 (dec_lui80 m7 hb7) hb7 hag7 hs7_pl (hp ▸ hHim) hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iLui80 := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 17#5 0x80000#64 := by rw [hs8]; exact cpuStep_lui80 s7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 22 := by rw [hs8_cpu]; simp [hs7_pc, pc_step]
        have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
        have hs8_pl : CodePlaced .mainnet e.base s8.mem := hs8_mem ▸ hs7_pl
        have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem, hs7_memM]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_ra
        have hs8_10 : s8.reg 10#5 = addr a.state := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
        have hs8_11 : s8.reg 11#5 = addr a.config := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_11
        have hs8_12 : s8.reg 12#5 = addr a.out := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
        have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
        have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_15
        have hs8_17 : s8.reg 17#5 = 0x80000#64 := by rw [hs8_cpu, cpuPut_reg_eq _ (by decide)]
        have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs7_pres r hr
        -- Step 8 (mainnet): addi a7, a7, 0x128 at 22
        obtain ⟨m9, hstep9, hb9, hag9⟩ :=
          step_addi .mainnet m8 s8 e.base 22 (by decide) (by decide) 0x12888893#32 cw_m_16 (by decide)
            0x128#12 17#5 17#5 (dec_addi_128 m8 hb8) hb8 hag8 hs8_pl (hp ▸ hHim) hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 (iAddi17 0x128#12) := ⟨_, rfl⟩
        rw [← hs9] at hag9
        have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 17#5 (s8.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by
          rw [hs9]; exact cpuStep_addi17 s8 0x128#12
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 26 := by rw [hs9_cpu]; simp [hs8_pc, pc_step]
        have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
        have hs9_pl : CodePlaced .mainnet e.base s9.mem := hs9_mem ▸ hs8_pl
        have hs9_memM (p : Addr) : s9.mem p = m p := by rw [hs9_mem, hs8_memM]
        have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_ra
        have hs9_10 : s9.reg 10#5 = addr a.state := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
        have hs9_11 : s9.reg 11#5 = addr a.config := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_11
        have hs9_12 : s9.reg 12#5 = addr a.out := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
        have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
        have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_15
        have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
          rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_17]; decide
        have hs9_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs8_pres r hr
        -- Step 9 (mainnet): c.add a7, a0 at 26
        obtain ⟨m10, hstep10, hb10, hag10⟩ :=
          step_c_add .mainnet m9 s9 e.base 26 (by decide) (by decide)
            0x98aa#16 ch_m_1a (by decide) 17#5 10#5 (dec_cadd17 m9 hb9) hb9 hag9 hs9_pl (hp ▸ hHim) hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCadd17 := ⟨_, rfl⟩
        rw [← hs10] at hag10
        have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 17#5 (s9.reg 17#5 + s9.reg 10#5) := by
          rw [hs10]; exact cpuStep_cadd17 s9
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 28 := by rw [hs10_cpu]; simp [hs9_pc, pc_step]
        have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
        have hs10_pl : CodePlaced .mainnet e.base s10.mem := hs10_mem ▸ hs9_pl
        have hs10_memM (p : Addr) : s10.mem p = m p := by rw [hs10_mem, hs9_memM]
        have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_ra
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_10
        have hs10_11 : s10.reg 11#5 = addr a.config := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_11
        have hs10_12 : s10.reg 12#5 = addr a.out := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_12
        have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_13
        have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_15
        have hs10_17 : s10.reg 17#5 = addr (a.state + validatorsOffset .mainnet) := by
          rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hs9_17, hs9_10, BitVec.add_comm]
          have hfit_vo' : Fits (a.state + validatorsOffset .mainnet) 8 := hp ▸ hfit_vo
          exact addr_add_nat a.state (validatorsOffset .mainnet) (by unfold Fits at hfit_vo'; omega)
        have hs10_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs9_pres r hr
        obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
            hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
          from10 28 (by rw [hp]; decide) (by decide) (hp ▸ cw_m_1c) (by rw [hp]; decide) (hp ▸ ch_m_20) (hp ▸ ch_m_22) (by rw [hp]; decide)
            m10 s10 hb10 hag10 (hp.symm ▸ hs10_pl) hs10_memM hs10_pc hs10_ra hs10_10 hs10_11 hs10_12 hs10_13 hs10_15
            (hp.symm ▸ hs10_17) hs10_pres
        refine ⟨mP, sP,
          ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iLd15, none⟩ ::
          ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iLui80, none⟩ ::
          ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iAddi17 0x128#12), none⟩ ::
          ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCadd17, none⟩ :: evs,
          .step rfl hstep7 hs7 hag7 (.step rfl hstep8 hs8 hag8 (.step rfl hstep9 hs9 hag9 (.step rfl hstep10 hs10 hag10 hseg))),
          ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
        · simp [dataAccessesAt, hs6_17, hacc, hp]
        · simp [hlen]
        · simp [Contract.calls] at hcalls ⊢; exact hcalls
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev'
          · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp ev hev'
      · -- minimal: off6 = 12, off7 = 16
        rw [hp] at hoff6 hoff6_add hw6 hnrvc6 hs7_pl
        have hoff7 : off6 + 4 = 16 := hoff6_add
        rw [hoff7] at hs7_pc
        -- Step 7 (minimal): c.lui a7, 1 at 16
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_clui1 .minimal m7 s7 e.base 16 (by decide) (by decide) ch_n_10 hb7 hag7 hs7_pl (hp ▸ hHim) hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iClui1 := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 17#5 0x1000#64 := by rw [hs8]; exact cpuStep_clui1 s7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 18 := by rw [hs8_cpu]; simp [hs7_pc, pc_step]
        have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
        have hs8_pl : CodePlaced .minimal e.base s8.mem := hs8_mem ▸ hs7_pl
        have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem, hs7_memM]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_ra
        have hs8_10 : s8.reg 10#5 = addr a.state := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
        have hs8_11 : s8.reg 11#5 = addr a.config := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_11
        have hs8_12 : s8.reg 12#5 = addr a.out := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
        have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
        have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_15
        have hs8_17 : s8.reg 17#5 = 0x1000#64 := by rw [hs8_cpu, cpuPut_reg_eq _ (by decide)]
        have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs7_pres r hr
        -- Step 8 (minimal): addi a7, a7, 0x128 at 18
        obtain ⟨m9, hstep9, hb9, hag9⟩ :=
          step_addi .minimal m8 s8 e.base 18 (by decide) (by decide) 0x12888893#32 cw_n_12 (by decide)
            0x128#12 17#5 17#5 (dec_addi_128 m8 hb8) hb8 hag8 hs8_pl (hp ▸ hHim) hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 (iAddi17 0x128#12) := ⟨_, rfl⟩
        rw [← hs9] at hag9
        have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 17#5 (s8.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by
          rw [hs9]; exact cpuStep_addi17 s8 0x128#12
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22 := by rw [hs9_cpu]; simp [hs8_pc, pc_step]
        have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
        have hs9_pl : CodePlaced .minimal e.base s9.mem := hs9_mem ▸ hs8_pl
        have hs9_memM (p : Addr) : s9.mem p = m p := by rw [hs9_mem, hs8_memM]
        have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_ra
        have hs9_10 : s9.reg 10#5 = addr a.state := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
        have hs9_11 : s9.reg 11#5 = addr a.config := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_11
        have hs9_12 : s9.reg 12#5 = addr a.out := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
        have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
        have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_15
        have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .minimal) := by
          rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_17]; decide
        have hs9_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs8_pres r hr
        -- Step 9 (minimal): c.add a7, a0 at 22
        obtain ⟨m10, hstep10, hb10, hag10⟩ :=
          step_c_add .minimal m9 s9 e.base 22 (by decide) (by decide)
            0x98aa#16 ch_n_16 (by decide) 17#5 10#5 (dec_cadd17 m9 hb9) hb9 hag9 hs9_pl (hp ▸ hHim) hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCadd17 := ⟨_, rfl⟩
        rw [← hs10] at hag10
        have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 17#5 (s9.reg 17#5 + s9.reg 10#5) := by
          rw [hs10]; exact cpuStep_cadd17 s9
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 24 := by rw [hs10_cpu]; simp [hs9_pc, pc_step]
        have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
        have hs10_pl : CodePlaced .minimal e.base s10.mem := hs10_mem ▸ hs9_pl
        have hs10_memM (p : Addr) : s10.mem p = m p := by rw [hs10_mem, hs9_memM]
        have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_ra
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_10
        have hs10_11 : s10.reg 11#5 = addr a.config := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_11
        have hs10_12 : s10.reg 12#5 = addr a.out := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_12
        have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_13
        have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_15
        have hs10_17 : s10.reg 17#5 = addr (a.state + validatorsOffset .minimal) := by
          rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hs9_17, hs9_10, BitVec.add_comm]
          have hfit_vo' : Fits (a.state + validatorsOffset .minimal) 8 := hp ▸ hfit_vo
          exact addr_add_nat a.state (validatorsOffset .minimal) (by unfold Fits at hfit_vo'; omega)
        have hs10_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs9_pres r hr
        obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
            hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
          from10 24 (by rw [hp]; decide) (by decide) (hp ▸ cw_n_18) (by rw [hp]; decide) (hp ▸ ch_n_1c) (hp ▸ ch_n_1e) (by rw [hp]; decide)
            m10 s10 hb10 hag10 (hp.symm ▸ hs10_pl) hs10_memM hs10_pc hs10_ra hs10_10 hs10_11 hs10_12 hs10_13 hs10_15
            (hp.symm ▸ hs10_17) hs10_pres
        refine ⟨mP, sP,
          ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iLd15, none⟩ ::
          ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iClui1, none⟩ ::
          ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iAddi17 0x128#12), none⟩ ::
          ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCadd17, none⟩ :: evs,
          .step rfl hstep7 hs7 hag7 (.step rfl hstep8 hs8 hag8 (.step rfl hstep9 hs9 hag9 (.step rfl hstep10 hs10 hag10 hseg))),
          ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
        · simp [dataAccessesAt, hs6_17, hacc, hp]
        · simp [hlen]
        · simp [Contract.calls] at hcalls ⊢; exact hcalls
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev'
          · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp ev hev'
    -- Steps 3..5: compute a.state + validatorsCountOffset
    cases hp : a.preset
    · -- mainnet: step 3 lui 0x80 at 4, step 4 addi 0x130 at 8, step 5 c.add at 12, then from6 14
      have hpc2' : s2.pc = e.base + BitVec.ofNat 64 4 := hs2_pc
      obtain ⟨m3, hstep3, hb3, hag3⟩ :=
        step_lui .mainnet m2 s2 e.base 4 (by decide) (by decide) 0x000808b7#32 cw_m_04 (by decide)
          0x00080#20 17#5 (dec_lui80 m2 hb2) hb2 hag2 (hp ▸ hs2_pl) (hp ▸ hHim) hpc2'
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLui80 := ⟨_, rfl⟩
      rw [← hs3] at hag3
      have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 17#5 0x80000#64 := by rw [hs3]; exact cpuStep_lui80 s2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by rw [hs3_cpu]; simp [hpc2', pc_step]
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
      have hs3_pl : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ (hp ▸ hs2_pl)
      have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
      have hs3_10 : s3.reg 10#5 = addr a.state := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
      have hs3_11 : s3.reg 11#5 = addr a.config := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_11
      have hs3_12 : s3.reg 12#5 = addr a.out := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
      have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
      have hs3_17 : s3.reg 17#5 = 0x80000#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
      have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs2_pres r hr
      -- Step 4 (mainnet): addi a7, a7, 0x130 at 8
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_addi .mainnet m3 s3 e.base 8 (by decide) (by decide) 0x13088893#32 cw_m_08 (by decide)
          0x130#12 17#5 17#5 (dec_addi_130 m3 hb3) hb3 hag3 hs3_pl (hp ▸ hHim) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi17 0x130#12) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 17#5 (s3.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by
        rw [hs4]; exact cpuStep_addi17 s3 0x130#12
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 12 := by rw [hs4_cpu]; simp [hs3_pc, pc_step]
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
      have hs4_pl : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_ra
      have hs4_10 : s4.reg 10#5 = addr a.state := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
      have hs4_11 : s4.reg 11#5 = addr a.config := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_11
      have hs4_12 : s4.reg 12#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
      have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
      have hs4_17 : s4.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_17]; decide
      have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs3_pres r hr
      -- Step 5 (mainnet): c.add a7, a0 at 12
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_add .mainnet m4 s4 e.base 12 (by decide) (by decide)
          0x98aa#16 ch_m_0c (by decide) 17#5 10#5 (dec_cadd17 m4 hb4) hb4 hag4 hs4_pl (hp ▸ hHim) hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd17 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 (s4.reg 17#5 + s4.reg 10#5) := by
        rw [hs5]; exact cpuStep_cadd17 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by rw [hs5_cpu]; simp [hs4_pc, pc_step]
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
      have hs5_pl : CodePlaced a.preset e.base s5.mem := by rw [hp]; exact hs5_mem ▸ hs4_pl
      have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_ra
      have hs5_10 : s5.reg 10#5 = addr a.state := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
      have hs5_11 : s5.reg 11#5 = addr a.config := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_11
      have hs5_12 : s5.reg 12#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
      have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
      have hs5_17 : s5.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10, BitVec.add_comm, hp]
        have hfit_vc' : Fits (a.state + validatorsCountOffset .mainnet) 8 := hp ▸ hfit_vc
        exact addr_add_nat a.state (validatorsCountOffset .mainnet) (by unfold Fits at hfit_vc'; omega)
      have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs4_pres r hr
      obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
          hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
        from6 14 (by rw [hp]; decide) (by decide) (hp ▸ cw_m_0e) (by rw [hp]; decide) (by rw [hp])
          m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc hs5_ra hs5_10 hs5_11 hs5_12 hs5_13 hs5_17 hs5_pres
      refine ⟨mP, sP,
        ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLui80, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iAddi17 0x130#12), none⟩ ::
        ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCadd17, none⟩ :: evs,
        .step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 hseg)),
        ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
      · simp [dataAccessesAt, hacc, hp]
      · simp [hlen]
      · simp [Contract.calls] at hcalls ⊢; exact hcalls
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev'
        · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
        · exact hsp ev hev'
    · -- minimal: step 3 c.lui 1 at 4, step 4 addi 0x130 at 6, step 5 c.add at 10, then from6 12
      have hpc2' : s2.pc = e.base + BitVec.ofNat 64 4 := hs2_pc
      obtain ⟨m3, hstep3, hb3, hag3⟩ :=
        step_clui1 .minimal m2 s2 e.base 4 (by decide) (by decide) ch_n_04 hb2 hag2 (hp ▸ hs2_pl) (hp ▸ hHim) hpc2'
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iClui1 := ⟨_, rfl⟩
      rw [← hs3] at hag3
      have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 17#5 0x1000#64 := by rw [hs3]; exact cpuStep_clui1 s2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by rw [hs3_cpu]; simp [hpc2', pc_step]
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
      have hs3_pl : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ (hp ▸ hs2_pl)
      have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
      have hs3_10 : s3.reg 10#5 = addr a.state := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
      have hs3_11 : s3.reg 11#5 = addr a.config := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_11
      have hs3_12 : s3.reg 12#5 = addr a.out := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
      have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
      have hs3_17 : s3.reg 17#5 = 0x1000#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
      have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs2_pres r hr
      -- Step 4 (minimal): addi a7, a7, 0x130 at 6
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_addi .minimal m3 s3 e.base 6 (by decide) (by decide) 0x13088893#32 cw_n_06 (by decide)
          0x130#12 17#5 17#5 (dec_addi_130 m3 hb3) hb3 hag3 hs3_pl (hp ▸ hHim) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi17 0x130#12) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 17#5 (s3.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by
        rw [hs4]; exact cpuStep_addi17 s3 0x130#12
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by rw [hs4_cpu]; simp [hs3_pc, pc_step]
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
      have hs4_pl : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_ra
      have hs4_10 : s4.reg 10#5 = addr a.state := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
      have hs4_11 : s4.reg 11#5 = addr a.config := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_11
      have hs4_12 : s4.reg 12#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
      have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
      have hs4_17 : s4.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .minimal) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_17]; decide
      have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs3_pres r hr
      -- Step 5 (minimal): c.add a7, a0 at 10
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_add .minimal m4 s4 e.base 10 (by decide) (by decide)
          0x98aa#16 ch_n_0a (by decide) 17#5 10#5 (dec_cadd17 m4 hb4) hb4 hag4 hs4_pl (hp ▸ hHim) hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd17 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 (s4.reg 17#5 + s4.reg 10#5) := by
        rw [hs5]; exact cpuStep_cadd17 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by rw [hs5_cpu]; simp [hs4_pc, pc_step]
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
      have hs5_pl : CodePlaced a.preset e.base s5.mem := by rw [hp]; exact hs5_mem ▸ hs4_pl
      have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_ra
      have hs5_10 : s5.reg 10#5 = addr a.state := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
      have hs5_11 : s5.reg 11#5 = addr a.config := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_11
      have hs5_12 : s5.reg 12#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
      have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
      have hs5_17 : s5.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10, BitVec.add_comm, hp]
        have hfit_vc' : Fits (a.state + validatorsCountOffset .minimal) 8 := hp ▸ hfit_vc
        exact addr_add_nat a.state (validatorsCountOffset .minimal) (by unfold Fits at hfit_vc'; omega)
      have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs4_pres r hr
      obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
          hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
        from6 12 (by rw [hp]; decide) (by decide) (hp ▸ cw_n_0c) (by rw [hp]; decide) (by rw [hp])
          m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc hs5_ra hs5_10 hs5_11 hs5_12 hs5_13 hs5_17 hs5_pres
      refine ⟨mP, sP,
        ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iClui1, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iAddi17 0x130#12), none⟩ ::
        ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCadd17, none⟩ :: evs,
        .step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 hseg)),
        ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
      · simp [dataAccessesAt, hacc, hp]
      · simp [hlen]
      · simp [Contract.calls] at hcalls ⊢; exact hcalls
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev'
        · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
        · exact hsp ev hev'
  -- Step 2: c.srli a3, log2SlotsPerEpoch at 2 (mainnet vs minimal)
  cases hp : a.preset
  · -- mainnet: c.srli a3, 5 at 2
    rw [hp] at hs1_pl hHim
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_csrli .mainnet m1 s1 e.base 2 (by decide) (by decide) 5#6 0x8295#16 ch_m_02 (by decide)
        (dec_csrli5 m1 hb1) hb1 hag1 hs1_pl (hp ▸ hHim) hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCsrli5 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 13#5 (s1.reg 13#5 >>> 5) := by rw [hs2]; exact cpuStep_csrli5 s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_cpu]; simp [hs1_pc, pc_step]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hp]; exact hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs2_ra' : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_ra
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_13]
      apply BitVec.eq_of_toNat_eq
      have hslt : stateSlotAt m a.state < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have heplt : currentEpoch m a < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslt
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt heplt, Nat.shiftRight_eq_div_pow]
      change stateSlotAt m a.state / 2 ^ 5 = currentEpoch m a
      unfold currentEpoch currentEpochAt stateSlotAt slotsPerEpoch
      rw [hp]
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
        hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
      restFrom2 m2 s2 hb2 hag2 hs2_pl hs2_memM hs2_pc hs2_ra' hs2_10 hs2_11 hs2_12 hs2_13 hs2_pres
    refine ⟨mP, sP,
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldSlot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCsrli5, none⟩ :: evs,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 hseg),
      ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
    · simp [preludeAccesses, dataAccessesAt, hea_slot, hacc, hp]
    · simp [hlen]
    · simp [Contract.calls] at hcalls ⊢; exact hcalls
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | hev'
      · rfl
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp ev hev'
  · -- minimal: c.srli a3, 3 at 2
    rw [hp] at hs1_pl hHim
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_csrli .minimal m1 s1 e.base 2 (by decide) (by decide) 3#6 0x828d#16 ch_n_02 (by decide)
        (dec_csrli3 m1 hb1) hb1 hag1 hs1_pl (hp ▸ hHim) hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCsrli3 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 13#5 (s1.reg 13#5 >>> 3) := by rw [hs2]; exact cpuStep_csrli3 s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_cpu]; simp [hs1_pc, pc_step]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hp]; exact hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs2_ra' : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_ra
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_13]
      apply BitVec.eq_of_toNat_eq
      have hslt : stateSlotAt m a.state < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have heplt : currentEpoch m a < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslt
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt heplt, Nat.shiftRight_eq_div_pow]
      change stateSlotAt m a.state / 2 ^ 3 = currentEpoch m a
      unfold currentEpoch currentEpochAt stateSlotAt slotsPerEpoch
      rw [hp]
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
        hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
      restFrom2 m2 s2 hb2 hag2 hs2_pl hs2_memM hs2_pc hs2_ra' hs2_10 hs2_11 hs2_12 hs2_13 hs2_pres
    refine ⟨mP, sP,
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldSlot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCsrli3, none⟩ :: evs,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 hseg),
      ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
    · simp [preludeAccesses, dataAccessesAt, hea_slot, hacc, hp]
    · simp [hlen]
    · simp [Contract.calls] at hcalls ⊢; exact hcalls
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | hev'
      · rfl
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp ev hev'

private theorem eval_tail_store (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) (tot : Nat)
    (mS : SailMachine) (sS : CPU)
    (hbS : ScalarBoard mS) (hagS : StateAgrees e.canRead mS sS)
    (hplS : CodePlaced a.preset e.base sS.mem) (hmemS : ∀ p, sS.mem p = m p)
    (hpcS : sS.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18))
    (hraS : sS.reg 1#5 = e.cpu.reg 1#5)
    (ht0S : sS.reg 5#5 = BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a)))
    (ha12S : sS.reg 12#5 = addr a.out)
    (hpresS : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs, SailWalk e.canRead mS sS mf sf evs ∧
      evs.flatMap Event.accesses = [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evs.length = 3 ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out)
        (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p) := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hRamAll := (show ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 by
    rw [← hImg.2.2.2.1]; exact hadm.board).2
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have haout8 : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.1
  have hout_rd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hadm.writePerm _ (within_out a hfit_out j hj)).1
  have hwin_out : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_out hout_rd
  -- tail+18: sd t0, 0(a2)
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_sd a.preset mS sS e.base a (tailOff a.preset + 18) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_tl_12 a.preset) (by cases a.preset <;> decide)
      hbS hagS hplS hHim hpcS ha12S hfit_out haout8 hwin_out
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep sS iSd := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = { cpuAdvance sS 4 with mem := store64Mem sS.mem (sS.reg 12#5) (sS.reg 5#5) } := by
    rw [hs5]; exact cpuStep_sd sS
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 22) := by
    rw [hs5_cpu]; simp [hpcS, pc_step]
  have hs5_mem (p : Addr) : s5.mem p = store64Mem m (addr a.out)
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p := by
    rw [hs5_cpu, ha12S, ht0S]
    have hm' : sS.mem = m := funext hmemS
    rw [hm']
  have hs5_pl : CodePlaced a.preset e.base s5.mem := by
    refine ⟨hplS.1, hplS.2.1, fun i hi => ?_⟩
    rw [hs5_mem]
    have hnot : ¬ Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hwi
      have hda := hadm.dataApart _ hwi
      apply hda
      unfold Contract.image Within
      have hno := hplS.1.noWrap
      have hle := presetText_le_fetchText a.preset
      have hsz : presetTextBytes a.preset ≤ 90 := by cases a.preset <;> decide
      have hlt : i < 2 ^ 64 := by omega
      have hsum : e.base.toNat + i < 2 ^ 64 := by omega
      rw [hImg.1, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]
      exact ⟨by omega, by omega⟩
    have houtside := store64Mem_outside m a.out
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a)))
      hfit_out _ hnot
    exact houtside.trans (hmemS _ ▸ hplS.2.2 i hi)
  have hs5_regs : s5.regs = sS.regs := by rw [hs5_cpu]; rfl
  have hs5_reg (r : Reg) : s5.reg r = sS.reg r := by simp only [CPU.reg, hs5_regs]
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := (hs5_reg _).trans hraS
  have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    (hs5_reg _).trans (hpresS r hr)
  -- tail+22: c.li a0, 0
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_c_li a.preset m5 s5 e.base (tailOff a.preset + 22) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x4501#16 (ch_tl_16 a.preset) (by decide) 0#6 10#5
      (dec_cli10 m5 hb5) hb5 hag5 hs5_pl hHim hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCli10 := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_cpu : s6 = cpuPut (cpuAdvance s5 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := by
    rw [hs6]; exact cpuStep_cli10 s5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 24) := by
    rw [hs6_cpu]; simp [hs5_pc, pc_step]
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
  have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
  have hs6_mem' (p : Addr) : s6.mem p = store64Mem m (addr a.out)
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p := by
    rw [hs6_mem, hs5_mem]
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_ra
  have hs6_10 : s6.reg 10#5 = 0#64 := by
    rw [hs6_cpu, cpuPut_reg_eq _ (by decide)]; rfl
  have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance_reg]; exact hs5_pres r hr
  -- tail+24: c.jr ra
  have hs6_ra_mod : (s6.reg 1#5).toNat % 2 = 0 := hs6_ra ▸ hra_mod
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_ret a.preset m6 s6 e.base (tailOff a.preset + 24) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (ch_tl_18 a.preset) hb6 hag6 hs6_pl hHim hs6_pc hs6_ra_mod
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iRet := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = { s6 with pc := s6.reg 1#5 &&& ~~~(1 : Addr) } := by
    rw [hs7]; exact cpuStep_ret s6
  have hs7_pc : s7.pc = e.cpu.reg 1#5 := by
    rw [hs7_cpu, hs6_ra, mask1_eq_of_even _ hra_mod]
  have hs7_regs : s7.regs = s6.regs := by rw [hs7_cpu]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by simp only [CPU.reg, hs7_regs]
  have hs7_mem (p : Addr) : s7.mem p = store64Mem m (addr a.out)
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p := by
    rw [hs7_cpu]; exact hs6_mem' p
  refine ⟨m7, s7,
    [⟨sS.pc, sS.reg 2#5, dataAccessesAt sS iSd, none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iCli10, none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iRet, none⟩],
    .step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6 (.last rfl hstep7 hs7 hag7)),
    ?_, rfl, ?_, ?_, hs7_pc, fun r hr => (hs7_reg _).trans (hs6_pres r hr), ?_, hs7_mem⟩
  · simp [dataAccessesAt, ha12S]
  · simp [Contract.calls]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hpresS 2 (by simp [lp64dPreservedRegs])
    · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
  · rw [hs7_reg, hs6_10]; simp [Status.OK]

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) (tot : Nat) (htot_lt : tot < 2 ^ 64)
    (mT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard mT) (hagT : StateAgrees e.canRead mT sT)
    (hplT : CodePlaced a.preset e.base sT.mem) (hmemT : ∀ p, sT.mem p = m p)
    (hpcT : sT.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hraT : sT.reg 1#5 = e.cpu.reg 1#5)
    (ha11T : sT.reg 11#5 = addr a.config)
    (ha12T : sT.reg 12#5 = addr a.out)
    (ht0T : sT.reg 5#5 = BitVec.ofNat 64 tot)
    (hpresT : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs, SailWalk e.canRead mT sT mf sf evs ∧
      evs.flatMap Event.accesses = tailAccesses a ∧
      evs.length = (if minPerEpochChurnLimit m a ≤ tot / churnLimitQuotient m a then 7 else 8) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out)
        (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p) := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hRamAll := (show ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 by
    rw [← hImg.2.2.2.1]; exact hadm.board).2
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  have hacfg8 : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  have hq_pos : 0 < churnLimitQuotient m a := hEnt.2.2.2.2.2.2.2.1
  have hfit_q := fits_config_field a hfit_cfg churnLimitQuotientOffset config_churn_quotient_fits
  have hea_q : sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64 = addr (a.config + churnLimitQuotientOffset) := by
    rw [ha11T, show (0x0a0#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 churnLimitQuotientOffset from rfl,
      ← addr_add_nat a.config churnLimitQuotientOffset (by unfold Fits at hfit_q; omega)]
  have hal_q : (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea_q]
    simp only [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_q; omega : a.config + churnLimitQuotientOffset < 2 ^ 64)]
    unfold churnLimitQuotientOffset; omega
  have hq_rd : ∀ j < 8, e.canRead (addr (a.config + churnLimitQuotientOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (Or.inr (within_config_field a hfit_cfg churnLimitQuotientOffset config_churn_quotient_fits j hj)))
  have hwin_q : RAMWindow (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64) 8 :=
    hea_q ▸ ramWindow_8_of_pointwise hRamAll _ hfit_q hq_rd
  have hspan_q : canReadSpan e.canRead (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64) 8 = true :=
    hea_q ▸ canReadSpan_of_all _ 8 hq_rd
  -- tail+0: ld t1, 0xa0(a1)
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_i_ld_off a.preset mT sT e.base (tailOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x0a05b303#32 (cw_tl_00 a.preset) (by cases a.preset <;> decide)
      0x0a0#12 11#5 6#5 (dec_ldQuot mT hbT) hbT hagT hplT hHim hpcT hwin_q hal_q hspan_q
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sT iLdQuot := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance sT 4) 6#5 (read64Mem sT.mem (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64)) := by
    rw [hs1]; exact cpuStep_ldQuot sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs1_cpu]; simp [hpcT, pc_step]
  have hs1_mem : s1.mem = sT.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplT
  have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem, hmemT]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hraT
  have hs1_11 : s1.reg 11#5 = addr a.config := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha11T
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha12T
  have hs1_5 : s1.reg 5#5 = BitVec.ofNat 64 tot := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ht0T
  have hs1_6 : s1.reg 6#5 = BitVec.ofNat 64 (churnLimitQuotient m a) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), hea_q]
    have hrm : read64Mem sT.mem = read64Mem m := by congr 1; funext p; exact hmemT p
    rw [hrm]
    exact read64Mem_eq_ofNat_u64At m _ hfit_q
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hpresT r hr
  -- tail+4: divu t0, t0, t1
  have hq_lt : churnLimitQuotient m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  change churnLimitQuotient m a < 2 ^ 64 at hq_lt
  have hnz_6 : s1.reg 6#5 ≠ 0#64 := by
    rw [hs1_6]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, show (0#64 : Addr).toNat = 0 from rfl] at ht
    omega
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_divu a.preset m1 s1 e.base (tailOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_tl_04 a.preset) (by cases a.preset <;> decide)
      hb1 hag1 hs1_pl hHim hs1_pc hnz_6
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iDivu := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 5#5 (BitVec.ofNat 64 ((s1.reg 5#5).toNat / (s1.reg 6#5).toNat)) := by
    rw [hs2]; exact cpuStep_divu s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hs2_cpu]; simp [hs1_pc, pc_step]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_ra
  have hs2_11 : s2.reg 11#5 = addr a.config := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_11
  have hs2_12 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
  have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 (tot / churnLimitQuotient m a) := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_5, hs1_6]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt, Nat.mod_eq_of_lt hq_lt]
  have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
  -- tail+8: ld t1, 0x98(a1)
  have hfit_m := fits_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_churn_fits
  have hea_m : s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64 = addr (a.config + minPerEpochChurnLimitOffset) := by
    rw [hs2_11, show (0x098#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 minPerEpochChurnLimitOffset from rfl,
      ← addr_add_nat a.config minPerEpochChurnLimitOffset (by unfold Fits at hfit_m; omega)]
  have hal_m : (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea_m]
    simp only [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_m; omega : a.config + minPerEpochChurnLimitOffset < 2 ^ 64)]
    unfold minPerEpochChurnLimitOffset; omega
  have hm_rd : ∀ j < 8, e.canRead (addr (a.config + minPerEpochChurnLimitOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (Or.inr (within_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_churn_fits j hj)))
  have hwin_m : RAMWindow (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64) 8 :=
    hea_m ▸ ramWindow_8_of_pointwise hRamAll _ hfit_m hm_rd
  have hspan_m : canReadSpan e.canRead (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64) 8 = true :=
    hea_m ▸ canReadSpan_of_all _ 8 hm_rd
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_i_ld_off a.preset m2 s2 e.base (tailOff a.preset + 8) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x0985b303#32 (cw_tl_08 a.preset) (by cases a.preset <;> decide)
      0x098#12 11#5 6#5 (dec_ldMin m2 hb2) hb2 hag2 hs2_pl hHim hs2_pc hwin_m hal_m hspan_m
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLdMin := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 6#5 (read64Mem s2.mem (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64)) := by
    rw [hs3]; exact cpuStep_ldMin s2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
    rw [hs3_cpu]; simp [hs2_pc, pc_step]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
  have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
  have hs3_12 : s3.reg 12#5 = addr a.out := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
  have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 (tot / churnLimitQuotient m a) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_5
  have hs3_6 : s3.reg 6#5 = BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
    rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hea_m]
    have hrm : read64Mem s2.mem = read64Mem m := by congr 1; funext p; exact hs2_memM p
    rw [hrm]
    exact read64Mem_eq_ofNat_u64At m _ hfit_m
  have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs2_pres r hr
  -- tail+12: bgeu t0, t1, +6
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_bgeu a.preset m3 s3 e.base (tailOff a.preset + 12) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x0062f363#32 (cw_tl_0c a.preset) (by cases a.preset <;> decide)
      6#5 5#5 (dec_bgeuTl m3 hb3) hb3 hag3 hs3_pl hHim hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iBgeuTl := ⟨_, rfl⟩
  have hs4_cpu : s4 = { s3 with pc := if (s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat then s3.pc + 6#64 else (cpuAdvance s3 4).pc } := by
    rw [hs4]; exact cpuStep_bgeuTl s3
  have h4_eq : { s3 with pc := if (s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat then s3.pc + 6#64 else (cpuAdvance s3 4).pc } = s4 :=
    hs4_cpu.symm
  rw [h4_eq] at hag4
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]
  have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
  have hs4_regs : s4.regs = s3.regs := by rw [hs4_cpu]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by simp only [CPU.reg, hs4_regs]
  have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    (hs4_reg _).trans (hs3_pres r hr)
  have hdiv_lt : tot / churnLimitQuotient m a < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htot_lt
  have hmin_lt : minPerEpochChurnLimit m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hcmp_eq : ((s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat) ↔
      minPerEpochChurnLimit m a ≤ tot / churnLimitQuotient m a := by
    rw [hs3_6, hs3_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmin_lt, Nat.mod_eq_of_lt hdiv_lt]
  by_cases hle : minPerEpochChurnLimit m a ≤ tot / churnLimitQuotient m a
  · -- Branch taken: jump directly to tailOff a.preset + 18
    have hcondT : (s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat := hcmp_eq.mpr hle
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
      simp only [hs4_cpu, hcondT, ite_true, hs3_pc, pc_step]
    have hmax_eq : max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a) = tot / churnLimitQuotient m a :=
      Nat.max_eq_right hle
    obtain ⟨mf, sf, evs_s, hw_s, hacc_s, hlen_s, hcalls_s, hsp_s, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      eval_tail_store e m a hEnt hAdm tot m4 s4 hb4 hag4 hs4_pl hs4_memM hs4_pc
        ((hs4_reg _).trans hs3_ra) (by rw [hs4_reg, hs3_5, hmax_eq])
        ((hs4_reg _).trans hs3_12) hs4_pres
    refine ⟨mf, sf,
      ⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iLdQuot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iDivu, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLdMin, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBgeuTl, none⟩ :: evs_s,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 hw_s))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp only [List.flatMap_cons, hacc_s, tailAccesses, dataAccessesAt,
        List.nil_append, List.cons_append]
      rw [hea_q, hea_m]
    · simp [hlen_s, hle]
    · simp [Contract.calls] at hcalls_s ⊢; exact hcalls_s
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hev'
      · exact hpresT 2 (by simp [lp64dPreservedRegs])
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp_s ev hev'
  · -- Branch not taken: execute c.mv t0, t1 at tailOff a.preset + 16
    have hlt : tot / churnLimitQuotient m a < minPerEpochChurnLimit m a := by omega
    have hcondF : ¬((s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat) := mt hcmp_eq.mp hle
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
      simp only [hs4_cpu, hcondF, ite_false, cpuAdvance, hs3_pc, pc_step]
    obtain ⟨m5, hstep5, hb5, hag5⟩ :=
      step_cmv a.preset m4 s4 e.base (tailOff a.preset + 16) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_tl_10 a.preset) hb4 hag4 hs4_pl hHim hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCmv := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 5#5 (s4.reg 6#5) := by rw [hs5]; exact cpuStep_cmv s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
      rw [hs5_cpu]; simp [hs4_pc, pc_step]
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
    have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
    have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact (hs4_reg _).trans hs3_ra
    have hs5_12 : s5.reg 12#5 = addr a.out := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact (hs4_reg _).trans hs3_12
    have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a)) := by
      rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_reg, hs3_6, Nat.max_eq_left (Nat.le_of_lt hlt)]
    have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs4_pres r hr
    obtain ⟨mf, sf, evs_s, hw_s, hacc_s, hlen_s, hcalls_s, hsp_s, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      eval_tail_store e m a hEnt hAdm tot m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc hs5_ra hs5_5 hs5_12 hs5_pres
    refine ⟨mf, sf,
      ⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iLdQuot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iDivu, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLdMin, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBgeuTl, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCmv, none⟩ :: evs_s,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 hw_s)))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp only [List.flatMap_cons, hacc_s, tailAccesses, dataAccessesAt,
        List.nil_append, List.cons_append]
      rw [hea_q, hea_m]
    · simp [hlen_s, hle]
    · simp [Contract.calls] at hcalls_s ⊢; exact hcalls_s
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
      · exact hpresT 2 (by simp [lp64dPreservedRegs])
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp_s ev hev'

private theorem eval_loop_suffix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (idx rem accNext : Nat) (_hk : idx < validatorsCount m a)
    (mJ : SailMachine) (sJ : CPU)
    (hbJ : ScalarBoard mJ) (hagJ : StateAgrees e.canRead mJ sJ)
    (hplJ : CodePlaced a.preset e.base sJ.mem) (hmemJ : ∀ p, sJ.mem p = m p)
    (hpcJ : sJ.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20))
    (hraJ : sJ.reg 1#5 = e.cpu.reg 1#5)
    (ha11J : sJ.reg 11#5 = addr a.config)
    (ha12J : sJ.reg 12#5 = addr a.out)
    (ha13J : sJ.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a))
    (ha14J : sJ.reg 14#5 = addr (validatorAddr m a idx))
    (ha15J : sJ.reg 15#5 = BitVec.ofNat 64 (rem + 1))
    (ht0J : sJ.reg 5#5 = BitVec.ofNat 64 accNext)
    (hpresJ : ∀ r ∈ lp64dPreservedRegs, sJ.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mJ3 sJ3 evs, SailSeg e.canRead mJ sJ mJ3 sJ3 evs ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 3 ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      ScalarBoard mJ3 ∧ StateAgrees e.canRead mJ3 sJ3 ∧
      CodePlaced a.preset e.base sJ3.mem ∧ (∀ p, sJ3.mem p = m p) ∧
      sJ3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sJ3.reg 1#5 = e.cpu.reg 1#5 ∧
      sJ3.reg 11#5 = addr a.config ∧
      sJ3.reg 12#5 = addr a.out ∧
      sJ3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
      sJ3.reg 14#5 = addr (validatorAddr m a (idx + 1)) ∧
      sJ3.reg 15#5 = BitVec.ofNat 64 rem ∧
      sJ3.reg 5#5 = BitVec.ofNat 64 accNext ∧
      (∀ r ∈ lp64dPreservedRegs, sJ3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  -- +0x14: addi a4, a4, 128
  obtain ⟨mJ1, hstepJ1, hbJ1, hagJ1⟩ :=
    step_addi a.preset mJ sJ e.base (loopOff a.preset + 20) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x08070713#32 (cw_lp_14 a.preset) (by cases a.preset <;> decide)
      0x080#12 14#5 14#5 (dec_addi14 mJ hbJ) hbJ hagJ hplJ hHim hpcJ
  obtain ⟨sJ1, hsJ1⟩ : ∃ sJ1, sJ1 = cpuStep sJ iAddi14 := ⟨_, rfl⟩
  rw [← hsJ1] at hagJ1
  have hsJ1_cpu : sJ1 = cpuPut (cpuAdvance sJ 4) 14#5 (sJ.reg 14#5 + (0x080#12 : BitVec 12).signExtend 64) := by
    rw [hsJ1]; exact cpuStep_addi14 sJ
  have hsJ1_pc : sJ1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 24) := by
    rw [hsJ1_cpu]; simp [hpcJ, pc_step]
  have hsJ1_mem : sJ1.mem = sJ.mem := by rw [hsJ1_cpu]; rfl
  have hsJ1_pl : CodePlaced a.preset e.base sJ1.mem := hsJ1_mem ▸ hplJ
  have hsJ1_memM (p : Addr) : sJ1.mem p = m p := by rw [hsJ1_mem, hmemJ]
  have hsJ1_ra : sJ1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hraJ
  have hsJ1_11 : sJ1.reg 11#5 = addr a.config := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha11J
  have hsJ1_12 : sJ1.reg 12#5 = addr a.out := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha12J
  have hsJ1_13 : sJ1.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha13J
  have hsJ1_14 : sJ1.reg 14#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hsJ1_cpu, cpuPut_reg_eq _ (by decide), ha14J]
    have hstep_va : validatorAddr m a (idx + 1) = validatorAddr m a idx + 128 := by
      unfold validatorAddr validatorAddrAt validatorMemBytes; omega
    have h128 : (128#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 128 := rfl
    rw [hstep_va, h128]
    exact (BitVec.ofNat_add (validatorAddr m a idx) 128).symm
  have hsJ1_15 : sJ1.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha15J
  have hsJ1_5 : sJ1.reg 5#5 = BitVec.ofNat 64 accNext := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ht0J
  have hsJ1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sJ1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hsJ1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hpresJ r hr
  -- +0x18: c.addi a5, -1
  obtain ⟨mJ2, hstepJ2, hbJ2, hagJ2⟩ :=
    step_caddi a.preset mJ1 sJ1 e.base (loopOff a.preset + 24) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x17fd#16 (ch_lp_18 a.preset) (by decide)
      0x3f#6 15#5 (dec_caddi15 mJ1 hbJ1) hbJ1 hagJ1 hsJ1_pl hHim hsJ1_pc
  obtain ⟨sJ2, hsJ2⟩ : ∃ sJ2, sJ2 = cpuStep sJ1 iCaddi15 := ⟨_, rfl⟩
  rw [← hsJ2] at hagJ2
  have hsJ2_cpu : sJ2 = cpuPut (cpuAdvance sJ1 2) 15#5 (sJ1.reg 15#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
    rw [hsJ2]; exact cpuStep_caddi15 sJ1
  have hsJ2_pc : sJ2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 26) := by
    rw [hsJ2_cpu]; simp [hsJ1_pc, pc_step]
  have hsJ2_mem : sJ2.mem = sJ1.mem := by rw [hsJ2_cpu]; rfl
  have hsJ2_pl : CodePlaced a.preset e.base sJ2.mem := hsJ2_mem ▸ hsJ1_pl
  have hsJ2_memM (p : Addr) : sJ2.mem p = m p := by rw [hsJ2_mem, hsJ1_memM]
  have hsJ2_ra : sJ2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_ra
  have hsJ2_11 : sJ2.reg 11#5 = addr a.config := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_11
  have hsJ2_12 : sJ2.reg 12#5 = addr a.out := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_12
  have hsJ2_13 : sJ2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_13
  have hsJ2_14 : sJ2.reg 14#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_14
  have hsJ2_15 : sJ2.reg 15#5 = BitVec.ofNat 64 rem := by
    rw [hsJ2_cpu, cpuPut_reg_eq _ (by decide), hsJ1_15]
    have hm1 : (0x3f#6 : BitVec 6).signExtend 64 = -1#64 := by decide
    rw [hm1, show (-1#64 : Addr) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have hsJ2_5 : sJ2.reg 5#5 = BitVec.ofNat 64 accNext := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_5
  have hsJ2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sJ2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hsJ2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hsJ1_pres r hr
  -- +0x1a: c.j -26 (back to loopOff)
  obtain ⟨mJ3, hstepJ3, hbJ3, hagJ3⟩ :=
    step_cj a.preset mJ2 sJ2 e.base (loopOff a.preset + 26) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (ch_lp_1a a.preset) hbJ2 hagJ2 hsJ2_pl hHim hsJ2_pc
  obtain ⟨sJ3, hsJ3⟩ : ∃ sJ3, sJ3 = cpuStep sJ2 iCj := ⟨_, rfl⟩
  rw [← hsJ3] at hagJ3
  have hsJ3_cpu : sJ3 = { sJ2 with pc := sJ2.pc + (-26#64 : Addr) } := by rw [hsJ3]; exact cpuStep_cj sJ2
  have hsJ3_pc : sJ3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hsJ3_cpu, hsJ2_pc, BitVec.add_assoc]
    have hback : BitVec.ofNat 64 (loopOff a.preset + 26) + (-26#64 : Addr) = BitVec.ofNat 64 (loopOff a.preset) := by
      cases a.preset <;> decide
    rw [hback]
  have hsJ3_mem : sJ3.mem = sJ2.mem := by rw [hsJ3_cpu]
  have hsJ3_pl : CodePlaced a.preset e.base sJ3.mem := hsJ3_mem ▸ hsJ2_pl
  have hsJ3_memM (p : Addr) : sJ3.mem p = m p := by rw [hsJ3_mem, hsJ2_memM]
  have hsJ3_regs : sJ3.regs = sJ2.regs := by rw [hsJ3_cpu]
  have hsJ3_reg (r : Reg) : sJ3.reg r = sJ2.reg r := by simp only [CPU.reg, hsJ3_regs]
  have hsJ3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sJ3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    (hsJ3_reg _).trans (hsJ2_pres r hr)
  refine ⟨mJ3, sJ3,
    [⟨sJ.pc, sJ.reg 2#5, dataAccessesAt sJ iAddi14, none⟩,
     ⟨sJ1.pc, sJ1.reg 2#5, dataAccessesAt sJ1 iCaddi15, none⟩,
     ⟨sJ2.pc, sJ2.reg 2#5, dataAccessesAt sJ2 iCj, none⟩],
    .step rfl hstepJ1 hsJ1 hagJ1 (.step rfl hstepJ2 hsJ2 hagJ2 (.step rfl hstepJ3 hsJ3 hagJ3 (.nil mJ3 sJ3))),
    by simp [dataAccessesAt], rfl, by simp [Contract.calls], ?_, hbJ3, hagJ3, hsJ3_pl, hsJ3_memM, hsJ3_pc,
    (hsJ3_reg _).trans hsJ2_ra, (hsJ3_reg _).trans hsJ2_11, (hsJ3_reg _).trans hsJ2_12,
    (hsJ3_reg _).trans hsJ2_13, (hsJ3_reg _).trans hsJ2_14, (hsJ3_reg _).trans hsJ2_15,
    (hsJ3_reg _).trans hsJ2_5, hsJ3_pres⟩
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl
  · exact hpresJ 2 (by simp [lp64dPreservedRegs])
  · exact hsJ1_pres 2 (by simp [lp64dPreservedRegs])
  · exact hsJ2_pres 2 (by simp [lp64dPreservedRegs])

private theorem eval_loop_and_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∀ (rem idx acc : Nat), idx + rem = validatorsCount m a → acc ≤ idx →
      ∀ (mL : SailMachine) (sL : CPU),
      ScalarBoard mL → StateAgrees e.canRead mL sL →
      CodePlaced a.preset e.base sL.mem → (∀ p, sL.mem p = m p) →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      sL.reg 11#5 = addr a.config →
      sL.reg 12#5 = addr a.out →
      sL.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
      sL.reg 14#5 = addr (validatorAddr m a idx) →
      sL.reg 15#5 = BitVec.ofNat 64 rem →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs, SailWalk e.canRead mL sL mf sf evs ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ++ tailAccesses a ∧
        evs.length = loopSteps m a idx rem +
          (if minPerEpochChurnLimit m a ≤ (acc + activeCountRem a.preset m a.state idx rem 0) / churnLimitQuotient m a then 7 else 8) ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        sf.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
        (∀ p, sf.mem p =
          store64Mem m (addr a.out)
            (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) ((acc + activeCountRem a.preset m a.state idx rem 0) / churnLimitQuotient m a))) p) := by
  intro rem
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hRamAll := (show ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 by
    rw [← hImg.2.2.2.1]; exact hadm.board).2
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  induction rem with
  | zero =>
    intro idx acc hidx_sum hacc_le mL sL hbL hagL hplL hmemL hpcL hraL ha11L ha12L ha13L ha14L ha15L ht0L hpresL
    have hz : sL.reg 15#5 = 0#64 := ha15L
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_beqz a.preset mL sL e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_00 a.preset) hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iBeqz := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = { sL with pc := if sL.reg 15#5 = 0#64 then sL.pc + 28#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1]; exact cpuStep_beqz sL
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs1_cpu]; simp only [hz, ite_true]; rw [hpcL, pc_step]; rfl
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmemL p
    have hs1_regs : s1.regs = sL.regs := by rw [hs1_cpu]
    have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by simp only [CPU.reg, hs1_regs]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs1_reg _).trans (hpresL r hr)
    have hacc_lt : acc < 2 ^ 64 := by
      have hvc_lt : validatorsCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
      change validatorsCount m a < 2 ^ 64 at hvc_lt
      omega
    obtain ⟨mf, sf, evs_t, hw_t, hacc_t, hlen_t, hcalls_t, hsp_t, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      eval_tail e m a hEnt hAdm acc hacc_lt m1 s1 hb1 hag1 hs1_pl hs1_memM hs1_pc
        ((hs1_reg _).trans hraL) ((hs1_reg _).trans ha11L) ((hs1_reg _).trans ha12L)
        ((hs1_reg _).trans ht0L) hs1_pres
    refine ⟨mf, sf, ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ :: evs_t,
      .step rfl hstep1 hs1 hag1 hw_t, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp [loopAccesses, dataAccessesAt, hacc_t]
    · simp only [loopSteps, activeCountRem, Nat.add_zero, List.length_cons] at hlen_t ⊢
      rw [hlen_t]
      by_cases hle : minPerEpochChurnLimit m a ≤ acc / churnLimitQuotient m a <;> simp [hle]
    · simp [Contract.calls] at hcalls_t ⊢; exact hcalls_t
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev'
      · exact hpresL 2 (by simp [lp64dPreservedRegs])
      · exact hsp_t ev hev'
  | succ rem ih =>
    intro idx acc hidx_sum hacc_le mL sL hbL hagL hplL hmemL hpcL hraL ha11L ha12L ha13L ha14L ha15L ht0L hpresL
    have hk : idx < validatorsCount m a := by omega
    have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
      hEnt.2.2.2.2.1
    have hvpart8 : validatorsPartOffset m a % 8 = 0 := hEnt.2.2.1
    have hast8 : a.state % 8 = 0 := hEnt.1
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hvc_lt : validatorsCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
      change validatorsCount m a < 2 ^ 64 at hvc_lt
      omega
    have hnz : sL.reg 15#5 ≠ 0#64 := by
      rw [ha15L]; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, show (0#64 : Addr).toNat = 0 from rfl] at ht
      omega
    -- +0x00: c.beqz a5, +28 (not taken)
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_beqz a.preset mL sL e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_00 a.preset) hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iBeqz := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = { sL with pc := if sL.reg 15#5 = 0#64 then sL.pc + 28#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1]; exact cpuStep_beqz sL
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 2) := by
      rw [hs1_cpu]; simp only [hnz, ite_false, cpuAdvance]; rw [hpcL, pc_step]
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmemL p
    have hs1_regs : s1.regs = sL.regs := by rw [hs1_cpu]
    have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by simp only [CPU.reg, hs1_regs]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs1_reg _).trans (hpresL r hr)
    -- +0x02: ld t1, 0x68(a4) (activation_epoch)
    have hfit_act := fits_validator_field m a hfit_part hk validatorActivationEpochOffset (by decide)
    have hea_act : s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64 =
        addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
      rw [hs1_reg, ha14L, show (0x068#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorActivationEpochOffset from rfl,
        ← addr_add_nat (validatorAddr m a idx) validatorActivationEpochOffset (by unfold Fits at hfit_act; omega)]
    have hal_act : (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hea_act]
      simp only [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfit_act; omega : validatorAddr m a idx + validatorActivationEpochOffset < 2 ^ 64)]
      unfold validatorAddr validatorAddrAt validatorMemBytes validatorActivationEpochOffset
      change (a.state + validatorsPartOffset m a + 128 * idx + 104) % 8 = 0
      omega
    have hact_rd : ∀ j < 8, e.canRead (addr (validatorAddr m a idx + validatorActivationEpochOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inr (Or.inl (within_validator_field m a hfit_part hk validatorActivationEpochOffset (by decide) j hj)))
    have hwin_act : RAMWindow (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64) 8 :=
      hea_act ▸ ramWindow_8_of_pointwise hRamAll _ hfit_act hact_rd
    have hspan_act : canReadSpan e.canRead (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64) 8 = true :=
      hea_act ▸ canReadSpan_of_all _ 8 hact_rd
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_i_ld_off a.preset m1 s1 e.base (loopOff a.preset + 2) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x06873303#32 (cw_lp_02 a.preset) (by cases a.preset <;> decide)
        0x068#12 14#5 6#5 (dec_ldAct m1 hb1) hb1 hag1 hs1_pl hHim hs1_pc hwin_act hal_act hspan_act
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLdAct := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64)) := by
      rw [hs2]; exact cpuStep_ldAct s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 6) := by
      rw [hs2_cpu]; simp [hs1_pc, pc_step]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact hraL
    have hs2_11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha11L
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha12L
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha13L
    have hs2_14 : s2.reg 14#5 = addr (validatorAddr m a idx) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha14L
    have hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha15L
    have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ht0L
    have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hea_act]
      have hrm : read64Mem s1.mem = read64Mem m := by congr 1; funext p; exact hs1_memM p
      rw [hrm]
      exact read64Mem_eq_ofNat_u64At m _ hfit_act
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    -- +0x06: ld t2, 0x70(a4) (exit_epoch)
    have hfit_exit := fits_validator_field m a hfit_part hk validatorExitEpochOffset (by decide)
    have hea_exit : s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64 =
        addr (validatorAddr m a idx + validatorExitEpochOffset) := by
      rw [hs2_14, show (0x070#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorExitEpochOffset from rfl,
        ← addr_add_nat (validatorAddr m a idx) validatorExitEpochOffset (by unfold Fits at hfit_exit; omega)]
    have hal_exit : (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hea_exit]
      simp only [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfit_exit; omega : validatorAddr m a idx + validatorExitEpochOffset < 2 ^ 64)]
      unfold validatorAddr validatorAddrAt validatorMemBytes validatorExitEpochOffset
      change (a.state + validatorsPartOffset m a + 128 * idx + 112) % 8 = 0
      omega
    have hexit_rd : ∀ j < 8, e.canRead (addr (validatorAddr m a idx + validatorExitEpochOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inr (Or.inl (within_validator_field m a hfit_part hk validatorExitEpochOffset (by decide) j hj)))
    have hwin_exit : RAMWindow (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64) 8 :=
      hea_exit ▸ ramWindow_8_of_pointwise hRamAll _ hfit_exit hexit_rd
    have hspan_exit : canReadSpan e.canRead (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64) 8 = true :=
      hea_exit ▸ canReadSpan_of_all _ 8 hexit_rd
    obtain ⟨m3, hstep3, hb3, hag3⟩ :=
      step_i_ld_off a.preset m2 s2 e.base (loopOff a.preset + 6) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x07073383#32 (cw_lp_06 a.preset) (by cases a.preset <;> decide)
        0x070#12 14#5 7#5 (dec_ldExit m2 hb2) hb2 hag2 hs2_pl hHim hs2_pc hwin_exit hal_exit hspan_exit
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLdExit := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 7#5 (read64Mem s2.mem (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64)) := by
      rw [hs3]; exact cpuStep_ldExit s2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 10) := by
      rw [hs3_cpu]; simp [hs2_pc, pc_step]
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
    have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
    have hs3_11 : s3.reg 11#5 = addr a.config := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_11
    have hs3_12 : s3.reg 12#5 = addr a.out := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
    have hs3_14 : s3.reg 14#5 = addr (validatorAddr m a idx) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_14
    have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_15
    have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_5
    have hs3_6 : s3.reg 6#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_6
    have hs3_7 : s3.reg 7#5 = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
      rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hea_exit]
      have hrm : read64Mem s2.mem = read64Mem m := by congr 1; funext p; exact hs2_memM p
      rw [hrm]
      exact read64Mem_eq_ofNat_u64At m _ hfit_exit
    have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]; exact hs2_pres r hr
    -- +0x0a: bltu a3, t1, +10 (to loopOff + 20)
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_bltu a.preset m3 s3 e.base (loopOff a.preset + 10) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (cw_lp_0a a.preset) (by cases a.preset <;> decide)
        hb3 hag3 hs3_pl hHim hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iBltu := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = { s3 with pc := if (s3.reg 13#5).toNat < (s3.reg 6#5).toNat then s3.pc + 10#64 else (cpuAdvance s3 4).pc } := by
      rw [hs4]; exact cpuStep_bltu s3
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]
    have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
    have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
    have hs4_regs : s4.regs = s3.regs := by rw [hs4_cpu]
    have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by simp only [CPU.reg, hs4_regs]
    have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs4_reg _).trans (hs3_pres r hr)
    have hcur_lt : currentEpoch m a < 2 ^ 64 := by
      have hslt := SailData.Mem.u64At_lt m (a.state + beaconStateSlotOffset)
      unfold currentEpoch currentEpochAt stateSlotAt slotsPerEpoch
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslt
    have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hexit_lt : validatorExitEpoch m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hbltu_iff : (s3.reg 13#5).toNat < (s3.reg 6#5).toNat ↔
        currentEpoch m a < validatorActivationEpoch m a idx := by
      rw [hs3_13, hs3_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur_lt, Nat.mod_eq_of_lt hact_lt]
    by_cases hnot_act : currentEpoch m a < validatorActivationEpoch m a idx
    · -- Case 1: bltu taken -> jump to loopOff + 20, inactive
      have hcondT : (s3.reg 13#5).toNat < (s3.reg 6#5).toNat := hbltu_iff.mpr hnot_act
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
        simp only [hs4_cpu, hcondT, ite_true, hs3_pc, pc_step]
      have hact_f : isActiveAt a.preset m a.state idx = false := by
        unfold isActiveAt
        rw [decide_eq_false_iff_not]
        exact fun ⟨hle, _⟩ => Nat.lt_le_asymm hnot_act hle
      have hrem_eq : acc + activeCountRem a.preset m a.state idx (rem + 1) 0 =
          acc + activeCountRem a.preset m a.state (idx + 1) rem 0 := by
        simp only [activeCountRem, hact_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨mJ3, sJ3, evs_s, hseg_s, hacc_s, hlen_s, hcalls_s, hsp_s,
          hbJ3, hagJ3, hplJ3, hmemJ3, hpcJ3, hraJ3, ha11J3, ha12J3, ha13J3, ha14J3, ha15J3, ht0J3, hpresJ3⟩ :=
        eval_loop_suffix e m a hEnt hAdm idx rem acc hk m4 s4 hb4 hag4 hs4_pl hs4_memM hs4_pc
          ((hs4_reg _).trans hs3_ra) ((hs4_reg _).trans hs3_11) ((hs4_reg _).trans hs3_12)
          ((hs4_reg _).trans hs3_13) ((hs4_reg _).trans hs3_14) ((hs4_reg _).trans hs3_15)
          ((hs4_reg _).trans hs3_5) hs4_pres
      obtain ⟨mf, sf, evs_ih, hw_ih, hacc_ih, hlen_ih, hcalls_ih, hsp_ih, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
        ih (idx + 1) acc (by omega) (by omega) mJ3 sJ3 hbJ3 hagJ3 hplJ3 hmemJ3 hpcJ3
          hraJ3 ha11J3 ha12J3 ha13J3 ha14J3 ha15J3 ht0J3 hpresJ3
      refine ⟨mf, sf,
        ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ ::
        ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdAct, none⟩ ::
        ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLdExit, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBltu, none⟩ :: (evs_s ++ evs_ih),
        .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 (hseg_s.toWalk hw_ih)))),
        ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, (fun p => by rw [hmem_f p, hrem_eq])⟩
      · simp only [List.flatMap_cons, List.flatMap_append, hacc_s, hacc_ih, List.nil_append,
          loopAccesses, dataAccessesAt, List.cons_append]
        rw [hea_act, hea_exit]
      · simp only [List.length_cons, List.length_append, hlen_s, hlen_ih, loopSteps, hnot_act, ↓reduceIte, hrem_eq]
        omega
      · simp only [Contract.calls, List.filterMap_cons, List.filterMap_append] at hcalls_s hcalls_ih ⊢
        simp [hcalls_s, hcalls_ih]
      · intro ev hev
        simp only [List.mem_cons, List.mem_append] at hev
        rcases hev with rfl | rfl | rfl | rfl | hev_s | hev_i
        · exact hpresL 2 (by simp [lp64dPreservedRegs])
        · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
        · exact hsp_s ev hev_s
        · exact hsp_ih ev hev_i
    · -- Case 2: bltu not taken -> loopOff + 14: bgeu a3, t2, +6
      have hcondF : ¬((s3.reg 13#5).toNat < (s3.reg 6#5).toNat) := mt hbltu_iff.mp hnot_act
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 14) := by
        simp only [hs4_cpu, hcondF, ite_false, cpuAdvance, hs3_pc, pc_step]
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_bgeu a.preset m4 s4 e.base (loopOff a.preset + 14) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide) 0x0076f363#32 (cw_lp_0e a.preset) (by cases a.preset <;> decide)
          7#5 13#5 (dec_bgeuLp m4 hb4) hb4 hag4 hs4_pl hHim hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iBgeuLp := ⟨_, rfl⟩
      have hs5_cpu : s5 = { s4 with pc := if (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat then s4.pc + 6#64 else (cpuAdvance s4 4).pc } := by
        rw [hs5]; exact cpuStep_bgeuLp s4
      have h5_eq : { s4 with pc := if (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat then s4.pc + 6#64 else (cpuAdvance s4 4).pc } = s5 :=
        hs5_cpu.symm
      rw [h5_eq] at hag5
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]
      have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
      have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
      have hs5_regs : s5.regs = s4.regs := by rw [hs5_cpu]
      have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by simp only [CPU.reg, hs5_regs]
      have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        (hs5_reg _).trans (hs4_pres r hr)
      have hbgeu_iff : (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat ↔
          validatorExitEpoch m a idx ≤ currentEpoch m a := by
        rw [hs4_reg, hs4_reg, hs3_7, hs3_13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hexit_lt, Nat.mod_eq_of_lt hcur_lt]
      by_cases hexited : validatorExitEpoch m a idx ≤ currentEpoch m a
      · -- Case 2a: bgeu taken -> jump to loopOff + 20, inactive
        have hcondT2 : (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat := hbgeu_iff.mpr hexited
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
          simp only [hs5_cpu, hcondT2, ite_true, hs4_pc, pc_step]
        have hact_f : isActiveAt a.preset m a.state idx = false := by
          unfold isActiveAt
          rw [decide_eq_false_iff_not]
          exact fun ⟨_, hlt⟩ => Nat.not_lt.mpr hexited hlt
        have hrem_eq : acc + activeCountRem a.preset m a.state idx (rem + 1) 0 =
            acc + activeCountRem a.preset m a.state (idx + 1) rem 0 := by
          simp only [activeCountRem, hact_f, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨mJ3, sJ3, evs_s, hseg_s, hacc_s, hlen_s, hcalls_s, hsp_s,
            hbJ3, hagJ3, hplJ3, hmemJ3, hpcJ3, hraJ3, ha11J3, ha12J3, ha13J3, ha14J3, ha15J3, ht0J3, hpresJ3⟩ :=
          eval_loop_suffix e m a hEnt hAdm idx rem acc hk m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_ra))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_11))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_12))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_13))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_14))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_15))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_5)) hs5_pres
        obtain ⟨mf, sf, evs_ih, hw_ih, hacc_ih, hlen_ih, hcalls_ih, hsp_ih, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
          ih (idx + 1) acc (by omega) (by omega) mJ3 sJ3 hbJ3 hagJ3 hplJ3 hmemJ3 hpcJ3
            hraJ3 ha11J3 ha12J3 ha13J3 ha14J3 ha15J3 ht0J3 hpresJ3
        refine ⟨mf, sf,
          ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ ::
          ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdAct, none⟩ ::
          ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLdExit, none⟩ ::
          ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBltu, none⟩ ::
          ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iBgeuLp, none⟩ :: (evs_s ++ evs_ih),
          .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (hseg_s.toWalk hw_ih))))),
          ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, (fun p => by rw [hmem_f p, hrem_eq])⟩
        · simp only [List.flatMap_cons, List.flatMap_append, hacc_s, hacc_ih, List.nil_append,
            loopAccesses, dataAccessesAt, List.cons_append]
          rw [hea_act, hea_exit]
        · simp only [List.length_cons, List.length_append, hlen_s, hlen_ih, loopSteps, hnot_act, hexited, ↓reduceIte, hrem_eq]
          omega
        · simp only [Contract.calls, List.filterMap_cons, List.filterMap_append] at hcalls_s hcalls_ih ⊢
          simp [hcalls_s, hcalls_ih]
        · intro ev hev
          simp only [List.mem_cons, List.mem_append] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | hev_s | hev_i
          · exact hpresL 2 (by simp [lp64dPreservedRegs])
          · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp_s ev hev_s
          · exact hsp_ih ev hev_i
      · -- Case 2b: active! execute c.addi t0, 1 at loopOff + 18
        have hcondF2 : ¬((s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat) := mt hbgeu_iff.mp hexited
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) := by
          simp only [hs5_cpu, hcondF2, ite_false, cpuAdvance, hs4_pc, pc_step]
        obtain ⟨m6, hstep6, hb6, hag6⟩ :=
          step_caddi a.preset m5 s5 e.base (loopOff a.preset + 18) (by cases a.preset <;> decide)
            (by cases a.preset <;> decide) 0x0285#16 (ch_lp_12 a.preset) (by decide)
            1#6 5#5 (dec_caddi5 m5 hb5) hb5 hag5 hs5_pl hHim hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCaddi5 := ⟨_, rfl⟩
        rw [← hs6] at hag6
        have hs6_cpu : s6 = cpuPut (cpuAdvance s5 2) 5#5 (s5.reg 5#5 + (1#6 : BitVec 6).signExtend 64) := by
          rw [hs6]; exact cpuStep_caddi5 s5
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
          rw [hs6_cpu]; simp [hs5_pc, pc_step]
        have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
        have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
        have hs6_memM (p : Addr) : s6.mem p = m p := by rw [hs6_mem, hs5_memM]
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_ra
        have hs6_11 : s6.reg 11#5 = addr a.config := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_11
        have hs6_12 : s6.reg 12#5 = addr a.out := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_12
        have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_13
        have hs6_14 : s6.reg 14#5 = addr (validatorAddr m a idx) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_14
        have hs6_15 : s6.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_15
        have hs6_5 : s6.reg 5#5 = BitVec.ofNat 64 (acc + 1) := by
          rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_reg, hs3_5]
          have h1 : (1#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 := rfl
          rw [h1, ← BitVec.ofNat_add]
        have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs5_pres r hr
        have hact_t : isActiveAt a.preset m a.state idx = true := by
          change decide (validatorActivationEpoch m a idx ≤ currentEpoch m a ∧
            currentEpoch m a < validatorExitEpoch m a idx) = true
          rw [decide_eq_true_eq]; constructor <;> omega
        have hrem_eq : acc + activeCountRem a.preset m a.state idx (rem + 1) 0 =
            (acc + 1) + activeCountRem a.preset m a.state (idx + 1) rem 0 := by
          simp only [activeCountRem, hact_t, ↓reduceIte]
          rw [activeCountRem_acc a.preset m a.state rem (idx + 1) 1]
          omega
        obtain ⟨mJ3, sJ3, evs_s, hseg_s, hacc_s, hlen_s, hcalls_s, hsp_s,
            hbJ3, hagJ3, hplJ3, hmemJ3, hpcJ3, hraJ3, ha11J3, ha12J3, ha13J3, ha14J3, ha15J3, ht0J3, hpresJ3⟩ :=
          eval_loop_suffix e m a hEnt hAdm idx rem (acc + 1) hk m6 s6 hb6 hag6 hs6_pl hs6_memM hs6_pc
            hs6_ra hs6_11 hs6_12 hs6_13 hs6_14 hs6_15 hs6_5 hs6_pres
        obtain ⟨mf, sf, evs_ih, hw_ih, hacc_ih, hlen_ih, hcalls_ih, hsp_ih, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
          ih (idx + 1) (acc + 1) (by omega) (by omega) mJ3 sJ3 hbJ3 hagJ3 hplJ3 hmemJ3 hpcJ3
            hraJ3 ha11J3 ha12J3 ha13J3 ha14J3 ha15J3 ht0J3 hpresJ3
        refine ⟨mf, sf,
          ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ ::
          ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdAct, none⟩ ::
          ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLdExit, none⟩ ::
          ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBltu, none⟩ ::
          ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iBgeuLp, none⟩ ::
          ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iCaddi5, none⟩ :: (evs_s ++ evs_ih),
          .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6 (hseg_s.toWalk hw_ih)))))),
          ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, (fun p => by rw [hmem_f p, hrem_eq])⟩
        · simp only [List.flatMap_cons, List.flatMap_append, hacc_s, hacc_ih, List.nil_append,
            loopAccesses, dataAccessesAt, List.cons_append]
          rw [hea_act, hea_exit]
        · simp only [List.length_cons, List.length_append, hlen_s, hlen_ih, loopSteps, hnot_act, hexited, ↓reduceIte, hrem_eq]
          omega
        · simp only [Contract.calls, List.filterMap_cons, List.filterMap_append] at hcalls_s hcalls_ih ⊢
          simp [hcalls_s, hcalls_ih]
        · intro ev hev
          simp only [List.mem_cons, List.mem_append] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev_s | hev_i
          · exact hpresL 2 (by simp [lp64dPreservedRegs])
          · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp_s ev hev_s
          · exact hsp_ih ev hev_i

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ mf sf evs, SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = fullSteps m a ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)) p) := by
  obtain ⟨mP, sP, evsP, hsegP, haccP, hlenP, hcallsP, hspP, hbP, hagP, hplP, hmemP, hpcP,
      hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
    eval_prelude e m a hEnt hAdm
  obtain ⟨mf, sf, evsL, hwalkL, haccL, hlenL, hcallsL, hspL, hpcF, hpresF, ha0F, hmemF⟩ :=
    eval_loop_and_tail e m a hEnt hAdm (validatorsCount m a) 0 0 (Nat.zero_add _) (Nat.zero_le _)
      mP sP hbP hagP hplP hmemP hpcP hraP h11P h12P h13P h14P h15P h5P hpresP
  have hact_eq : 0 + activeCountRem a.preset m a.state 0 (validatorsCount m a) 0 = activeCount m a := by
    unfold activeCount; simp
  have hexp_eq : max (minPerEpochChurnLimit m a)
      ((0 + activeCountRem a.preset m a.state 0 (validatorsCount m a) 0) / churnLimitQuotient m a) =
      expectedChurnLimit m a := by
    dsimp only [expectedChurnLimit]; rw [hact_eq]
  refine ⟨mf, sf, evsP ++ evsL, hsegP.toWalk hwalkL, ?_, ?_, ?_, ?_, hpcF, hpresF, ha0F, ?_⟩
  · dsimp only [fullAccesses]; rw [List.flatMap_append, haccP, haccL, ← List.append_assoc]
  · dsimp only [fullSteps]; rw [List.length_append, hlenP, hlenL, hact_eq, Nat.add_assoc]
  · rw [calls_append, hcallsP, hcallsL]; rfl
  · intro ev hev
    rcases List.mem_append.mp hev with hevP | hevL
    · exact hspP ev hevP
    · exact hspL ev hevL
  · intro p; rw [hmemF p, hexp_eq]

/-! ## Contract Theorems: `equal`, `publicTrace`, `nonVacuity` -/

private theorem stackUse_eq_zero (e : Env) : ∀ (evs : List Event),
    (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) → stackUse e evs = 0 := by
  intro evs hsp
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    have hev : ev.sp = e.cpu.reg 2#5 := hsp ev List.mem_cons_self
    have hrest : stackUse e rest = 0 := ih (fun x hx => hsp x (List.mem_cons_of_mem _ hx))
    unfold stackUse at hrest ⊢
    have hsub : (e.cpu.reg 2 - ev.sp).toNat = 0 := by
      rw [hev, show (2#5 : Reg) = 2 from rfl, BitVec.sub_self, BitVec.toNat_zero]
    simp only [List.map_cons, List.foldl_cons, hsub, Nat.zero_max]
    exact hrest

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hAdm
  have hadm := hAdm.1.2
  obtain ⟨_, _, _, hImg⟩ := hAdm.2
  have hexecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2
  obtain ⟨mf, sf, evs, hwalk, hacc_full, hlen_full, hcalls, hsp_eq,
      hf_pc, hf_pres, hf_a0, hf_mem⟩ := eval_fn e m a hEnt hAdm
  let f : Final := ⟨mf, sf⟩
  have hst : (project e f.cpu evs).status = Status.OK := by
    change (f.cpu.reg 10).toNat = Status.OK
    rw [show (10 : Reg) = 10#5 from rfl, hf_a0]; rfl
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hstack_zero : stackUse e evs = 0 := stackUse_eq_zero e evs hsp_eq
  have hstack : stackUse e evs ≤ spec.stackBound .riscv64 m a := by
    rw [hstack_zero]; exact Nat.zero_le _
  have hexp_lt : expectedChurnLimit m a < 2 ^ 64 := expectedChurnLimit_lt m a
  have hguar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu evs) :=
    { result := by
        refine ⟨hst, UInt64.ofNat (expectedChurnLimit m a),
          getValidatorChurnLimit_stateAt_eq m a hEnt, ?_⟩
        refine ⟨?_, ?_⟩
        · rw [UInt64.toNat_ofNat_of_lt' hexp_lt]; exact hexp_lt
        · change Lantern.Reference.u64At (fun p => f.cpu.mem p) a.out = (UInt64.ofNat (expectedChurnLimit m a)).toNat
          have hm' : (fun p => f.cpu.mem p) = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)) :=
            funext hf_mem
          rw [hm', u64At_store64Mem m a.out _ hfit_out, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hexp_lt, UInt64.toNat_ofNat_of_lt' hexp_lt]
      writes := by
        intro p hp
        dsimp only [project, dataBytes] at hp
        rw [hacc_full] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
        rcases hacc_in with ⟨hacc_full_in, hacc_w⟩
        simp only [fullAccesses, List.mem_append, preludeAccesses, tailAccesses,
          List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
        rcases hacc_full_in with ((h | h | h) | hlp) | (h | h | h)
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · have hw := loopAccesses_writes_empty m a (validatorsCount m a) 0 acc hlp
          rw [hw] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_out a hfit_out j hj)
      reads := by
        intro p hp
        dsimp only [project, dataBytes] at hp
        rw [hacc_full] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
        rcases hacc_in with ⟨hacc_full_in, hacc_r⟩
        simp only [fullAccesses, List.mem_append, preludeAccesses, tailAccesses,
          List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
        rcases hacc_full_in with ((h | h | h) | hlp) | (h | h | h)
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (state_slot_fits a.preset) j hj))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj))
        · exact Or.inl (Or.inr (Or.inl (loopAccesses_reads_subset m a hfit_part (validatorsCount m a) 0 (Nat.zero_add _) acc hlp p hp_acc)))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg churnLimitQuotientOffset config_churn_quotient_fits j hj)))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_churn_fits j hj)))
        · rw [h] at hacc_r; simp at hacc_r
      unchanged := by
        intro p hnw _ _
        change f.cpu.mem p = m p
        rw [hf_mem p, store64Mem_outside m a.out _ hfit_out p hnw]
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls]
      effects := by simp [project, spec, GetValidatorChurnLimit.spec]
      stack := by dsimp only [project]; rw [hstack_zero]; exact Nat.zero_le _
      steps := by
        simp only [project, hlen_full]
        exact fullSteps_le_bound m a }
  have hret : Returned e f := ⟨hf_pc, hf_pres⟩
  refine ⟨⟨f, project e f.cpu evs, evs, hexecEq.symm ▸ hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  rw [hexecEq] at hwalk'
  obtain ⟨hm_eq, hcpu_eq, hevs_eq⟩ := SailWalk.unique hwalk hwalk'
  have hf_eq : f' = f := by
    cases f'; cases hm_eq; cases hcpu_eq; rfl
  subst hf_eq; subst hevs_eq
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  simp only [dataBytes, hacc, pubFilter_eq hpub]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨_, _, evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨_, _, evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨_, _, _, hImg1⟩ := hadm1.2
  obtain ⟨_, _, _, hImg2⟩ := hadm2.2
  rw [hImg1.2.2.2.2.2.2] at hwalk1'
  rw [hImg2.2.2.2.2.2.2] at hwalk2'
  obtain ⟨_, _, h_eq1⟩ := SailWalk.unique hwalk1 hwalk1'
  obtain ⟨_, _, h_eq2⟩ := SailWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2, ← h_eq1, ← h_eq2]
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m₁ a) (validatorMemBytes * validatorsCount m₁ a) :=
    hent1.2.2.2.2.1
  have hfit_cfg : Fits a.config configSize := hent1.2.2.2.2.2.2.1
  have hslot_eq : stateSlotAt m₁ a.state = stateSlotAt m₂ a.state := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (state_slot_fits a.preset) j hj)) not_false
  have hcur_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    unfold currentEpoch currentEpochAt; rw [hslot_eq]
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj)) not_false
  have hpart_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj)) not_false
  have hva_eq : ∀ i, validatorAddr m₁ a i = validatorAddr m₂ a i := by
    intro i
    change a.state + validatorsPartOffset m₁ a + validatorMemBytes * i = a.state + validatorsPartOffset m₂ a + validatorMemBytes * i
    rw [hpart_eq]
  have hact_eq : ∀ i < validatorsCount m₁ a, validatorActivationEpoch m₁ a i = validatorActivationEpoch m₂ a i := by
    intro i hi
    unfold validatorActivationEpoch validatorActivationEpochAt
    rw [show validatorAddrAt a.preset m₁ a.state i = validatorAddr m₁ a i from rfl, hva_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_validator_field m₁ a hfit_part hi validatorActivationEpochOffset (by decide) j hj
      rwa [hva_eq i] at hw))) not_false
  have hexit_eq : ∀ i < validatorsCount m₁ a, validatorExitEpoch m₁ a i = validatorExitEpoch m₂ a i := by
    intro i hi
    unfold validatorExitEpoch validatorExitEpochAt
    rw [show validatorAddrAt a.preset m₁ a.state i = validatorAddr m₁ a i from rfl, hva_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_validator_field m₁ a hfit_part hi validatorExitEpochOffset (by decide) j hj
      rwa [hva_eq i] at hw))) not_false
  have hisact_eq : ∀ i < validatorsCount m₁ a, isActiveAt a.preset m₁ a.state i = isActiveAt a.preset m₂ a.state i := by
    intro i hi
    unfold isActiveAt
    rw [show currentEpochAt a.preset m₁ a.state = currentEpoch m₁ a from rfl,
        show currentEpochAt a.preset m₂ a.state = currentEpoch m₂ a from rfl,
        show validatorActivationEpochAt a.preset m₁ a.state i = validatorActivationEpoch m₁ a i from rfl,
        show validatorActivationEpochAt a.preset m₂ a.state i = validatorActivationEpoch m₂ a i from rfl,
        show validatorExitEpochAt a.preset m₁ a.state i = validatorExitEpoch m₁ a i from rfl,
        show validatorExitEpochAt a.preset m₂ a.state i = validatorExitEpoch m₂ a i from rfl,
        hcur_eq, hact_eq i hi, hexit_eq i hi]
  have hq_eq : churnLimitQuotient m₁ a = churnLimitQuotient m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_config_field a hfit_cfg churnLimitQuotientOffset config_churn_quotient_fits j hj))) not_false
  have hmin_eq : minPerEpochChurnLimit m₁ a = minPerEpochChurnLimit m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_churn_fits j hj))) not_false
  have hloop_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem ∧
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem ∧
      activeCountRem a.preset m₁ a.state idx rem 0 = activeCountRem a.preset m₂ a.state idx rem 0 := by
    intro rem
    induction rem with
    | zero => intro idx _; exact ⟨rfl, rfl, rfl⟩
    | succ rem ih =>
      intro idx hsum
      have hi : idx < validatorsCount m₁ a := by omega
      have ⟨ihA, ihS, ihC⟩ := ih (idx + 1) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [loopAccesses]; rw [hva_eq idx, ihA]
      · dsimp only [loopSteps]; rw [hcur_eq, hact_eq idx hi, hexit_eq idx hi, ihS]
      · dsimp only [activeCountRem]; rw [hisact_eq idx hi]
        cases isActiveAt a.preset m₂ a.state idx <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ihC
        · rw [activeCountRem_acc a.preset m₁ a.state rem (idx + 1) 1,
              activeCountRem_acc a.preset m₂ a.state rem (idx + 1) 1, ihC]
  have ⟨hloopA, hloopS, hactC⟩ := hloop_eq (validatorsCount m₁ a) 0 (Nat.zero_add _)
  have hactive_eq : activeCount m₁ a = activeCount m₂ a := by
    unfold activeCount; rw [← hvc_eq, hactC]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2]; dsimp only [fullAccesses]; rw [hloopA, ← hvc_eq]
  have hstep_eq : evs1.length = evs2.length := by
    rw [hlen1, hlen2]; dsimp only [fullSteps]; rw [hloopS, ← hvc_eq, hactive_eq, hq_eq, hmin_eq]
  have hreads : (project e₁ f₁.cpu evs1).reads = (project e₂ f₂.cpu evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁.cpu evs1).writes = (project e₂ f₂.cpu evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁.cpu evs1).calls = (project e₂ f₂.cpu evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁.cpu evs1).steps = (project e₂ f₂.cpu evs2).steps := by
    dsimp only [project]; rw [hstep_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

/-! ## Concrete `nonVacuity` Witness -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80010000#64
private def wRa   : Addr := 0x80004000#64

private def wArgs : Args where
  preset := .minimal
  state  := 0x80020000
  config := 0x80028000
  out    := 0x80030000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  let n := p.toNat
  if 0x80001000 ≤ n ∧ n < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (n - 0x80001000)
  else if n = wArgs.state + validatorsOffset .minimal then 0xe8#8
  else if n = wArgs.state + validatorsOffset .minimal + 1 then 0x1b#8
  else if n = wArgs.config + churnLimitQuotientOffset then 1#8
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte .minimal n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte .minimal (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte .minimal n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte .minimal n) else (insertCode m base n).get? k) = _
    rw [insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n).get? k =
      if base ≤ k ∧ k < base + n then some 0#8 else m.get? k
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros]
    change ((insertZeros m base n).insert (base + n) 0#8)[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some 0#8 else (insertZeros m base n).get? k) = _
    rw [insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  (((insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80028000 configSize) 0x80030000 8).insert
      (wArgs.state + validatorsOffset .minimal) 0xe8#8).insert
      (wArgs.state + validatorsOffset .minimal + 1) 0x1b#8).insert
      (wArgs.config + churnLimitQuotientOffset) 1#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.config
  else if r = 12#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU where
  pc   := wBase
  regs := wRegFn
  mem  := wRefMem

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
    decide (Within wBase.toNat (fetchTextBytes .minimal) p ∨
            Within wArgs.state (beaconStateMinBytes .minimal) p ∨
            Within wArgs.config configSize p ∨
            Within wArgs.out 8 p)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => decide (Within wArgs.out 8 p)
  | _, _ => false

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  simp [h]

private theorem wInitMem_get (p : Addr) (hr : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wCanRead, decide_eq_true_eq] at hr
  have hwb : wBase.toNat = 0x80001000 := by decide
  have hsz : presetTextBytes .minimal = 86 := by decide
  have hfsz : fetchTextBytes .minimal = 88 := by decide
  have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
  have hcsz : configSize = 1928 := by decide
  unfold Within wArgs at hr
  rw [hwb, hfsz, hbsz, hcsz] at hr
  by_cases hq : p.toNat = wArgs.config + churnLimitQuotientOffset
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      simp only [wArgs, churnLimitQuotientOffset] at hq
      rw [hsz]; omega
    have hnotv0 : p.toNat ≠ wArgs.state + validatorsOffset .minimal := by
      simp only [wArgs, churnLimitQuotientOffset, validatorsOffset] at hq ⊢; omega
    have hnotv1 : p.toNat ≠ wArgs.state + validatorsOffset .minimal + 1 := by
      simp only [wArgs, churnLimitQuotientOffset, validatorsOffset] at hq ⊢; omega
    dsimp only [wRefMem, wInitMem]
    rw [Std.ExtHashMap.getElem?_insert]
    have hbeq : (wArgs.config + churnLimitQuotientOffset == p.toNat) = true := beq_iff_eq.mpr hq.symm
    rw [hbeq]
    simp only [↓reduceIte]
    rw [ite_eq_right hnotCode, ite_eq_right hnotv0, ite_eq_right hnotv1, ite_eq_left hq]
  · have hqf : (wArgs.config + churnLimitQuotientOffset == p.toNat) = false := beq_false_of_ne (Ne.symm hq)
    dsimp only [wInitMem]
    rw [Std.ExtHashMap.getElem?_insert, hqf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : p.toNat = wArgs.state + validatorsOffset .minimal + 1
    · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        simp only [wArgs, validatorsOffset] at hv1
        rw [hsz]; omega
      have hnotv0 : p.toNat ≠ wArgs.state + validatorsOffset .minimal := by omega
      dsimp only [wRefMem]
      rw [ite_eq_right hnotCode, ite_eq_right hnotv0, ite_eq_left hv1, Std.ExtHashMap.getElem?_insert]
      have hbeq : (wArgs.state + validatorsOffset .minimal + 1 == p.toNat) = true := beq_iff_eq.mpr hv1.symm
      rw [hbeq]; simp
    · have hv1f : (wArgs.state + validatorsOffset .minimal + 1 == p.toNat) = false := beq_false_of_ne (Ne.symm hv1)
      rw [Std.ExtHashMap.getElem?_insert, hv1f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hv0 : p.toNat = wArgs.state + validatorsOffset .minimal
      · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          simp only [wArgs, validatorsOffset] at hv0
          rw [hsz]; omega
        dsimp only [wRefMem]
        rw [ite_eq_right hnotCode, ite_eq_left hv0, Std.ExtHashMap.getElem?_insert]
        have hbeq : (wArgs.state + validatorsOffset .minimal == p.toNat) = true := beq_iff_eq.mpr hv0.symm
        rw [hbeq]; simp
      · have hv0f : (wArgs.state + validatorsOffset .minimal == p.toNat) = false := beq_false_of_ne (Ne.symm hv0)
        rw [Std.ExtHashMap.getElem?_insert, hv0f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
          (0x80001000 + presetTextBytes .minimal) 2)
          0x80020000 (beaconStateMinBytes .minimal)) 0x80028000 configSize) 0x80030000 8).get? p.toNat = some (wRefMem p)
        simp only [insertZeros_get, insertCode_get]
        dsimp only [wRefMem]
        rw [ite_eq_right hv0, ite_eq_right hv1, ite_eq_right hq]
        simp only [hsz, hbsz, hcsz] at hr ⊢
        rcases hr with hp | hp | hp | hp
        · by_cases hlt : p.toNat < 0x80001000 + 86
          · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
            have h2 : ¬(0x80028000 ≤ p.toNat ∧ p.toNat < 0x80028000 + 1928) := by omega
            have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8) := by omega
            have h4 : ¬(0x80001000 + 86 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86 + 2) := by omega
            have h5 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86 := ⟨hp.1, hlt⟩
            simp [h1, h2, h3, h4, h5]
          · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
            have h2 : ¬(0x80028000 ≤ p.toNat ∧ p.toNat < 0x80028000 + 1928) := by omega
            have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8) := by omega
            have h4 : 0x80001000 + 86 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86 + 2 := by omega
            have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86) := by omega
            simp [h1, h2, h3, h4, h5]
        · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
          have h2 : ¬(0x80028000 ≤ p.toNat ∧ p.toNat < 0x80028000 + 1928) := by omega
          have h3 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8 := hp
          have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86) := by omega
          simp [h1, h2, h3, h5]
        · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
          have h2 : 0x80028000 ≤ p.toNat ∧ p.toNat < 0x80028000 + 1928 := hp
          have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86) := by omega
          simp [h1, h2, h5]
        · have h1 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 := hp
          have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 86) := by omega
          simp [h1, h5]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCPU.pc wCPU.reg wInitMem

private theorem wSail_regs : RegistersAgree wSail wCPU :=
  scalarStateInit_regsAgree wCPU wInitMem

private theorem wSail_ram : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := fetchTextBytes .minimal
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := CodePlaced .minimal wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hvpart : validatorsPartOffset wRefMem wArgs = beaconStateMinBytes .minimal := by
    unfold validatorsPartOffset validatorsPartOffsetAt u64At readLE byteAt
    decide
  have hvcnt : validatorsCount wRefMem wArgs = 0 := by
    unfold validatorsCount validatorsCountAt u64At readLE byteAt
    decide
  have hquot : churnLimitQuotient wRefMem wArgs = 1 := by
    unfold churnLimitQuotient u64At readLE byteAt
    decide
  have hEnt : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide, ?_,
      by decide, by unfold Fits; decide, ?_, ?_, ?_⟩
    · rw [hvpart]; decide
    · rw [hvpart]; exact Nat.le_refl _
    · rw [hvpart, hvcnt]; unfold Fits; decide
    · rw [hquot]; decide
    · unfold Apart; dsimp only [wArgs, beaconStateMinBytes]; omega
    · rw [hvpart, hvcnt]; unfold Apart; dsimp only [wArgs, beaconStateMinBytes]; omega
    · unfold Apart; dsimp only [wArgs, configSize]; omega
  have hBoardW : wEnv.board := by
    refine ⟨wSail_board, fun q hq => ?_⟩
    simp only [wCanRead, decide_eq_true_eq] at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hft : fetchTextBytes .minimal = 88 := by decide
    have hbs : beaconStateMinBytes .minimal = 0x1be8 := by decide
    have hcs : configSize = 1928 := by decide
    unfold Within wArgs at hq
    dsimp only [wEnv] at hq
    rw [hwb, hft, hbs, hcs] at hq
    rcases hq with hq | hq | hq | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : CodePlaced .minimal wEnv.base wEnv.cpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : presetTextBytes .minimal = 86 := by decide
    have hi' : i < 86 := hsz ▸ hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 86 := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hsub : (wBase + BitVec.ofNat 64 i).toNat - 0x80001000 = i := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    dsimp only [wEnv, wCPU, wRefMem]
    rw [ite_eq_left ⟨hlo, hsz ▸ hhi⟩, hsub]
  have hImgReadW : ∀ q, Within wEnv.base.toNat (fetchTextBytes .minimal) q → wEnv.canRead q 1 = true := by
    intro q hq
    simp only [wEnv, wCanRead, decide_eq_true_eq]
    exact Or.inl hq
  have hv0 : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by decide
  have hImgW : HasImage wEnv ⟨none, .minimal, some .phase0, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨wEnv, wRefMem, wArgs, hEnt, ⟨⟨⟨_, hv0, hImgW⟩, ?_⟩, ⟨_, hv0, rfl, hImgW⟩⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, Lantern.Reference.GetValidatorChurnLimit.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs,
        Lantern.Reference.GetValidatorChurnLimit.argsList, addr]
  · intro x hx
    simp only [Lantern.Reference.GetValidatorChurnLimit.argsList,
      wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : fetchTextBytes .minimal = 88 := by decide
    simp only [wEnv] at hImg; rw [hwb, hsz] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes .minimal) p ∨
      Within (wArgs.state + validatorsPartOffset wRefMem wArgs) (validatorMemBytes * validatorsCount wRefMem wArgs) p ∨
      Within wArgs.config configSize p at hp
    rw [hvpart, hvcnt] at hp
    rcases hp with hp | hp | hp
    · exact Or.inr (Or.inl hp)
    · unfold Within at hp; omega
    · exact Or.inr (Or.inr (Or.inl hp))
  · intro p hp
    change Within wArgs.out 8 p at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, decide_eq_true_eq]; exact Or.inr (Or.inr (Or.inr hp))
    · simp only [wEnv, wCanWrite, decide_eq_true_eq]; exact hp

end Witness

end Lantern.RISCV64.lantern_get_validator_churn_limit
