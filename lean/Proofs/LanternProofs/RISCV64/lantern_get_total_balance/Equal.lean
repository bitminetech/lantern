import LanternReference.GetTotalBalance
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_total_balanceImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_get_total_balance`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetTotalBalance.spec` (backed by
`EthLib.Consensus.Accessors.getTotalBalance`) across `.mainnet` and `.minimal`
presets and all 8 forks (`phase0`..`gloas`) on RISC-V (`linux` and `macos`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_total_balance

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_total_balance
open Lantern.Reference
open Lantern.Reference.GetTotalBalance
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetTotalBalance.spec
abbrev argsList := Lantern.Reference.GetTotalBalance.argsList

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 82
  | .minimal => 78

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

private theorem presetTextBytes_eq :
    presetTextBytes .mainnet = bytes0.size ∧ presetTextBytes .minimal = bytes1.size :=
  ⟨rfl, rfl⟩

/-- Linked byte at offset `i`, resolving internal branch/jump relocations in-place. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    match p with
    | .mainnet => bytes0[i]?.getD 0
    | .minimal => bytes1[i]?.getD 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x26 then 0x99
      else if i = 0x27 then 0xcb
      else if i = 0x3a then 0xf5
      else if i = 0x3b then 0xb7
      else if i = 0x44 then 0x63
      else if i = 0x45 then 0x63
      else raw
    | .minimal =>
      if i = 0x22 then 0x99
      else if i = 0x23 then 0xcb
      else if i = 0x36 then 0xf5
      else if i = 0x37 then 0xb7
      else if i = 0x40 then 0x63
      else if i = 0x41 then 0x63
      else raw
  BitVec.ofNat 8 patched.toNat

private theorem relocs_check :
    relocations0 = [
      ⟨0x26, ".local+0x3c", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x3a, ".local+0x26", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x44, ".local+0x4a", "R_RISCV_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0x22, ".local+0x38", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x36, ".local+0x22", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x40, ".local+0x46", "R_RISCV_BRANCH"⟩
    ] ∧
    bytes0.size = 82 ∧ bytes1.size = 78 :=
  ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private def pre2Off : Preset → Nat
  | .mainnet => 0x1c
  | .minimal => 0x18

private def loopOff (p : Preset) : Nat := pre2Off p + 10
private def tailOff (p : Preset) : Nat := loopOff p + 22

/-! ### Exact Byte Checks -/

private theorem mw_00 : lWord .mainnet 0x00 = 0x000808b7#32 := by decide
private theorem mw_04 : lWord .mainnet 0x04 = 0x13088893#32 := by decide
private theorem mh_08 : lHalf .mainnet 0x08 = 0x98aa#16     := by decide
private theorem mw_0a : lWord .mainnet 0x0a = 0x0008b703#32 := by decide
private theorem mw_0e : lWord .mainnet 0x0e = 0x000808b7#32 := by decide
private theorem mw_12 : lWord .mainnet 0x12 = 0x12888893#32 := by decide
private theorem mh_16 : lHalf .mainnet 0x16 = 0x98aa#16     := by decide
private theorem mw_18 : lWord .mainnet 0x18 = 0x0008b683#32 := by decide

private theorem nh_00 : lHalf .minimal 0x00 = 0x6885#16     := by decide
private theorem nw_02 : lWord .minimal 0x02 = 0x13088893#32 := by decide
private theorem nh_06 : lHalf .minimal 0x06 = 0x98aa#16     := by decide
private theorem nw_08 : lWord .minimal 0x08 = 0x0008b703#32 := by decide
private theorem nh_0c : lHalf .minimal 0x0c = 0x6885#16     := by decide
private theorem nw_0e : lWord .minimal 0x0e = 0x12888893#32 := by decide
private theorem nh_12 : lHalf .minimal 0x12 = 0x98aa#16     := by decide
private theorem nw_14 : lWord .minimal 0x14 = 0x0008b683#32 := by decide

private theorem ch_pre2_0 (p : Preset) : lHalf p (pre2Off p) = 0x96aa#16          := by cases p <;> decide
private theorem ch_pre2_2 (p : Preset) : lHalf p (pre2Off p + 2) = 0x699c#16      := by cases p <;> decide
private theorem cw_pre2_4 (p : Preset) : lWord p (pre2Off p + 4) = 0x01858813#32  := by cases p <;> decide
private theorem ch_pre2_8 (p : Preset) : lHalf p (pre2Off p + 8) = 0x4281#16      := by cases p <;> decide

private theorem ch_lp_00 (p : Preset) : lHalf p (loopOff p) = 0xcb99#16           := by cases p <;> decide
private theorem cw_lp_02 (p : Preset) : lWord p (loopOff p + 2) = 0x00083303#32   := by cases p <;> decide
private theorem ch_lp_06 (p : Preset) : lHalf p (loopOff p + 6) = 0x0821#16       := by cases p <;> decide
private theorem ch_lp_08 (p : Preset) : lHalf p (loopOff p + 8) = 0x031e#16       := by cases p <;> decide
private theorem ch_lp_0a (p : Preset) : lHalf p (loopOff p + 10) = 0x9336#16      := by cases p <;> decide
private theorem cw_lp_0c (p : Preset) : lWord p (loopOff p + 12) = 0x05033303#32  := by cases p <;> decide
private theorem ch_lp_10 (p : Preset) : lHalf p (loopOff p + 16) = 0x929a#16      := by cases p <;> decide
private theorem ch_lp_12 (p : Preset) : lHalf p (loopOff p + 18) = 0x17fd#16      := by cases p <;> decide
private theorem ch_lp_14 (p : Preset) : lHalf p (loopOff p + 20) = 0xb7f5#16      := by cases p <;> decide

private theorem cw_tl_00 (p : Preset) : lWord p (tailOff p) = 0x3b9ad337#32       := by cases p <;> decide
private theorem cw_tl_04 (p : Preset) : lWord p (tailOff p + 4) = 0xa0030313#32   := by cases p <;> decide
private theorem cw_tl_08 (p : Preset) : lWord p (tailOff p + 8) = 0x00536363#32   := by cases p <;> decide
private theorem ch_tl_0c (p : Preset) : lHalf p (tailOff p + 12) = 0x829a#16      := by cases p <;> decide
private theorem cw_tl_0e (p : Preset) : lWord p (tailOff p + 14) = 0x00563023#32  := by cases p <;> decide
private theorem ch_tl_12 (p : Preset) : lHalf p (tailOff p + 18) = 0x4501#16      := by cases p <;> decide
private theorem ch_tl_14 (p : Preset) : lHalf p (tailOff p + 20) = 0x8082#16      := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iLui80   : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev iClui1   : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi17  (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd14    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev iLd13    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))
private abbrev iCadd13  : instruction := .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 10#5))
private abbrev iCld15   : instruction := .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 7#3))
private abbrev iAddi16  : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 11#5, .Regidx 16#5, .ADDI))
private abbrev iCli5    : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))

private abbrev iBeqz    : instruction := .Make_instruction_C (.C_BEQZ (11#8, .Cregidx 7#3))
private abbrev iLdIdx   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, .Regidx 6#5, false, 8))
private abbrev iCaddi16 : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 16#5))
private abbrev iCslli7  : instruction := .Make_instruction_C (.C_SLLI (7#6, .Regidx 6#5))
private abbrev iCadd6   : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 13#5))
private abbrev iLdBal   : instruction := .Make_instruction_L (.LOAD (0x050#12, .Regidx 6#5, .Regidx 6#5, false, 8))
private abbrev iCadd5   : instruction := .Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 6#5))
private abbrev iCaddi15 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev iCj      : instruction := .Make_instruction_C (.C_J (0x7f6#11))

private abbrev iLuiMin  : instruction := .Make_instruction_U (.UTYPE (0x3b9ad#20, .Regidx 6#5, .LUI))
private abbrev iAddiMin : instruction := .Make_instruction_I (.ITYPE (0xa00#12, .Regidx 6#5, .Regidx 6#5, .ADDI))
private abbrev iBltu    : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
private abbrev iCmv     : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5))
private abbrev iSd      : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev iCli10   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet     : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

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
private theorem dec_ld14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok iLd14 m := by
  unfold ext_decode encdec_backwards iLd14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b683#32).run m = .ok iLd13 m := by
  unfold ext_decode encdec_backwards iLd13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96aa#16).run m = .ok iCadd13 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cld15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x699c#16).run m = .ok iCld15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCld15
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01858813#32).run m = .ok iAddi16 m := by
  unfold ext_decode encdec_backwards iAddi16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4281#16).run m = .ok iCli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_beqz (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcb99#16).run m = .ok iBeqz m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqz
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldIdx (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00083303#32).run m = .ok iLdIdx m := by
  unfold ext_decode encdec_backwards iLdIdx
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0821#16).run m = .ok iCaddi16 m := by
  have hne : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cslli7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x031e#16).run m = .ok iCslli7 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCslli7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cadd6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9336#16).run m = .ok iCadd6 m := by
  have hne : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldBal (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05033303#32).run m = .ok iLdBal m := by
  unfold ext_decode encdec_backwards iLdBal
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x929a#16).run m = .ok iCadd5 m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddi15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok iCaddi15 m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7f5#16).run m = .ok iCj m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCj
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_luiMin (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3b9ad337#32).run m = .ok iLuiMin m := by
  unfold ext_decode encdec_backwards iLuiMin
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addiMin (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xa0030313#32).run m = .ok iAddiMin m := by
  unfold ext_decode encdec_backwards iAddiMin
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536363#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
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
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      [{ write := false, address := s.reg 11#5 + 16#64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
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
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5 + 16#64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (11#8, .Cregidx 7#3)) =>
      { s with pc := if s.reg 15#5 = 0#64
          then s.pc + 22#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_SLLI (7#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 7)
  | .Make_instruction_C (.C_J (0x7f6#11)) =>
      { s with pc := s.pc + (-20#64 : Addr) }
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 5#5, .Regidx 6#5, .BLTU)) =>
      { s with pc := if (s.reg 6#5).toNat < (s.reg 5#5).toNat
          then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_lui80 (s : CPU) : cpuStep s iLui80 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_clui1 (s : CPU) : cpuStep s iClui1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_addi17 (s : CPU) (imm12 : BitVec 12) :
    cpuStep s (iAddi17 imm12) = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64) := rfl
private theorem cpuStep_cadd17 (s : CPU) :
    cpuStep s iCadd17 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_ld14 (s : CPU) :
    cpuStep s iLd14 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ld13 (s : CPU) :
    cpuStep s iLd13 = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_cadd13 (s : CPU) :
    cpuStep s iCadd13 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 10#5) := rfl
private theorem cpuStep_cld15 (s : CPU) :
    cpuStep s iCld15 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5 + 16#64)) := rfl
private theorem cpuStep_addi16 (s : CPU) :
    cpuStep s iAddi16 = cpuPut (cpuAdvance s 4) 16#5 (s.reg 11#5 + 0x18#64) := rfl
private theorem cpuStep_cli5 (s : CPU) :
    cpuStep s iCli5 = cpuPut (cpuAdvance s 2) 5#5 0#64 := rfl
private theorem cpuStep_beqz (s : CPU) :
    cpuStep s iBeqz = { s with pc := if s.reg 15#5 = 0#64 then s.pc + 22#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_ldIdx (s : CPU) :
    cpuStep s iLdIdx = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 16#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_caddi16 (s : CPU) :
    cpuStep s iCaddi16 = cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + 8#64) := rfl
private theorem cpuStep_cslli7 (s : CPU) :
    cpuStep s iCslli7 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 7) := rfl
private theorem cpuStep_cadd6 (s : CPU) :
    cpuStep s iCadd6 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + s.reg 13#5) := rfl
private theorem cpuStep_ldBal (s : CPU) :
    cpuStep s iLdBal = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 6#5 + 0x50#64)) := rfl
private theorem cpuStep_cadd5 (s : CPU) :
    cpuStep s iCadd5 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 + s.reg 6#5) := rfl
private theorem cpuStep_caddi15 (s : CPU) :
    cpuStep s iCaddi15 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + (-1#64 : Addr)) := rfl
private theorem cpuStep_cj (s : CPU) :
    cpuStep s iCj = { s with pc := s.pc + (-20#64 : Addr) } := rfl
private theorem cpuStep_luiMin (s : CPU) :
    cpuStep s iLuiMin = cpuPut (cpuAdvance s 4) 6#5 0x3b9ad000#64 := rfl
private theorem cpuStep_addiMin (s : CPU) :
    cpuStep s iAddiMin = cpuPut (cpuAdvance s 4) 6#5 (s.reg 6#5 + (-0x600#64 : Addr)) := rfl
private theorem cpuStep_bltu (s : CPU) :
    cpuStep s iBltu = { s with pc := if (s.reg 6#5).toNat < (s.reg 5#5).toNat
      then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cmv (s : CPU) :
    cpuStep s iCmv = cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5) := rfl
private theorem cpuStep_sd (s : CPU) :
    cpuStep s iSd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) } := rfl
private theorem cpuStep_cli10 (s : CPU) :
    cpuStep s iCli10 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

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

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  20 + 9 * indicesCount m a

/-! ## Address, Memory, Alignment, and Filter Helpers -/

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧
    BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧
    BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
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

private theorem signExtend_idem_le {w1 w2 w3 : Nat} (h12 : w1 ≤ w2) (hpos : 0 < w1) (x : BitVec w1) :
    (x.signExtend w2).signExtend w3 = x.signExtend w3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hi2 : i < w2
  · simp only [hi2, ↓reduceIte]
    by_cases hi1 : i < w1
    · simp [hi1]
    · simp [hi1]
  · simp only [hi2, ↓reduceIte]
    have hnot1 : ¬(i < w1) := by omega
    simp only [hnot1, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hsub : w2 - 1 < w2 := by omega
    by_cases hlt : w2 - 1 < w1
    · have hw : w2 - 1 = w1 - 1 := by omega
      rw [hw]
      simp [show w1 - 1 < w2 by omega, show w1 - 1 < w1 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [hsub, hlt]

private theorem append0_signExtend_even {w : Nat} (imm : BitVec w) :
    ((imm +++ 0#1).signExtend 64).toNat % 2 = 0 := by
  have h0 : ((imm +++ 0#1).signExtend 64).getLsbD 0 = false := by
    rw [BitVec.getLsbD_signExtend]
    have hgt : 0 < w + 1 := Nat.succ_pos w
    have happ : (imm +++ 0#1)[0] = false := by
      change (imm ++ 0#1)[0] = false
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_append]
      simp
    simp [hgt, happ]
  change ((imm +++ 0#1).signExtend 64).toNat.testBit 0 = false at h0
  rw [Nat.testBit_zero] at h0
  simp_all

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
  have had1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have had2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have had3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had1, had2, had3, h0, h1, h2, h3]
  rfl

private theorem code_canReadSpan {canRead : Addr → Nat → Bool} {base : Addr} {textBytes : Nat}
    (him : ∀ q, Within base.toNat textBytes q → canRead q 1 = true)
    (hwin : RAMWindow base textBytes) {off n : Nat} (hle : off + n ≤ textBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  unfold Within
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hj64 : j < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hsumj : base.toNat + off + j < 2 ^ 64 := by omega
  have hadd : ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  rw [hadd]
  omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (hev : off % 2 = 0)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, hnat]
  have hm : (base.toNat + off) % 4 ≠ 0 := by omega
  exact decide_eq_false (by omega)

private theorem pc_step (base : Addr) (off k : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem codePlaced_store64 {p : Preset} {e : Env} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced p e.base m)
    (dst : Nat) (v : BitVec 64)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes p) q → ¬Within dst 8 q)
    (hfit : Fits dst 8) :
    CodePlaced p e.base (store64Mem m (addr dst) v) := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  have hno := hpl.1.noWrap
  have hle := presetText_le_fetchText p
  have hwin : Within e.base.toNat (fetchTextBytes p) (e.base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
    omega
  rw [store64Mem_outside m dst v hfit _ (hApart _ hwin)]
  exact hpl.2.2 i hi

private theorem exists_within_lt_8 (a : Nat) (hfit : Fits a 8) (p : Addr) (hp : Within a 8 p) :
    ∃ j < 8, p = addr a + BitVec.ofNat 64 j := by
  unfold Fits at hfit
  unfold Within at hp
  refine ⟨p.toNat - a, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [addr_add_nat a (p.toNat - a) (by omega)]
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a + (p.toNat - a) < 2 ^ 64)]
  omega

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

private theorem fits_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) :
    Fits (a.state + off) 8 := by
  unfold Fits at hfit ⊢; omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub (base := a.state) (off := off) (j := j) (len := beaconStateMinBytes a.preset)
    hfit hoff hj

private theorem fits_indices_count (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a)) :
    Fits (a.indices + indexListCountOffset) 8 := by
  unfold Fits at hfit ⊢; unfold indexListCountOffset indexListFixedOffset at *; omega

private theorem within_indices_count (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    (j : Nat) (hj : j < 8) :
    Within a.indices (indexListFixedOffset + 8 * indicesCount m a)
      (addr (a.indices + indexListCountOffset) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub (base := a.indices) (off := indexListCountOffset) (j := j)
    (len := indexListFixedOffset + 8 * indicesCount m a) hfit
    (by unfold indexListCountOffset indexListFixedOffset; omega) hj

private theorem fits_index_at (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    {idx : Nat} (hidx : idx < indicesCount m a) :
    Fits (indexAddr a idx) 8 := by
  unfold Fits at hfit ⊢; unfold indexAddr; omega

private theorem within_index_at (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    {idx : Nat} (hidx : idx < indicesCount m a) (j : Nat) (hj : j < 8) :
    Within a.indices (indexListFixedOffset + 8 * indicesCount m a)
      (addr (indexAddr a idx) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold indexAddr
  rw [Nat.add_assoc]
  exact addr_within_sub (base := a.indices) (off := indexListFixedOffset + 8 * idx) (j := j)
    (len := indexListFixedOffset + 8 * indicesCount m a) hfit (by omega) hj

private theorem fits_validator_bal (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a) :
    Fits (validatorAddr m a k + validatorEffectiveBalanceOffset) 8 := by
  unfold Fits at hfit ⊢
  unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes validatorEffectiveBalanceOffset at *
  have hmul : 128 * (k + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hk
  rw [Nat.mul_succ] at hmul
  omega

private theorem within_validator_bal (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a k + validatorEffectiveBalanceOffset) + BitVec.ofNat 64 j) := by
  have hmul : validatorMemBytes * k + validatorEffectiveBalanceOffset + 8 ≤
      validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (k + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left validatorMemBytes hk
    rw [Nat.mul_succ] at this
    unfold validatorMemBytes validatorEffectiveBalanceOffset at *; omega
  unfold Fits at hfit
  unfold validatorAddr validatorAddrAt validatorsPartOffset
  rw [show a.state + validatorsPartOffsetAt a.preset m a.state + validatorMemBytes * k +
      validatorEffectiveBalanceOffset =
      (a.state + validatorsPartOffsetAt a.preset m a.state) +
        (validatorMemBytes * k + validatorEffectiveBalanceOffset) from by omega]
  exact addr_within_sub
    (base := a.state + validatorsPartOffsetAt a.preset m a.state)
    (off := validatorMemBytes * k + validatorEffectiveBalanceOffset)
    (j := j) (len := validatorMemBytes * validatorsCount m a) hfit hmul hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.out = a.out + 0 from (Nat.add_zero a.out).symm]
  exact addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr b + BitVec.ofNat 64 j) = m₂ (addr b + BitVec.ofNat 64 j)) :
    u64At m₁ b = u64At m₂ b := by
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
          simp only [addr, Lantern.Reference.addr]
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
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

/-! ## Generic Step Lemmas -/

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
    hpc ▸ hpl.1.offset (by omega),
    fun _ => hpc ▸ hpl.1.offset hfetch4,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 hfetch4⟩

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
  have hleF := presetText_le_fetchText p
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by omega)⟩

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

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
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes .minimal) (hev : off % 2 = 0)
    (hw : lHalf .minimal off = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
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
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, himm] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) iClui1 (dec_clui1 m hboard) hret, hb', hag'⟩

private theorem step_i_addi {canRead : Addr → Nat → Bool}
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

private theorem step_cld15 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x699c#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 11#5 + 16#64) 8)
    (hal : (s.reg 11#5 + 16#64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 11#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCld15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCld15) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x699c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 11#5, .Regidx 15#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCld15).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have himm16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 11#5 + 16#64))) := by
    have he := execute_LOAD8_RAM next s 11#5 15#5 16#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (himm16 ▸ hwin) (himm16 ▸ hal) (himm16 ▸ hspan)
    simpa [exp, himm16] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCld15 exp 15#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x699c#16 hread2 (by decide) iCld15 (dec_cld15 m hboard) hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm12 : BitVec 12 := imm.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, zreg, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [ins, exp, imm12]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = imm.signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) imm
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 0#5 rd .ADDI
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he
    rw [hz, BitVec.zero_add, himm] at he
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADDI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADDI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm12 : BitVec 12 := imm.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [ins, exp, imm12]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = imm.signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) imm
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 rd rd .ADDI
    rw [himm] at he
    simpa [exp] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (s.reg rd + imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_cslli7 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x031e#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCslli7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCslli7) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x031e#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (7#6, .Regidx 6#5, .Regidx 6#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCslli7).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (s.reg 6#5 <<< 7)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 7#6 6#5 6#5 .SLLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCslli7 exp 6#5 (s.reg 6#5 <<< 7) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x031e#16 hread2 (by decide) iCslli7 (dec_cslli7 m hboard) hret, hb', hag'⟩

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xcb99#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBeqz) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBeqz) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xcb99#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm9 : BitVec 9 := (11#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 15#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBeqz).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBeqz, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 22#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 = 0#64) then setNextPC next (s.pc + 22#64) else next) := by
    have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 15#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 15#5 = 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 iBeqz exp (decide (s.reg 15#5 = 0#64)) (s.pc + 22#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 15#5 = 0#64) = true then s.pc + 22#64 else pc' } = cpuStep s iBeqz := by
    rw [cpuStep_beqz]
    by_cases hc : s.reg 15#5 = 0#64 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xcb99#16 hread2 (by decide) iBeqz (dec_beqz m hboard) hret, hb', hag'⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xb7f5#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCj) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCj) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7f5#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f6#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCj).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-20#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCj exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7f5#16 hread2 (by decide) iCj (dec_cj m hboard) hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 6 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00536363#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc (by omega) hev
  have hread4 : readValue s.mem s.pc 4 = 0x00536363#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (6#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [himm, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hno := hpl.1.noWrap
    have hle := presetText_le_fetchText p
    have hlt : presetTextBytes p < fetchTextBytes p := by cases p <;> decide
    have hsz : presetTextBytes p ≤ 82 := by cases p <;> decide
    have hft : off + 6 < 2 ^ 64 := by omega
    have hsum : base.toNat + (off + 6) < 2 ^ 64 := by omega
    have hnat : (base + BitVec.ofNat 64 (off + 6)).toNat = base.toNat + (off + 6) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hft, Nat.mod_eq_of_lt hsum]
    have hev0 : (base + BitVec.ofNat 64 (off + 6))[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
      have h4 := hpl.2.1
      exact decide_eq_false (by omega)
    simp [Sail.BitVec.access, hev0]
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 6#13 5#5 6#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported iBltu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC next (s.pc + 6#64)
        else next) := by
    simpa [iBltu, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltu (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat))
      (s.pc + 6#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true
        then s.pc + 6#64 else pc' } = cpuStep s iBltu := by
    rw [cpuStep_bltu]
    by_cases hcmp : (s.reg 6#5).toNat < (s.reg 5#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00536363#32 hread4 hnrvc' iBltu (dec_bltu m hboard) hret, hb', hag'⟩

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
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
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

/-! ## Access Trace and Functional Evaluation -/

def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List DataAccess
  | 0 => []
  | rem + 1 =>
      [{ write := false, address := addr (indexAddr a idx), bytes := 8 },
       { write := false,
         address := addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset),
         bytes := 8 }] ++ loopAccesses m a (idx + 1) rem

def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
   { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 },
   { write := false, address := addr (a.indices + indexListCountOffset), bytes := 8 }] ++
  loopAccesses m a 0 (indicesCount m a) ++
  [{ write := true, address := addr a.out, bytes := 8 }]

def loopSteps (rem : Nat) : Nat :=
  1 + 9 * rem

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, h => by simp [loopAccesses] at h
  | rem + 1, idx, acc, h => by
    simp only [loopAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | h'
    · rfl
    · rfl
    · exact loopAccesses_writes_empty m a rem (idx + 1) acc h'

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args)
    (hbounds : ∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a)) :
    ∀ rem idx, idx + rem ≤ indicesCount m a →
      ∀ acc ∈ loopAccesses m a idx rem, ∀ p ∈ acc.addresses,
        Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
        Within a.indices (indexListFixedOffset + 8 * indicesCount m a) p
  | 0, _, _, acc, h, _, _ => by simp [loopAccesses] at h
  | rem + 1, idx, hle, acc, h, p, hp => by
    simp only [loopAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | h'
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (within_index_at m a hfit_ind (by omega) j hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inl (within_validator_bal m a hfit_part (hbounds idx (by omega)) j hj)
    · exact loopAccesses_reads_subset m a hbounds hfit_part hfit_ind rem (idx + 1) (by omega) acc h' p hp

private theorem val_bal_addr_eq (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hbounds : ∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a)
    {idx : Nat} (hidx : idx < indicesCount m a) :
    (BitVec.ofNat 64 (indexAt m a idx) <<< 7) + addr (a.state + validatorsPartOffset m a) + 0x50#64 =
      addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) := by
  have hk : indexAt m a idx < validatorsCount m a := hbounds idx hidx
  have hvi_lt := SailData.Mem.u64At_lt m (indexAddr a idx)
  change indexAt m a idx < 2 ^ 64 at hvi_lt
  have hfit_bal := fits_validator_bal m a hfit_part hk
  unfold Fits at hfit_bal hfit_part
  unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes validatorEffectiveBalanceOffset at *
  have hshl : (BitVec.ofNat 64 (indexAt m a idx) <<< 7).toNat = 128 * indexAt m a idx := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvi_lt, Nat.shiftLeft_eq]
    have hmul : indexAt m a idx * 2 ^ 7 = 128 * indexAt m a idx := by omega
    rw [hmul]
    exact Nat.mod_eq_of_lt (by
      have hle : 128 * (indexAt m a idx + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hk
      rw [Nat.mul_succ] at hle; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, hshl]
  have hpart_lt : a.state + validatorsPartOffsetAt a.preset m a.state < 2 ^ 64 := by omega
  have haddr_part : (addr (a.state + validatorsPartOffsetAt a.preset m a.state)).toNat =
      a.state + validatorsPartOffsetAt a.preset m a.state := by
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpart_lt]
  have h50 : (0x50#64 : Addr).toNat = 80 := by decide
  rw [haddr_part, h50]
  have hsum1 : 128 * indexAt m a idx + (a.state + validatorsPartOffsetAt a.preset m a.state) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_of_lt (by omega)]
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a.state + validatorsPartOffsetAt a.preset m a.state + 128 * indexAt m a idx + 80 < 2 ^ 64)]
  omega

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hwin_out : RAMWindow (addr a.out) 8)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (mT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard mT) (hagT : StateAgrees e.canRead mT sT)
    (hplT : CodePlaced a.preset e.base sT.mem)
    (hmemT : ∀ p, sT.mem p = m p)
    (hpcT : sT.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hs_ra : sT.reg 1#5 = e.cpu.reg 1#5)
    (hs_t0 : sT.reg 5#5 = BitVec.ofNat 64 (sumBalances m a))
    (hs_a2 : sT.reg 12#5 = addr a.out)
    (hs_pres : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      SailWalk e.canRead mT sT mf sf evs ∧
      (evs.flatMap Event.accesses) = [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evs.length = (if effectiveBalanceIncrement < sumBalances m a then 6 else 7) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (sf.reg 10#5).toNat = Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p) := by
  have hnoOv : sumBalances m a < 2 ^ 64 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hout_al : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.2.2.1
  -- 0: lui t1, 0x3b9ad (tailOff p)
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_lui a.preset mT sT e.base (tailOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x3b9ad337#32 (cw_tl_00 a.preset) (by cases a.preset <;> decide)
      0x3b9ad#20 6#5 (dec_luiMin mT hbT) hbT hagT hplT him hpcT
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sT iLuiMin := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance sT 4) 6#5 0x3b9ad000#64 := by rw [hs1]; exact cpuStep_luiMin sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs1_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> simp only [hpcT, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = sT.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplT
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs_ra]
  have hs1_5 : s1.reg 5#5 = BitVec.ofNat 64 (sumBalances m a) := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs_t0]
  have hs1_6 : s1.reg 6#5 = 0x3b9ad000#64 := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide)]
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs_a2]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs_pres r hr
  -- 1: addi t1, t1, -0x600 (tailOff p + 4)
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_i_addi a.preset m1 s1 e.base (tailOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0xa0030313#32 (cw_tl_04 a.preset) (by cases a.preset <;> decide)
      0xa00#12 6#5 6#5 (dec_addiMin m1 hb1) hb1 hag1 hs1_pl him hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iAddiMin := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5 (s1.reg 6#5 + (-0x600#64 : Addr)) := by
    rw [hs2]; exact cpuStep_addiMin s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hs2_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> simp only [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 (sumBalances m a) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_5]
  have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 effectiveBalanceIncrement := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_6]; decide
  have hs2_12 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
  -- 2: bltu t1, t0, +6 (tailOff p + 8)
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_bltu a.preset m2 s2 e.base (tailOff a.preset + 8) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_tl_08 a.preset) (by cases a.preset <;> decide)
      hb2 hag2 hs2_pl him hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iBltu := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = { s2 with pc := if (s2.reg 6#5).toNat < (s2.reg 5#5).toNat
      then s2.pc + 6#64 else (cpuAdvance s2 4).pc } := by rw [hs3]; exact cpuStep_bltu s2
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
  have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_mem, hs1_mem]; exact hmemT p
  have hs3_regs : s3.regs = s2.regs := by rw [hs3_cpu]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by simp only [CPU.reg, hs3_regs]
  have hlt_inc : effectiveBalanceIncrement < 2 ^ 64 := by unfold effectiveBalanceIncrement; decide
  have hcmp_eq : ((s2.reg 6#5).toNat < (s2.reg 5#5).toNat) ↔ (effectiveBalanceIncrement < sumBalances m a) := by
    rw [hs2_6, hs2_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt_inc, Nat.mod_eq_of_lt hnoOv]
  -- Helper tail continuation from tailOff p + 14 (`sd`, `c.li a0, 0`, `c.jr ra`)
  let finishFromStore : ∀ (mS : SailMachine) (sS : CPU),
      ScalarBoard mS → StateAgrees e.canRead mS sS → CodePlaced a.preset e.base sS.mem →
      (∀ p, sS.mem p = m p) → sS.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 14) →
      sS.reg 1#5 = e.cpu.reg 1#5 → sS.reg 5#5 = BitVec.ofNat 64 (expectedTotalBalance m a) →
      sS.reg 12#5 = addr a.out →
      (∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
        SailWalk e.canRead mS sS mf sf evs ∧
        (evs.flatMap Event.accesses) = [{ write := true, address := addr a.out, bytes := 8 }] ∧
        evs.length = 3 ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        sf.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (sf.reg 10#5).toNat = Status.OK ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p) := by
    intro mS sS hbS hagS hplS hmemS hpcS hraS ht0S ha2S hpresS
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_sd a.preset mS sS e.base a (tailOff a.preset + 14) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (cw_tl_0e a.preset) (by cases a.preset <;> decide)
        hbS hagS hplS him hpcS ha2S hfit_out hout_al hwin_out
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep sS iSd := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = { cpuAdvance sS 4 with mem := store64Mem sS.mem (sS.reg 12#5) (sS.reg 5#5) } := by
      rw [hs4]; exact cpuStep_sd sS
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
      rw [hs4_cpu]; simp only [cpuAdvance]; rw [hpcS, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_regs : s4.regs = sS.regs := by rw [hs4_cpu]; rfl
    have hs4_reg (r : Reg) : s4.reg r = sS.reg r := by simp only [CPU.reg, hs4_regs]
    have hs4_mem (p : Addr) : s4.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p := by
      rw [hs4_cpu, ha2S, ht0S]; dsimp only
      by_cases hw : Within a.out 8 p
      · rcases exists_within_lt_8 a.out hfit_out p hw with ⟨j, hj, rfl⟩
        rw [show addr a.out + BitVec.ofNat 64 j = addr (a.out + j) from by simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]]
        rw [store64Mem_byte sS.mem a.out _ hfit_out j hj, store64Mem_byte m a.out _ hfit_out j hj]
      · rw [store64Mem_outside sS.mem a.out _ hfit_out p hw, store64Mem_outside m a.out _ hfit_out p hw, hmemS p]
    have hs4_pl : CodePlaced a.preset e.base s4.mem := by
      rw [hs4_cpu, ha2S]
      exact codePlaced_store64 hplS a.out _ hApart hfit_out
    -- c.li a0, 0 (tailOff p + 18)
    obtain ⟨m5, hstep5, hb5, hag5⟩ :=
      step_c_li a.preset m4 s4 e.base (tailOff a.preset + 18) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x4501#16 (ch_tl_12 a.preset) (by decide)
        0#6 10#5 (dec_cli10 m4 hb4) hb4 hag4 hs4_pl him hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCli10 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 10#5 0#64 := by rw [hs5]; exact cpuStep_cli10 s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
      rw [hs5_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> simp only [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
    have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_reg, hraS]
    have hs5_10 : s5.reg 10#5 = 0#64 := by
      rw [hs5_cpu, cpuPut_reg_eq _ (by decide)]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_reg]
      exact hpresS 2 (by simp [lp64dPreservedRegs])
    have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg, hs4_reg]; exact hpresS r hr
    -- c.jr ra (tailOff p + 20)
    have hs5_ra_mod : (s5.reg 1#5).toNat % 2 = 0 := hs5_ra ▸ hra_mod
    obtain ⟨m6, hstep6, hb6, hag6⟩ :=
      step_ret a.preset m5 s5 e.base (tailOff a.preset + 20) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_tl_14 a.preset) hb5 hag5 hs5_pl him hs5_pc hs5_ra_mod
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iRet := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_cpu : s6 = { s5 with pc := s5.reg 1#5 &&& ~~~(1 : Addr) } := by rw [hs6]; exact cpuStep_ret s5
    have hs6_pc : s6.pc = e.cpu.reg 1#5 := by
      rw [hs6_cpu, hs5_ra, mask1_eq_of_even _ hra_mod]
    have hs6_regs : s6.regs = s5.regs := by rw [hs6_cpu]
    have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by simp only [CPU.reg, hs6_regs]
    have hs6_mem (p : Addr) : s6.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p := by
      rw [hs6_cpu]; exact hs5_mem ▸ hs4_mem p
    refine ⟨m6, s6,
      [⟨sS.pc, sS.reg 2#5, dataAccessesAt sS iSd, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCli10, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iRet, none⟩],
      .step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.last rfl hstep6 hs6 hag6)),
      ?_, rfl, ?_, ?_, hs6_pc, fun r hr => (hs6_reg _).trans (hs5_pres r hr), ?_, hs6_mem⟩
    · simp [dataAccessesAt, ha2S]
    · simp [Contract.calls]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · exact hpresS 2 (by simp [lp64dPreservedRegs])
      · rw [hs4_reg]; exact hpresS 2 (by simp [lp64dPreservedRegs])
      · exact hs5_sp
    · rw [hs6_reg, hs5_10]; simp [Status.OK]
  by_cases hgt : effectiveBalanceIncrement < sumBalances m a
  · -- Branch taken: jump directly to tailOff p + 14
    have hcondT : (s2.reg 6#5).toNat < (s2.reg 5#5).toNat := hcmp_eq.mpr hgt
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 14) := by
      simp only [hs3_cpu, hcondT, ite_true, hs2_pc, pc_step]
    have hexp_eq : expectedTotalBalance m a = sumBalances m a := by
      unfold expectedTotalBalance; omega
    obtain ⟨mf, sf, evs_s, hw_s, hacc_s, hlen_s, hcalls_s, hsp_s, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      finishFromStore m3 s3 hb3 hag3 hs3_pl hs3_memM hs3_pc
        ((hs3_reg _).trans hs2_ra) (by rw [hs3_reg, hs2_5, hexp_eq])
        ((hs3_reg _).trans hs2_12) (fun r hr => (hs3_reg _).trans (hs2_pres r hr))
    refine ⟨mf, sf,
      ⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iLuiMin, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iAddiMin, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBltu, none⟩ :: evs_s,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 hw_s)),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp [dataAccessesAt, hacc_s]
    · simp [hlen_s, hgt]
    · simp [Contract.calls] at hcalls_s ⊢; exact hcalls_s
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev'
      · exact hs_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs1_sp
      · exact hs2_sp
      · exact hsp_s ev hev'
  · -- Branch not taken: fall through to c.mv t0, t1 at tailOff p + 12
    have hle : sumBalances m a ≤ effectiveBalanceIncrement := by omega
    have hcondF : ¬((s2.reg 6#5).toNat < (s2.reg 5#5).toNat) := mt hcmp_eq.mp hgt
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
      simp only [hs3_cpu, hcondF, ite_false, cpuAdvance, hs2_pc, pc_step]
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_cmv a.preset m3 s3 e.base (tailOff a.preset + 12) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_tl_0c a.preset) hb3 hag3 hs3_pl him hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCmv := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = cpuPut (cpuAdvance s3 2) 5#5 (s3.reg 6#5) := by rw [hs4]; exact cpuStep_cmv s3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 14) := by
      rw [hs4_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> simp only [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
    have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
    have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem]; exact hs3_memM p
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_ra]
    have hexp_eq : expectedTotalBalance m a = effectiveBalanceIncrement := by
      unfold expectedTotalBalance; omega
    have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 (expectedTotalBalance m a) := by
      rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_reg, hs2_6, hexp_eq]
    have hs4_12 : s4.reg 12#5 = addr a.out := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_12]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_sp]
    have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg, hs3_reg]; exact hs2_pres r hr
    obtain ⟨mf, sf, evs_s, hw_s, hacc_s, hlen_s, hcalls_s, hsp_s, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      finishFromStore m4 s4 hb4 hag4 hs4_pl hs4_memM hs4_pc hs4_ra hs4_5 hs4_12 hs4_pres
    refine ⟨mf, sf,
      ⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iLuiMin, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iAddiMin, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBltu, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCmv, none⟩ :: evs_s,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 (.step rfl hstep4 hs4 hag4 hw_s))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp [dataAccessesAt, hacc_s]
    · simp [hlen_s, hgt]
    · simp [Contract.calls] at hcalls_s ⊢; exact hcalls_s
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hev'
      · exact hs_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_reg 2#5 ▸ hs2_sp
      · exact hsp_s ev hev'

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hwin_out : RAMWindow (addr a.out) 8)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q) :
    ∀ (rem idx acc : Nat) (mL : SailMachine) (sL : CPU),
      idx + rem = indicesCount m a →
      acc + sumBalancesRem m a idx rem 0 = sumBalances m a →
      ScalarBoard mL → StateAgrees e.canRead mL sL →
      CodePlaced a.preset e.base sL.mem → (∀ p, sL.mem p = m p) →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      sL.reg 12#5 = addr a.out →
      sL.reg 13#5 = addr (a.state + validatorsPartOffset m a) →
      sL.reg 15#5 = BitVec.ofNat 64 rem →
      sL.reg 16#5 = addr (indexAddr a idx) →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
        SailWalk e.canRead mL sL mf sf evs ∧
        (evs.flatMap Event.accesses) = loopAccesses m a idx rem ++ [{ write := true, address := addr a.out, bytes := 8 }] ∧
        evs.length = loopSteps rem + (if effectiveBalanceIncrement < sumBalances m a then 6 else 7) ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        sf.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (sf.reg 10#5).toNat = Status.OK ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p)
  | 0, idx, acc, mL, sL, _, hacc, hbL, hagL, hplL, hmemL, hpcL, hraL, ht0L, ha2L, _, ha5L, _, hpresL => by
    have hacc_eq : acc = sumBalances m a := by
      simpa [sumBalancesRem] using hacc
    have hzero : sL.reg 15#5 = 0#64 := ha5L
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_beqz a.preset mL sL e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_00 a.preset) hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iBeqz := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = { sL with pc := if sL.reg 15#5 = 0#64 then sL.pc + 22#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1]; exact cpuStep_beqz sL
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs1_cpu]; simp only [hzero, ite_true]; rw [hpcL, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmemL p
    have hs1_regs : s1.regs = sL.regs := by rw [hs1_cpu]
    have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by simp only [CPU.reg, hs1_regs]
    have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (sumBalances m a) := by
      rw [hs1_reg, ht0L, hacc_eq]
    obtain ⟨mf, sf, evs_t, hw_t, hacc_t, hlen_t, hcalls_t, hsp_t, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      eval_tail e m a hEnt hra_mod hHim hwin_out hApart m1 s1 hb1 hag1 hs1_pl hs1_memM hs1_pc
        ((hs1_reg _).trans hraL) hs1_t0 ((hs1_reg _).trans ha2L) (fun r hr => (hs1_reg _).trans (hpresL r hr))
    refine ⟨mf, sf, ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ :: evs_t,
      .step rfl hstep1 hs1 hag1 hw_t, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp [loopAccesses, dataAccessesAt, hacc_t]
    · simp [loopSteps, hlen_t, Nat.add_comm]
    · simp [Contract.calls] at hcalls_t ⊢; exact hcalls_t
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev'
      · exact hpresL 2 (by simp [lp64dPreservedRegs])
      · exact hsp_t ev hev'
  | rem + 1, idx, acc, mL, sL, hidx_sum, hacc, hbL, hagL, hplL, hmemL, hpcL, hraL, ht0L, ha2L, ha3L, ha5L, ha6L, hpresL => by
    have hidx : idx < indicesCount m a := by omega
    have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
      hEnt.2.2.2.2.1
    have hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a) := hEnt.2.2.2.2.2.2.1
    have hbounds : ∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a := hEnt.2.2.2.2.2.2.2.1
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hcnt_lt := SailData.Mem.u64At_lt m (a.indices + indexListCountOffset)
      change indicesCount m a < 2 ^ 64 at hcnt_lt
      omega
    have hnz : sL.reg 15#5 ≠ 0#64 := by
      rw [ha5L]; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
      simp at ht
    -- 0: c.beqz a5, +22 (not taken)
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_beqz a.preset mL sL e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_00 a.preset) hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iBeqz := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = { sL with pc := if sL.reg 15#5 = 0#64 then sL.pc + 22#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1]; exact cpuStep_beqz sL
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 2) := by
      rw [hs1_cpu]; simp only [hnz, ite_false, cpuAdvance]; rw [hpcL, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmemL p
    have hs1_regs : s1.regs = sL.regs := by rw [hs1_cpu]
    have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by simp only [CPU.reg, hs1_regs]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs1_reg _).trans (hpresL r hr)
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
    -- 1: ld t1, 0(a6)
    have hea_idx : s1.reg 16#5 + (0#12 : BitVec 12).signExtend 64 = addr (indexAddr a idx) := by
      rw [hs1_reg, ha6L, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hfit_idx := fits_index_at m a hfit_ind hidx
    have hal_idx : (s1.reg 16#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hea_idx]
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfit_idx; omega : indexAddr a idx < 2 ^ 64)]
      have haind8 : a.indices % 8 = 0 := hEnt.2.2.2.2.2.1
      unfold indexAddr indexListFixedOffset; omega
    have hidx_rd : ∀ j < 8, e.canRead (addr (indexAddr a idx) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hAdm.1.2.readPerm _ (Or.inr (Or.inr (within_index_at m a hfit_ind hidx j hj)))
    have hwin_idx : RAMWindow (s1.reg 16#5 + (0#12 : BitVec 12).signExtend 64) 8 :=
      hea_idx ▸ ramWindow_8_of_pointwise hRamAll _ hfit_idx hidx_rd
    have hspan_idx : canReadSpan e.canRead (s1.reg 16#5 + (0#12 : BitVec 12).signExtend 64) 8 = true :=
      hea_idx ▸ canReadSpan_of_all _ 8 hidx_rd
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_i_ld_off a.preset m1 s1 e.base (loopOff a.preset + 2) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x00083303#32 (cw_lp_02 a.preset) (by cases a.preset <;> decide)
        0#12 16#5 6#5 (dec_ldIdx m1 hb1) hb1 hag1 hs1_pl hHim hs1_pc hwin_idx hal_idx hspan_idx
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLdIdx := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem (s1.reg 16#5 + (0#12 : BitVec 12).signExtend 64)) := by
      rw [hs2]; exact cpuStep_ldIdx s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 6) := by
      rw [hs2_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem]; exact hs1_memM p
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hraL]
    have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, ht0L]
    have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (indexAt m a idx) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hea_idx, show s1.mem = m from funext hs1_memM]
      exact read64Mem_eq_ofNat_u64At m _ hfit_idx
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, ha2L]
    have hs2_13 : s2.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, ha3L]
    have hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, ha5L]
    have hs2_16 : s2.reg 16#5 = addr (indexAddr a idx) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, ha6L]
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
    -- 2: c.addi a6, 8
    obtain ⟨m3, hstep3, hb3, hag3⟩ :=
      step_c_addi a.preset m2 s2 e.base (loopOff a.preset + 6) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x0821#16 (ch_lp_06 a.preset) (by decide)
        8#6 16#5 (dec_caddi16 m2 hb2) hb2 hag2 hs2_pl hHim hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCaddi16 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 16#5 (s2.reg 16#5 + (8#6 : BitVec 6).signExtend 64) := by
      rw [hs3]; exact cpuStep_caddi16 s2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 8) := by
      rw [hs3_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
    have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem]; exact hs2_memM p
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_ra]
    have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_5]
    have hs3_6 : s3.reg 6#5 = BitVec.ofNat 64 (indexAt m a idx) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_6]
    have hs3_12 : s3.reg 12#5 = addr a.out := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
    have hs3_13 : s3.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_13]
    have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_15]
    have hs3_16 : s3.reg 16#5 = addr (indexAddr a (idx + 1)) := by
      rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hs2_16,
        show ((8#6 : BitVec 6).signExtend 64) = 8#64 from by decide]
      rw [show (8#64 : Addr) = BitVec.ofNat 64 8 from rfl]
      simp only [addr, Lantern.Reference.addr, indexAddr, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs2_pres r hr
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
    -- 3: c.slli t1, 7
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_cslli7 a.preset m3 s3 e.base (loopOff a.preset + 8) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_08 a.preset) hb3 hag3 hs3_pl hHim hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCslli7 := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = cpuPut (cpuAdvance s3 2) 6#5 (s3.reg 6#5 <<< 7) := by rw [hs4]; exact cpuStep_cslli7 s3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 10) := by
      rw [hs4_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
    have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
    have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem]; exact hs3_memM p
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
    have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_5]
    have hs4_6 : s4.reg 6#5 = BitVec.ofNat 64 (indexAt m a idx) <<< 7 := by
      rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_6]
    have hs4_12 : s4.reg 12#5 = addr a.out := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_12]
    have hs4_13 : s4.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_13]
    have hs4_15 : s4.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_15]
    have hs4_16 : s4.reg 16#5 = addr (indexAddr a (idx + 1)) := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_16]
    have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs3_pres r hr
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
    -- 4: c.add t1, a3
    obtain ⟨m5, hstep5, hb5, hag5⟩ :=
      step_c_add a.preset m4 s4 e.base (loopOff a.preset + 10) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x9336#16 (ch_lp_0a a.preset) (by decide)
        6#5 13#5 (dec_cadd6 m4 hb4) hb4 hag4 hs4_pl hHim hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd6 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 6#5 (s4.reg 6#5 + s4.reg 13#5) := by rw [hs5]; exact cpuStep_cadd6 s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 12) := by
      rw [hs5_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
    have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
    have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem]; exact hs4_memM p
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
    have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_5]
    have hs5_6 : s5.reg 6#5 = (BitVec.ofNat 64 (indexAt m a idx) <<< 7) + addr (a.state + validatorsPartOffset m a) := by
      rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_6, hs4_13]
    have hs5_12 : s5.reg 12#5 = addr a.out := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
    have hs5_13 : s5.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
    have hs5_15 : s5.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_15]
    have hs5_16 : s5.reg 16#5 = addr (indexAddr a (idx + 1)) := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_16]
    have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs4_pres r hr
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
    -- 5: ld t1, 0x50(t1)
    have hk : indexAt m a idx < validatorsCount m a := hbounds idx hidx
    have hea_bal : s5.reg 6#5 + (0x050#12 : BitVec 12).signExtend 64 =
        addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) := by
      rw [hs5_6, show (0x050#12 : BitVec 12).signExtend 64 = 0x50#64 from by decide]
      exact val_bal_addr_eq m a hfit_part hbounds hidx
    have hfit_bal := fits_validator_bal m a hfit_part hk
    have hal_bal : (s5.reg 6#5 + (0x050#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hea_bal]
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfit_bal; omega :
          validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset < 2 ^ 64)]
      have hpart8 : validatorsPartOffset m a % 8 = 0 := hEnt.2.2.1
      have hst8 : a.state % 8 = 0 := hEnt.1
      unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes validatorEffectiveBalanceOffset at *
      omega
    have hbal_rd : ∀ j < 8,
        e.canRead (addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hAdm.1.2.readPerm _ (Or.inr (Or.inl (within_validator_bal m a hfit_part hk j hj)))
    have hwin_bal : RAMWindow (s5.reg 6#5 + (0x050#12 : BitVec 12).signExtend 64) 8 :=
      hea_bal ▸ ramWindow_8_of_pointwise hRamAll _ hfit_bal hbal_rd
    have hspan_bal : canReadSpan e.canRead (s5.reg 6#5 + (0x050#12 : BitVec 12).signExtend 64) 8 = true :=
      hea_bal ▸ canReadSpan_of_all _ 8 hbal_rd
    obtain ⟨m6, hstep6, hb6, hag6⟩ :=
      step_i_ld_off a.preset m5 s5 e.base (loopOff a.preset + 12) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x05033303#32 (cw_lp_0c a.preset) (by cases a.preset <;> decide)
        0x050#12 6#5 6#5 (dec_ldBal m5 hb5) hb5 hag5 hs5_pl hHim hs5_pc hwin_bal hal_bal hspan_bal
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLdBal := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 6#5 (read64Mem s5.mem (s5.reg 6#5 + (0x050#12 : BitVec 12).signExtend 64)) := by
      rw [hs6]; exact cpuStep_ldBal s5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 16) := by
      rw [hs6_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
    have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
    have hs6_memM (p : Addr) : s6.mem p = m p := by rw [hs6_mem]; exact hs5_memM p
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_ra]
    have hs6_5 : s6.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_5]
    have hs6_6 : s6.reg 6#5 = BitVec.ofNat 64 (validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hea_bal, show s5.mem = m from funext hs5_memM]
      exact read64Mem_eq_ofNat_u64At m _ hfit_bal
    have hs6_12 : s6.reg 12#5 = addr a.out := by
      rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
    have hs6_13 : s6.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_13]
    have hs6_15 : s6.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_15]
    have hs6_16 : s6.reg 16#5 = addr (indexAddr a (idx + 1)) := by
      rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_16]
    have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs5_pres r hr
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := hs6_pres 2 (by simp [lp64dPreservedRegs])
    -- 6: c.add t0, t1
    obtain ⟨m7, hstep7, hb7, hag7⟩ :=
      step_c_add a.preset m6 s6 e.base (loopOff a.preset + 16) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x929a#16 (ch_lp_10 a.preset) (by decide)
        5#5 6#5 (dec_cadd5 m6 hb6) hb6 hag6 hs6_pl hHim hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCadd5 := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 5#5 (s6.reg 5#5 + s6.reg 6#5) := by rw [hs7]; exact cpuStep_cadd5 s6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) := by
      rw [hs7_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
    have hs7_pl : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hs6_pl
    have hs7_memM (p : Addr) : s7.mem p = m p := by rw [hs7_mem]; exact hs6_memM p
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
    have hs7_5 : s7.reg 5#5 = BitVec.ofNat 64 (acc + validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_5, hs6_6, ← BitVec.ofNat_add]
    have hs7_12 : s7.reg 12#5 = addr a.out := by
      rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_12]
    have hs7_13 : s7.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_13]
    have hs7_15 : s7.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_15]
    have hs7_16 : s7.reg 16#5 = addr (indexAddr a (idx + 1)) := by
      rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_16]
    have hs7_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs6_pres r hr
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := hs7_pres 2 (by simp [lp64dPreservedRegs])
    -- 7: c.addi a5, -1
    obtain ⟨m8, hstep8, hb8, hag8⟩ :=
      step_c_addi a.preset m7 s7 e.base (loopOff a.preset + 18) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x17fd#16 (ch_lp_12 a.preset) (by decide)
        0x3f#6 15#5 (dec_caddi15 m7 hb7) hb7 hag7 hs7_pl hHim hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCaddi15 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 15#5 (s7.reg 15#5 + (-1#64 : Addr)) := by
      rw [hs8]; exact cpuStep_caddi15 s7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
      rw [hs8_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
    have hs8_pl : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hs7_pl
    have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem]; exact hs7_memM p
    have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_ra]
    have hs8_5 : s8.reg 5#5 = BitVec.ofNat 64 (acc + validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_5]
    have hs8_12 : s8.reg 12#5 = addr a.out := by
      rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_12]
    have hs8_13 : s8.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_13]
    have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 rem := by
      rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hs7_15]
      apply BitVec.eq_of_toNat_eq
      have h1 : (-1#64 : Addr).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      have hsum : (rem + 1 + (2 ^ 64 - 1)) = 2 ^ 64 + rem := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
    have hs8_16 : s8.reg 16#5 = addr (indexAddr a (idx + 1)) := by
      rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_16]
    have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs7_pres r hr
    have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := hs8_pres 2 (by simp [lp64dPreservedRegs])
    -- 8: c.j -20
    obtain ⟨m9, hstep9, hb9, hag9⟩ :=
      step_cj a.preset m8 s8 e.base (loopOff a.preset + 20) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_14 a.preset) hb8 hag8 hs8_pl hHim hs8_pc
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCj := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_cpu : s9 = { s8 with pc := s8.pc + (-20#64 : Addr) } := by rw [hs9]; exact cpuStep_cj s8
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
      have hoff : BitVec.ofNat 64 (loopOff a.preset + 20) + (-20#64 : Addr) =
          BitVec.ofNat 64 (loopOff a.preset) := by cases a.preset <;> decide
      rw [hs9_cpu, hs8_pc, BitVec.add_assoc, hoff]
    have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]
    have hs9_pl : CodePlaced a.preset e.base s9.mem := hs9_mem ▸ hs8_pl
    have hs9_memM (p : Addr) : s9.mem p = m p := by rw [hs9_mem]; exact hs8_memM p
    have hs9_regs : s9.regs = s8.regs := by rw [hs9_cpu]
    have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by simp only [CPU.reg, hs9_regs]
    have hacc' : (acc + validatorEffectiveBalance m a (indexAt m a idx)) + sumBalancesRem m a (idx + 1) rem 0 = sumBalances m a := by
      have hsr := sumBalancesRem_acc m a rem (idx + 1) (validatorEffectiveBalance m a (indexAt m a idx))
      have h0 : 0 + validatorEffectiveBalance m a (indexAt m a idx) = validatorEffectiveBalance m a (indexAt m a idx) :=
        Nat.zero_add _
      simp only [sumBalancesRem, h0] at hacc
      rw [hsr] at hacc
      omega
    obtain ⟨mf, sf, evs_r, hwalk_r, hacc_r, hlen_r, hcalls_r, hsp_r, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      eval_loop e m a hEnt hAdm hra_mod hHim hRamAll hwin_out hApart rem (idx + 1)
        (acc + validatorEffectiveBalance m a (indexAt m a idx)) m9 s9 (by omega) hacc'
        hb9 hag9 hs9_pl hs9_memM hs9_pc
        ((hs9_reg _).trans hs8_ra) ((hs9_reg _).trans hs8_5) ((hs9_reg _).trans hs8_12)
        ((hs9_reg _).trans hs8_13) ((hs9_reg _).trans hs8_15) ((hs9_reg _).trans hs8_16)
        (fun r hr => (hs9_reg _).trans (hs8_pres r hr))
    refine ⟨mf, sf,
      ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdIdx, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCaddi16, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCslli7, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCadd6, none⟩ ::
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLdBal, none⟩ ::
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCadd5, none⟩ ::
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCaddi15, none⟩ ::
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCj, none⟩ :: evs_r,
      .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3
        (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6
          (.step rfl hstep7 hs7 hag7 (.step rfl hstep8 hs8 hag8 (.step rfl hstep9 hs9 hag9 hwalk_r)))))))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp only [List.flatMap_cons, dataAccessesAt, hea_idx, hea_bal, loopAccesses,
        List.nil_append, List.cons_append, hacc_r]
    · simp only [loopSteps, List.length_cons] at hlen_r ⊢; omega
    · simp [Contract.calls] at hcalls_r ⊢; exact hcalls_r
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · exact hpresL 2 (by simp [lp64dPreservedRegs])
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hs5_sp
      · exact hs6_sp
      · exact hs7_sp
      · exact hs8_sp
      · exact hsp_r ev hev'

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      (evs.flatMap Event.accesses) = fullAccesses m a ∧
      evs.length = 12 + loopSteps (indicesCount m a) + (if effectiveBalanceIncrement < sumBalances m a then 6 else 7) ∧
      Contract.calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.cpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (f.cpu.reg 10#5).toNat = Status.OK ∧
      (∀ p, f.cpu.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p) := by
  have hAdm' := hAdm
  obtain ⟨⟨_, hAd⟩, v, hvMem, hvp, hImg⟩ := hAdm
  have hbd : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    hImg.2.2.2.1 ▸ hAd.board
  have hboard0 := hbd.1
  have hram0 := hbd.2
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := hImg.2.2.1 ▸ hAd.view
  have hpl0 : CodePlaced a.preset e.base e.cpu.mem := hvp ▸ (hImg.2.2.2.2.1 ▸ hAd.placed)
  have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    intro q hq; exact (hImg.2.2.2.2.2.1 ▸ hAd.imageRead) q (hvp ▸ hq)
  have hexecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAd.pc, hImg.2.1]
  have ha10 : e.cpu.reg 10#5 = addr a.state :=
    hAd.argRegs 0 (by simp [argsList, Lantern.Reference.GetTotalBalance.argsList])
  have ha11 : e.cpu.reg 11#5 = addr a.indices :=
    hAd.argRegs 1 (by simp [argsList, Lantern.Reference.GetTotalBalance.argsList])
  have ha12 : e.cpu.reg 12#5 = addr a.out :=
    hAd.argRegs 2 (by simp [argsList, Lantern.Reference.GetTotalBalance.argsList])
  have hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0 := hAd.raEven
  have hmem0 : ∀ p, e.cpu.mem p = m p := hAd.memory
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a) := hEnt.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.2.2.1
  have hst8 : a.state % 8 = 0 := hEnt.1
  have hind8 : a.indices % 8 = 0 := hEnt.2.2.2.2.2.1
  have hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := by
    intro q hq hw
    have himage : Contract.image e q := by unfold Contract.image; rw [hImg.1, hvp]; exact hq
    exact hAd.dataApart q hw himage
  have hout_rd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hAd.writePerm _ (within_out a hfit_out j hj)).1
  have hwin_out : RAMWindow (addr a.out) 8 := ramWindow_8_of_pointwise hram0 a.out hfit_out hout_rd
  have hfit_vcnt := fits_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset)
  have hfit_vpart := fits_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset)
  have hfit_icnt := fits_indices_count m a hfit_ind
  have hvcnt_rd : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAd.readPerm _ (Or.inl (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj))
  have hvpart_rd : ∀ j < 8, e.canRead (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAd.readPerm _ (Or.inl (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj))
  have hicnt_rd : ∀ j < 8, e.canRead (addr (a.indices + indexListCountOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAd.readPerm _ (Or.inr (Or.inr (within_indices_count m a hfit_ind j hj)))
  have hwin_vcnt : RAMWindow (addr (a.state + validatorsCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_vcnt hvcnt_rd
  have hwin_vpart : RAMWindow (addr (a.state + validatorsOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_vpart hvpart_rd
  have hwin_icnt : RAMWindow (addr (a.indices + indexListCountOffset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_icnt hicnt_rd
  have hspan_vcnt := canReadSpan_of_all _ 8 hvcnt_rd
  have hspan_vpart := canReadSpan_of_all _ 8 hvpart_rd
  have hspan_icnt := canReadSpan_of_all _ 8 hicnt_rd
  have hal_vcnt : (addr (a.state + validatorsCountOffset a.preset)).toNat % 8 = 0 := by
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_vcnt; omega : a.state + validatorsCountOffset a.preset < 2 ^ 64)]
    cases a.preset <;> simp [validatorsCountOffset, validatorsOffset] <;> omega
  have hal_vpart : (addr (a.state + validatorsOffset a.preset)).toNat % 8 = 0 := by
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_vpart; omega : a.state + validatorsOffset a.preset < 2 ^ 64)]
    cases a.preset <;> simp [validatorsOffset] <;> omega
  have hal_icnt : (addr (a.indices + indexListCountOffset)).toNat % 8 = 0 := by
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_icnt; omega : a.indices + indexListCountOffset < 2 ^ 64)]
    unfold indexListCountOffset; omega
  -- Continuation from `pre2Off a.preset` through loop and tail
  have hpostPre1 : ∀ (m8 : SailMachine) (s8 : CPU),
      ScalarBoard m8 → StateAgrees e.canRead m8 s8 → CodePlaced a.preset e.base s8.mem →
      (∀ p, s8.mem p = m p) → s8.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) →
      s8.reg 1#5 = e.cpu.reg 1#5 → s8.reg 10#5 = addr a.state → s8.reg 11#5 = addr a.indices →
      s8.reg 12#5 = addr a.out → s8.reg 13#5 = BitVec.ofNat 64 (validatorsPartOffset m a) →
      (∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
        SailWalk e.canRead m8 s8 mf sf evs ∧
        (evs.flatMap Event.accesses) =
          [{ write := false, address := addr (a.indices + indexListCountOffset), bytes := 8 }] ++
            loopAccesses m a 0 (indicesCount m a) ++
            [{ write := true, address := addr a.out, bytes := 8 }] ∧
        evs.length = 4 + loopSteps (indicesCount m a) + (if effectiveBalanceIncrement < sumBalances m a then 6 else 7) ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        sf.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (sf.reg 10#5).toNat = Status.OK ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) p) := by
    intro m8 s8 hb8 hag8 hpl8 hmem8 hpc8 hra8 ha10_8 ha11_8 ha12_8 ha13_8 hpres8
    -- pre2+0: c.add a3, a0
    obtain ⟨m9, hstep9, hb9, hag9⟩ :=
      step_c_add a.preset m8 s8 e.base (pre2Off a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x96aa#16 (ch_pre2_0 a.preset) (by decide)
        13#5 10#5 (dec_cadd13 m8 hb8) hb8 hag8 hpl8 him0 hpc8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCadd13 := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_cpu : s9 = cpuPut (cpuAdvance s8 2) 13#5 (s8.reg 13#5 + s8.reg 10#5) := by rw [hs9]; exact cpuStep_cadd13 s8
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 2) := by
      rw [hs9_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hpc8, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
    have hs9_pl : CodePlaced a.preset e.base s9.mem := hs9_mem ▸ hpl8
    have hs9_memM (p : Addr) : s9.mem p = m p := by rw [hs9_mem]; exact hmem8 p
    have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra8]
    have hs9_11 : s9.reg 11#5 = addr a.indices := by
      rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha11_8]
    have hs9_12 : s9.reg 12#5 = addr a.out := by
      rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha12_8]
    have hs9_13 : s9.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs9_cpu, cpuPut_reg_eq _ (by decide), ha13_8, ha10_8]
      unfold validatorsPartOffset; simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add, Nat.add_comm]
    have hs9_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hpres8 r hr
    have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := hs9_pres 2 (by simp [lp64dPreservedRegs])
    -- pre2+2: c.ld a5, 0x10(a1)
    have hea_icnt : s9.reg 11#5 + 16#64 = addr (a.indices + indexListCountOffset) := by
      rw [hs9_11, show (16#64 : Addr) = BitVec.ofNat 64 indexListCountOffset from rfl]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    obtain ⟨m10, hstep10, hb10, hag10⟩ :=
      step_cld15 a.preset m9 s9 e.base (pre2Off a.preset + 2) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_pre2_2 a.preset) hb9 hag9 hs9_pl him0 hs9_pc
        (hea_icnt ▸ hwin_icnt) (hea_icnt ▸ hal_icnt) (hea_icnt ▸ hspan_icnt)
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCld15 := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 15#5 (read64Mem s9.mem (s9.reg 11#5 + 16#64)) := by
      rw [hs10]; exact cpuStep_cld15 s9
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 4) := by
      rw [hs10_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
    have hs10_pl : CodePlaced a.preset e.base s10.mem := hs10_mem ▸ hs9_pl
    have hs10_memM (p : Addr) : s10.mem p = m p := by rw [hs10_mem]; exact hs9_memM p
    have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_ra]
    have hs10_11 : s10.reg 11#5 = addr a.indices := by
      rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_11]
    have hs10_12 : s10.reg 12#5 = addr a.out := by
      rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_12]
    have hs10_13 : s10.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_13]
    have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (indicesCount m a) := by
      rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hea_icnt, show s9.mem = m from funext hs9_memM]
      exact read64Mem_eq_ofNat_u64At m _ hfit_icnt
    have hs10_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs9_pres r hr
    have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := hs10_pres 2 (by simp [lp64dPreservedRegs])
    -- pre2+4: addi a6, a1, 0x18
    obtain ⟨m11, hstep11, hb11, hag11⟩ :=
      step_i_addi a.preset m10 s10 e.base (pre2Off a.preset + 4) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x01858813#32 (cw_pre2_4 a.preset) (by cases a.preset <;> decide)
        0x018#12 11#5 16#5 (dec_addi16 m10 hb10) hb10 hag10 hs10_pl him0 hs10_pc
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iAddi16 := ⟨_, rfl⟩
    rw [← hs11] at hag11
    have hs11_cpu : s11 = cpuPut (cpuAdvance s10 4) 16#5 (s10.reg 11#5 + (0x018#12 : BitVec 12).signExtend 64) := by
      rw [hs11]; exact cpuStep_addi16 s10
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 8) := by
      rw [hs11_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu]; rfl
    have hs11_pl : CodePlaced a.preset e.base s11.mem := hs11_mem ▸ hs10_pl
    have hs11_memM (p : Addr) : s11.mem p = m p := by rw [hs11_mem]; exact hs10_memM p
    have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_ra]
    have hs11_12 : s11.reg 12#5 = addr a.out := by
      rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_12]
    have hs11_13 : s11.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_13]
    have hs11_15 : s11.reg 15#5 = BitVec.ofNat 64 (indicesCount m a) := by
      rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_15]
    have hs11_16 : s11.reg 16#5 = addr (indexAddr a 0) := by
      rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hs10_11,
        show ((0x018#12 : BitVec 12).signExtend 64) = BitVec.ofNat 64 indexListFixedOffset from by decide]
      simp only [addr, Lantern.Reference.addr, indexAddr, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]
    have hs11_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs10_pres r hr
    have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := hs11_pres 2 (by simp [lp64dPreservedRegs])
    -- pre2+8: c.li t0, 0
    obtain ⟨m12, hstep12, hb12, hag12⟩ :=
      step_c_li a.preset m11 s11 e.base (pre2Off a.preset + 8) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x4281#16 (ch_pre2_8 a.preset) (by decide)
        0#6 5#5 (dec_cli5 m11 hb11) hb11 hag11 hs11_pl him0 hs11_pc
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 iCli5 := ⟨_, rfl⟩
    rw [← hs12] at hag12
    have hs12_cpu : s12 = cpuPut (cpuAdvance s11 2) 5#5 0#64 := by rw [hs12]; exact cpuStep_cli5 s11
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
      rw [hs12_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl)
    have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu]; rfl
    have hs12_pl : CodePlaced a.preset e.base s12.mem := hs12_mem ▸ hs11_pl
    have hs12_memM (p : Addr) : s12.mem p = m p := by rw [hs12_mem]; exact hs11_memM p
    have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_ra]
    have hs12_5 : s12.reg 5#5 = BitVec.ofNat 64 0 := by
      rw [hs12_cpu, cpuPut_reg_eq _ (by decide)]
    have hs12_12 : s12.reg 12#5 = addr a.out := by
      rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_12]
    have hs12_13 : s12.reg 13#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_13]
    have hs12_15 : s12.reg 15#5 = BitVec.ofNat 64 (indicesCount m a) := by
      rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_15]
    have hs12_16 : s12.reg 16#5 = addr (indexAddr a 0) := by
      rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_16]
    have hs12_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs12_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs11_pres r hr
    have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := hs12_pres 2 (by simp [lp64dPreservedRegs])
    have hacc0 : 0 + sumBalancesRem m a 0 (indicesCount m a) 0 = sumBalances m a := Nat.zero_add _
    obtain ⟨mf, sf, evs_lp, hw_lp, hacc_lp, hlen_lp, hcalls_lp, hsp_lp, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      eval_loop e m a hEnt hAdm' hra_mod him0 hram0 hwin_out hApart (indicesCount m a) 0 0 m12 s12
        (Nat.zero_add _) hacc0 hb12 hag12 hs12_pl hs12_memM hs12_pc
        hs12_ra hs12_5 hs12_12 hs12_13 hs12_15 hs12_16 hs12_pres
    refine ⟨mf, sf,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCadd13, none⟩ ::
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCld15, none⟩ ::
      ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iAddi16, none⟩ ::
      ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iCli5, none⟩ :: evs_lp,
      .step rfl hstep9 hs9 hag9 (.step rfl hstep10 hs10 hag10 (.step rfl hstep11 hs11 hag11 (.step rfl hstep12 hs12 hag12 hw_lp))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · simp only [List.flatMap_cons, dataAccessesAt, hea_icnt, List.nil_append, List.cons_append, hacc_lp]
    · simp only [List.length_cons] at hlen_lp ⊢; omega
    · simp [Contract.calls] at hcalls_lp ⊢; exact hcalls_lp
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hev'
      · exact hpres8 2 (by simp [lp64dPreservedRegs])
      · exact hs9_sp
      · exact hs10_sp
      · exact hs11_sp
      · exact hsp_lp ev hev'
  -- Dispatch on preset for the 8-instruction prologue part 1
  cases hp : a.preset
  · -- .mainnet
    have hplM : CodePlaced .mainnet e.base e.cpu.mem := hp ▸ hpl0
    have himM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him0
    -- 0: lui a7, 0x80 (0x00)
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_lui .mainnet e.sail e.cpu e.base 0x00 (by decide) (by decide) 0x000808b7#32 mw_00 (by decide)
        0x00080#20 17#5 (dec_lui80 e.sail hboard0) hboard0 hagree0 hplM himM hpc0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iLui80 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 4) 17#5 0x80000#64 := by rw [hs1]; exact cpuStep_lui80 e.cpu
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by rw [hs1_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> simp only [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu]; rfl
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := hs1_mem ▸ hplM
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmem0 p
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha10]
    have hs1_11 : s1.reg 11#5 = addr a.indices := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha11]
    have hs1_12 : s1.reg 12#5 = addr a.out := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha12]
    have hs1_17 : s1.reg 17#5 = 0x80000#64 := by rw [hs1_cpu, cpuPut_reg_eq _ (by decide)]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
    -- 1: addi a7, a7, 0x130 (0x04)
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_i_addi .mainnet m1 s1 e.base 0x04 (by decide) (by decide) 0x13088893#32 mw_04 (by decide)
        0x130#12 17#5 17#5 (dec_addi_130 m1 hb1) hb1 hag1 hs1_pl himM hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iAddi17 0x130#12) := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 17#5 (s1.reg 17#5 + 0x130#64) := by rw [hs2]; exact cpuStep_addi17 s1 0x130#12
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x08 := by rw [hs2_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem]; exact hs1_memM p
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.indices := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_17]; decide
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs1_pres r hr
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
    -- 2: c.add a7, a0 (0x08)
    obtain ⟨m3, hstep3, hb3, hag3⟩ :=
      step_c_add .mainnet m2 s2 e.base 0x08 (by decide) (by decide) 0x98aa#16 mh_08 (by decide)
        17#5 10#5 (dec_cadd17 m2 hb2) hb2 hag2 hs2_pl himM hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCadd17 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 17#5 (s2.reg 17#5 + s2.reg 10#5) := by rw [hs3]; exact cpuStep_cadd17 s2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by rw [hs3_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
    have hs3_pl : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem]; exact hs2_memM p
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_ra]
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.indices := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
    have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
      rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, hp]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add, Nat.add_comm]
    have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs2_pres r hr
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
    -- 3: ld a4, 0(a7) (0x0a)
    have hea_vcnt : s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset a.preset) := by
      rw [hs3_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_i_ld_off .mainnet m3 s3 e.base 0x0a (by decide) (by decide) 0x0008b703#32 mw_0a (by decide)
        0#12 17#5 14#5 (dec_ld14 m3 hb3) hb3 hag3 hs3_pl himM hs3_pc
        (hea_vcnt ▸ hwin_vcnt) (hea_vcnt ▸ hal_vcnt) (hea_vcnt ▸ hspan_vcnt)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLd14 := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 14#5 (read64Mem s3.mem (s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by rw [hs4]; exact cpuStep_ld14 s3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by rw [hs4_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
    have hs4_pl : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ hs3_pl
    have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem]; exact hs3_memM p
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_11 : s4.reg 11#5 = addr a.indices := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
    have hs4_12 : s4.reg 12#5 = addr a.out := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_12]
    have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs3_pres r hr
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
    -- 4: lui a7, 0x80 (0x0e)
    obtain ⟨m5, hstep5, hb5, hag5⟩ :=
      step_lui .mainnet m4 s4 e.base 0x0e (by decide) (by decide) 0x000808b7#32 mw_0e (by decide)
        0x00080#20 17#5 (dec_lui80 m4 hb4) hb4 hag4 hs4_pl himM hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLui80 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_cpu : s5 = cpuPut (cpuAdvance s4 4) 17#5 0x80000#64 := by rw [hs5]; exact cpuStep_lui80 s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by rw [hs5_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
    have hs5_pl : CodePlaced .mainnet e.base s5.mem := hs5_mem ▸ hs4_pl
    have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem]; exact hs4_memM p
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_11 : s5.reg 11#5 = addr a.indices := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
    have hs5_12 : s5.reg 12#5 = addr a.out := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
    have hs5_17 : s5.reg 17#5 = 0x80000#64 := by rw [hs5_cpu, cpuPut_reg_eq _ (by decide)]
    have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs4_pres r hr
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
    -- 5: addi a7, a7, 0x128 (0x12)
    obtain ⟨m6, hstep6, hb6, hag6⟩ :=
      step_i_addi .mainnet m5 s5 e.base 0x12 (by decide) (by decide) 0x12888893#32 mw_12 (by decide)
        0x128#12 17#5 17#5 (dec_addi_128 m5 hb5) hb5 hag5 hs5_pl himM hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iAddi17 0x128#12) := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 17#5 (s5.reg 17#5 + 0x128#64) := by rw [hs6]; exact cpuStep_addi17 s5 0x128#12
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x16 := by rw [hs6_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := hs6_mem ▸ hs5_pl
    have hs6_memM (p : Addr) : s6.mem p = m p := by rw [hs6_mem]; exact hs5_memM p
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_ra]
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_11 : s6.reg 11#5 = addr a.indices := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_11]
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
    have hs6_17 : s6.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
      rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hs5_17]; decide
    have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs5_pres r hr
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := hs6_pres 2 (by simp [lp64dPreservedRegs])
    -- 6: c.add a7, a0 (0x16)
    obtain ⟨m7, hstep7, hb7, hag7⟩ :=
      step_c_add .mainnet m6 s6 e.base 0x16 (by decide) (by decide) 0x98aa#16 mh_16 (by decide)
        17#5 10#5 (dec_cadd17 m6 hb6) hb6 hag6 hs6_pl himM hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCadd17 := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 17#5 (s6.reg 17#5 + s6.reg 10#5) := by rw [hs7]; exact cpuStep_cadd17 s6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by rw [hs7_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := hs7_mem ▸ hs6_pl
    have hs7_memM (p : Addr) : s7.mem p = m p := by rw [hs7_mem]; exact hs6_memM p
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_10]
    have hs7_11 : s7.reg 11#5 = addr a.indices := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_11]
    have hs7_12 : s7.reg 12#5 = addr a.out := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_12]
    have hs7_17 : s7.reg 17#5 = addr (a.state + validatorsOffset a.preset) := by
      rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_17, hs6_10, hp]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add, Nat.add_comm]
    have hs7_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs6_pres r hr
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := hs7_pres 2 (by simp [lp64dPreservedRegs])
    -- 7: ld a3, 0(a7) (0x18)
    have hea_vpart : s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset a.preset) := by
      rw [hs7_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨m8, hstep8, hb8, hag8⟩ :=
      step_i_ld_off .mainnet m7 s7 e.base 0x18 (by decide) (by decide) 0x0008b683#32 mw_18 (by decide)
        0#12 17#5 13#5 (dec_ld13 m7 hb7) hb7 hag7 hs7_pl himM hs7_pc
        (hea_vpart ▸ hwin_vpart) (hea_vpart ▸ hal_vpart) (hea_vpart ▸ hspan_vpart)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iLd13 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 13#5 (read64Mem s7.mem (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by rw [hs8]; exact cpuStep_ld13 s7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) := by
      rw [hs8_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hp]; rfl
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
    have hs8_pl : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ (hp ▸ hs7_pl)
    have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem]; exact hs7_memM p
    have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_ra]
    have hs8_10 : s8.reg 10#5 = addr a.state := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_10]
    have hs8_11 : s8.reg 11#5 = addr a.indices := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_11]
    have hs8_12 : s8.reg 12#5 = addr a.out := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_12]
    have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
      rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hea_vpart, show s7.mem = m from funext hs7_memM]
      exact read64Mem_eq_ofNat_u64At m _ hfit_vpart
    have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs7_pres r hr
    obtain ⟨mf, sf, evs_post, hw_post, hacc_post, hlen_post, hcalls_post, hsp_post, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      hpostPre1 m8 s8 hb8 hag8 hs8_pl hs8_memM hs8_pc hs8_ra hs8_10 hs8_11 hs8_12 hs8_13 hs8_pres
    refine ⟨⟨mf, sf⟩,
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iLui80, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi17 0x130#12), none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd17, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLd14, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLui80, none⟩ ::
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iAddi17 0x128#12), none⟩ ::
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCadd17, none⟩ ::
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iLd13, none⟩ :: evs_post,
      ?_, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · rw [hexecEq]
      exact .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3
        (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6
          (.step rfl hstep7 hs7 hag7 (.step rfl hstep8 hs8 hag8 hw_post)))))))
    · simp only [List.flatMap_cons, dataAccessesAt, hea_vcnt, hea_vpart, hacc_post, fullAccesses,
        List.nil_append, List.cons_append]
    · simp only [List.length_cons] at hlen_post ⊢; omega
    · simp [Contract.calls] at hcalls_post ⊢; exact hcalls_post
    · apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hs5_sp
      · exact hs6_sp
      · exact hs7_sp
      · exact hsp_post ev hev'
  · -- .minimal
    have hplN : CodePlaced .minimal e.base e.cpu.mem := hp ▸ hpl0
    have himN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him0
    -- 0: c.lui a7, 1 (0x00)
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_clui1 e.sail e.cpu e.base 0x00 (by decide) (by decide) nh_00 hboard0 hagree0 hplN himN hpc0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iClui1 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 2) 17#5 0x1000#64 := by rw [hs1]; exact cpuStep_clui1 e.cpu
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by rw [hs1_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> simp only [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu]; rfl
    have hs1_pl : CodePlaced .minimal e.base s1.mem := hs1_mem ▸ hplN
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmem0 p
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha10]
    have hs1_11 : s1.reg 11#5 = addr a.indices := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha11]
    have hs1_12 : s1.reg 12#5 = addr a.out := by rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha12]
    have hs1_17 : s1.reg 17#5 = 0x1000#64 := by rw [hs1_cpu, cpuPut_reg_eq _ (by decide)]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
    -- 1: addi a7, a7, 0x130 (0x02)
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_i_addi .minimal m1 s1 e.base 0x02 (by decide) (by decide) 0x13088893#32 nw_02 (by decide)
        0x130#12 17#5 17#5 (dec_addi_130 m1 hb1) hb1 hag1 hs1_pl himN hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iAddi17 0x130#12) := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 17#5 (s1.reg 17#5 + 0x130#64) := by rw [hs2]; exact cpuStep_addi17 s1 0x130#12
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by rw [hs2_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem]; exact hs1_memM p
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.indices := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .minimal) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_17]; decide
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs1_pres r hr
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
    -- 2: c.add a7, a0 (0x06)
    obtain ⟨m3, hstep3, hb3, hag3⟩ :=
      step_c_add .minimal m2 s2 e.base 0x06 (by decide) (by decide) 0x98aa#16 nh_06 (by decide)
        17#5 10#5 (dec_cadd17 m2 hb2) hb2 hag2 hs2_pl himN hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCadd17 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 17#5 (s2.reg 17#5 + s2.reg 10#5) := by rw [hs3]; exact cpuStep_cadd17 s2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by rw [hs3_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
    have hs3_pl : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem]; exact hs2_memM p
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_ra]
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.indices := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
    have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
      rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, hp]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add, Nat.add_comm]
    have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs2_pres r hr
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
    -- 3: ld a4, 0(a7) (0x08)
    have hea_vcnt : s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset a.preset) := by
      rw [hs3_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_i_ld_off .minimal m3 s3 e.base 0x08 (by decide) (by decide) 0x0008b703#32 nw_08 (by decide)
        0#12 17#5 14#5 (dec_ld14 m3 hb3) hb3 hag3 hs3_pl himN hs3_pc
        (hea_vcnt ▸ hwin_vcnt) (hea_vcnt ▸ hal_vcnt) (hea_vcnt ▸ hspan_vcnt)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLd14 := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 14#5 (read64Mem s3.mem (s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by rw [hs4]; exact cpuStep_ld14 s3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by rw [hs4_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
    have hs4_pl : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ hs3_pl
    have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem]; exact hs3_memM p
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_11 : s4.reg 11#5 = addr a.indices := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
    have hs4_12 : s4.reg 12#5 = addr a.out := by rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_12]
    have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs3_pres r hr
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
    -- 4: c.lui a7, 1 (0x0c)
    obtain ⟨m5, hstep5, hb5, hag5⟩ :=
      step_clui1 m4 s4 e.base 0x0c (by decide) (by decide) nh_0c hb4 hag4 hs4_pl himN hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iClui1 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 0x1000#64 := by rw [hs5]; exact cpuStep_clui1 s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by rw [hs5_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
    have hs5_pl : CodePlaced .minimal e.base s5.mem := hs5_mem ▸ hs4_pl
    have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem]; exact hs4_memM p
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_11 : s5.reg 11#5 = addr a.indices := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
    have hs5_12 : s5.reg 12#5 = addr a.out := by rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
    have hs5_17 : s5.reg 17#5 = 0x1000#64 := by rw [hs5_cpu, cpuPut_reg_eq _ (by decide)]
    have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs4_pres r hr
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
    -- 5: addi a7, a7, 0x128 (0x0e)
    obtain ⟨m6, hstep6, hb6, hag6⟩ :=
      step_i_addi .minimal m5 s5 e.base 0x0e (by decide) (by decide) 0x12888893#32 nw_0e (by decide)
        0x128#12 17#5 17#5 (dec_addi_128 m5 hb5) hb5 hag5 hs5_pl himN hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iAddi17 0x128#12) := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 17#5 (s5.reg 17#5 + 0x128#64) := by rw [hs6]; exact cpuStep_addi17 s5 0x128#12
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x12 := by rw [hs6_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
    have hs6_pl : CodePlaced .minimal e.base s6.mem := hs6_mem ▸ hs5_pl
    have hs6_memM (p : Addr) : s6.mem p = m p := by rw [hs6_mem]; exact hs5_memM p
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_ra]
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_11 : s6.reg 11#5 = addr a.indices := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_11]
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
    have hs6_17 : s6.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .minimal) := by
      rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hs5_17]; decide
    have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs5_pres r hr
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := hs6_pres 2 (by simp [lp64dPreservedRegs])
    -- 6: c.add a7, a0 (0x12)
    obtain ⟨m7, hstep7, hb7, hag7⟩ :=
      step_c_add .minimal m6 s6 e.base 0x12 (by decide) (by decide) 0x98aa#16 nh_12 (by decide)
        17#5 10#5 (dec_cadd17 m6 hb6) hb6 hag6 hs6_pl himN hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCadd17 := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 17#5 (s6.reg 17#5 + s6.reg 10#5) := by rw [hs7]; exact cpuStep_cadd17 s6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by rw [hs7_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; split <;> (simp only [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try rfl)
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
    have hs7_pl : CodePlaced .minimal e.base s7.mem := hs7_mem ▸ hs6_pl
    have hs7_memM (p : Addr) : s7.mem p = m p := by rw [hs7_mem]; exact hs6_memM p
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_10]
    have hs7_11 : s7.reg 11#5 = addr a.indices := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_11]
    have hs7_12 : s7.reg 12#5 = addr a.out := by rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_12]
    have hs7_17 : s7.reg 17#5 = addr (a.state + validatorsOffset a.preset) := by
      rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_17, hs6_10, hp]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add, Nat.add_comm]
    have hs7_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs6_pres r hr
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := hs7_pres 2 (by simp [lp64dPreservedRegs])
    -- 7: ld a3, 0(a7) (0x14)
    have hea_vpart : s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset a.preset) := by
      rw [hs7_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨m8, hstep8, hb8, hag8⟩ :=
      step_i_ld_off .minimal m7 s7 e.base 0x14 (by decide) (by decide) 0x0008b683#32 nw_14 (by decide)
        0#12 17#5 13#5 (dec_ld13 m7 hb7) hb7 hag7 hs7_pl himN hs7_pc
        (hea_vpart ▸ hwin_vpart) (hea_vpart ▸ hal_vpart) (hea_vpart ▸ hspan_vpart)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iLd13 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 13#5 (read64Mem s7.mem (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by rw [hs8]; exact cpuStep_ld13 s7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) := by
      rw [hs8_cpu]; simp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hp]; rfl
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
    have hs8_pl : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ (hp ▸ hs7_pl)
    have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem]; exact hs7_memM p
    have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_ra]
    have hs8_10 : s8.reg 10#5 = addr a.state := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_10]
    have hs8_11 : s8.reg 11#5 = addr a.indices := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_11]
    have hs8_12 : s8.reg 12#5 = addr a.out := by rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_12]
    have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
      rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hea_vpart, show s7.mem = m from funext hs7_memM]
      exact read64Mem_eq_ofNat_u64At m _ hfit_vpart
    have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs7_pres r hr
    obtain ⟨mf, sf, evs_post, hw_post, hacc_post, hlen_post, hcalls_post, hsp_post, hpc_f, hpres_f, ha0_f, hmem_f⟩ :=
      hpostPre1 m8 s8 hb8 hag8 hs8_pl hs8_memM hs8_pc hs8_ra hs8_10 hs8_11 hs8_12 hs8_13 hs8_pres
    refine ⟨⟨mf, sf⟩,
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iClui1, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi17 0x130#12), none⟩ ::
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd17, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLd14, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iClui1, none⟩ ::
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iAddi17 0x128#12), none⟩ ::
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCadd17, none⟩ ::
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iLd13, none⟩ :: evs_post,
      ?_, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f⟩
    · rw [hexecEq]
      exact .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3
        (.step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6
          (.step rfl hstep7 hs7 hag7 (.step rfl hstep8 hs8 hag8 hw_post)))))))
    · simp only [List.flatMap_cons, dataAccessesAt, hea_vcnt, hea_vpart, hacc_post, fullAccesses,
        List.nil_append, List.cons_append]
    · simp only [List.length_cons] at hlen_post ⊢; omega
    · simp [Contract.calls] at hcalls_post ⊢; exact hcalls_post
    · apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hs5_sp
      · exact hs6_sp
      · exact hs7_sp
      · exact hsp_post ev hev'

/-! ## Main Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack, hf_pc, hf_pres, hf_a0, hf_mem⟩ :=
    eval_fn e m a hent hadm
  obtain ⟨_, hAd⟩ := hadm.1
  obtain ⟨_, _, _, hImg⟩ := hadm.2
  have hexecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2
  have hst : (project e f.cpu evs).status = Status.OK := by simpa [project] using hf_a0
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hent.2.2.2.2.1
  have hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a) := hent.2.2.2.2.2.2.1
  have hbounds : ∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a := hent.2.2.2.2.2.2.2.1
  have hnoOv : sumBalances m a < 2 ^ 64 := hent.2.2.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.2.2.2.1
  have hexp_lt : expectedTotalBalance m a < 2 ^ 64 := expectedTotalBalance_lt m a hnoOv
  have hguar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu evs) :=
    { result := by
        refine ⟨hst, UInt64.ofNat (expectedTotalBalance m a),
          getTotalBalance_stateAt_eq m a hent, ?_⟩
        refine ⟨?_, ?_⟩
        · rw [UInt64.toNat_ofNat_of_lt' hexp_lt]; exact hexp_lt
        · change u64At (fun p => f.cpu.mem p) a.out = (UInt64.ofNat (expectedTotalBalance m a)).toNat
          have hmem_eq : (fun p => f.cpu.mem p) =
              store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) :=
            funext hf_mem
          rw [hmem_eq, u64At_store64Mem m a.out _ hfit_out, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hexp_lt, UInt64.toNat_ofNat_of_lt' hexp_lt]
      writes := by
        intro p hp
        dsimp only [project, dataBytes] at hp
        rw [hacc_full] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
        rcases hacc_in with ⟨hacc_full_in, hacc_w⟩
        simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
        rcases hacc_full_in with (((h | h | h) | hlp) | h)
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · have hw := loopAccesses_writes_empty m a (indicesCount m a) 0 acc hlp
          rw [hw] at hacc_w; simp at hacc_w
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
        simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
        rcases hacc_full_in with (((h | h | h) | hlp) | h)
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_indices_count m a hfit_ind j hj)))
        · rcases loopAccesses_reads_subset m a hbounds hfit_part hfit_ind (indicesCount m a) 0 (by omega) acc hlp p hp_acc with h | h
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr h))
        · rw [h] at hacc_r; simp at hacc_r
      unchanged := by
        intro p hnw _ _
        change f.cpu.mem p = m p
        rw [hf_mem p, store64Mem_outside m a.out _ hfit_out p hnw]
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls]
      effects := by simp [project, spec, GetTotalBalance.spec]
      stack := by simp [project, hstack, spec, GetTotalBalance.spec]
      steps := by
        simp only [project, hlen_full, stepBound, loopSteps]
        split <;> omega }
  have hret : Returned e f := ⟨hf_pc, hf_pres⟩
  refine ⟨⟨f, project e f.cpu evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  rw [hexecEq] at hwalk hwalk'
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
  obtain ⟨f₁', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨_, _, _, hImg1⟩ := hadm1.2
  obtain ⟨_, _, _, hImg2⟩ := hadm2.2
  rw [hImg1.2.2.2.2.2.2] at hwalk1 hwalk1'
  rw [hImg2.2.2.2.2.2.2] at hwalk2 hwalk2'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk1 hwalk1'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m₁ a) (validatorMemBytes * validatorsCount m₁ a) :=
    hent1.2.2.2.2.1
  have hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m₁ a) := hent1.2.2.2.2.2.2.1
  have hbounds : ∀ k, k < indicesCount m₁ a → indexAt m₁ a k < validatorsCount m₁ a := hent1.2.2.2.2.2.2.2.1
  have hpart_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj)) not_false
  have hicnt_eq : indicesCount m₁ a = indicesCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_indices_count m₁ a hfit_ind j hj))) not_false
  have hidx_eq : ∀ i < indicesCount m₁ a, indexAt m₁ a i = indexAt m₂ a i := by
    intro i hi
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_index_at m₁ a hfit_ind hi j hj))) not_false
  have hva_eq : ∀ i, validatorAddr m₁ a i = validatorAddr m₂ a i := by
    intro i
    change a.state + validatorsPartOffset m₁ a + validatorMemBytes * i = a.state + validatorsPartOffset m₂ a + validatorMemBytes * i
    rw [hpart_eq]
  have hbal_eq : ∀ i < validatorsCount m₁ a, validatorEffectiveBalance m₁ a i = validatorEffectiveBalance m₂ a i := by
    intro i hi
    unfold validatorEffectiveBalance validatorEffectiveBalanceAt
    rw [show validatorAddrAt a.preset m₁ a.state i = validatorAddr m₁ a i from rfl, hva_eq i]
    change u64At m₁ (validatorAddr m₂ a i + validatorEffectiveBalanceOffset) = u64At m₂ (validatorAddr m₂ a i + validatorEffectiveBalanceOffset)
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_validator_bal m₁ a hfit_part hi j hj
      rwa [hva_eq i] at hw))) not_false
  have hloop_eq : ∀ rem idx, idx + rem = indicesCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem ∧
      sumBalancesRem m₁ a idx rem 0 = sumBalancesRem m₂ a idx rem 0 := by
    intro rem
    induction rem with
    | zero => intro idx _; exact ⟨rfl, rfl⟩
    | succ rem ih =>
      intro idx hsum
      have hi : idx < indicesCount m₁ a := by omega
      have hbi : indexAt m₁ a idx < validatorsCount m₁ a := hbounds idx hi
      have ⟨ihA, ihS⟩ := ih (idx + 1) (by omega)
      have hsr1 := sumBalancesRem_acc m₁ a rem (idx + 1) (0 + validatorEffectiveBalance m₁ a (indexAt m₁ a idx))
      have hsr2 := sumBalancesRem_acc m₂ a rem (idx + 1) (0 + validatorEffectiveBalance m₂ a (indexAt m₂ a idx))
      refine ⟨?_, ?_⟩
      · dsimp only [loopAccesses]
        rw [hidx_eq idx hi, hva_eq (indexAt m₂ a idx), ihA]
      · dsimp only [sumBalancesRem]
        rw [hsr1, hsr2, Nat.zero_add, Nat.zero_add, hidx_eq idx hi, hbal_eq (indexAt m₂ a idx) (hidx_eq idx hi ▸ hbi), ihS]
  obtain ⟨hlA, hlS⟩ := hloop_eq (indicesCount m₁ a) 0 (Nat.zero_add _)
  have hsum_eq : sumBalances m₁ a = sumBalances m₂ a := by
    unfold sumBalances; rw [← hicnt_eq, hlS]
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [← hicnt_eq, hlA]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_eq]
  have hreads : (project e₁ f₁.cpu evs1).reads = (project e₂ f₂.cpu evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁.cpu evs1).writes = (project e₂ f₂.cpu evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁.cpu evs1).calls = (project e₂ f₂.cpu evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁.cpu evs1).steps = (project e₂ f₂.cpu evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hicnt_eq, hsum_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wRa   : Addr := 0x80004000#64

private def wArgs : Args where
  preset := .minimal
  state := 0x80020000
  indices := 0x80030000
  out := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + validatorsOffset .minimal then 0xe8#8
  else if p.toNat = wArgs.state + validatorsOffset .minimal + 1 then 0x1b#8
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
  ((insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 indexListFixedOffset) 0x80040000 8).insert
      (wArgs.state + validatorsOffset .minimal) 0xe8#8).insert
      (wArgs.state + validatorsOffset .minimal + 1) 0x1b#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.indices
  else if r = 12#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes .minimal) ||
     (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) ||
     (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + indexListFixedOffset) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change (((insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 indexListFixedOffset) 0x80040000 8).insert
      (wArgs.state + validatorsOffset .minimal) 0xe8#8).insert
      (wArgs.state + validatorsOffset .minimal + 1) 0x1b#8)[p.toNat]? = some (wRefMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  change (if wArgs.state + validatorsOffset .minimal + 1 == p.toNat then some 0x1b#8
    else ((insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
      (0x80001000 + presetTextBytes .minimal) 2)
      0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 indexListFixedOffset) 0x80040000 8).insert
        (wArgs.state + validatorsOffset .minimal) 0xe8#8)[p.toNat]?) = some (wRefMem p)
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  by_cases hb1 : p.toNat = wArgs.state + validatorsOffset .minimal + 1
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      have hsz : presetTextBytes .minimal = 78 := by decide
      simp only [wArgs, validatorsOffset] at hb1
      rw [hsz]; omega
    have hnot0 : p.toNat ≠ wArgs.state + validatorsOffset .minimal := by omega
    dsimp only [wRefMem]
    rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_left hb1]
    simp [hb1]
  · have hb1f : (wArgs.state + validatorsOffset .minimal + 1 == p.toNat) = false := beq_false_of_ne (Ne.symm hb1)
    rw [hb1f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (((insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
      (0x80001000 + presetTextBytes .minimal) 2)
      0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 indexListFixedOffset) 0x80040000 8).insert
        (wArgs.state + validatorsOffset .minimal) 0xe8#8))[p.toNat]? = some (wRefMem p)
    rw [Std.ExtHashMap.getElem?_insert]
    change (if wArgs.state + validatorsOffset .minimal == p.toNat then some 0xe8#8
      else (insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
        (0x80001000 + presetTextBytes .minimal) 2)
        0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 indexListFixedOffset) 0x80040000 8).get? p.toNat) = some (wRefMem p)
    by_cases hb0 : p.toNat = wArgs.state + validatorsOffset .minimal
    · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 78 := by decide
        simp only [wArgs, validatorsOffset] at hb0
        rw [hsz]; omega
      dsimp only [wRefMem]
      rw [ite_eq_right hnotCode, ite_eq_left hb0]
      simp [hb0]
    · have hb0f : (wArgs.state + validatorsOffset .minimal == p.toNat) = false := beq_false_of_ne (Ne.symm hb0)
      rw [hb0f]
      simp only [Bool.false_eq_true, ↓reduceIte, insertZeros_get, insertCode_get]
      dsimp only [wRefMem]
      rw [ite_eq_right hb0, ite_eq_right hb1]
      have hsz : presetTextBytes .minimal = 78 := by decide
      have hfsz : fetchTextBytes .minimal = 80 := by decide
      have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
      have hisz : indexListFixedOffset = 24 := by decide
      clear hb0 hb1 hb0f hb1f
      simp only [hsz, hfsz, hbsz, hisz] at hp ⊢
      rcases hp with ((hp | hp) | hp) | hp
      · by_cases hlt : p.toNat < 0x80001000 + 78
        · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
          have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 24) := by omega
          have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8) := by omega
          have h4 : ¬(0x80001000 + 78 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78 + 2) := by omega
          have h5 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78 := ⟨hp.1, hlt⟩
          simp [h1, h2, h3, h4, h5]
        · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
          have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 24) := by omega
          have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8) := by omega
          have h4 : 0x80001000 + 78 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78 + 2 := by omega
          have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78) := by omega
          simp [h1, h2, h3, h4, h5]
      · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 24) := by omega
        have h3 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8 := hp
        have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78) := by omega
        simp [h1, h2, h3, h5]
      · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have h2 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 24 := hp
        have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78) := by omega
        simp [h1, h2, h5]
      · have h1 : 0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8 := hp
        have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 78) := by omega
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
  have hicnt : indicesCount wRefMem wArgs = 0 := by
    unfold indicesCount u64At readLE byteAt
    decide
  have hsum0 : sumBalances wRefMem wArgs = 0 := by
    unfold sumBalances; rw [hicnt]; rfl
  have hEnt : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, by unfold Fits; decide, ?_, ?_, ?_⟩
    · rw [hvpart]; decide
    · rw [hvpart]; exact Nat.le_refl _
    · rw [hvpart, hvcnt]; unfold Fits; decide
    · rw [hicnt]; unfold Fits; decide
    · intro k hk; rw [hicnt] at hk; omega
    · intro k₁ k₂ hk₁; rw [hicnt] at hk₁; omega
    · rw [hsum0]; decide
    · unfold Apart; dsimp only [wArgs, beaconStateMinBytes]; omega
    · rw [hvpart, hvcnt]; unfold Apart; dsimp only [wArgs, beaconStateMinBytes]; omega
    · rw [hicnt]; unfold Apart; dsimp only [wArgs, indexListFixedOffset]; omega
  have hBoardW : wEnv.board := by
    refine ⟨wSail_board, fun q hq => ?_⟩
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hfsz : fetchTextBytes .minimal = 80 := by decide
    have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
    have hisz : indexListFixedOffset = 24 := by decide
    rw [hfsz, hbsz, hisz] at hq
    rcases hq with ((hq | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : CodePlaced .minimal wEnv.base wEnv.cpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : presetTextBytes .minimal = 78 := by decide
    have hi' : i < 78 := hsz ▸ hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 78 := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hsub : (wBase + BitVec.ofNat 64 i).toNat - 0x80001000 = i := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    dsimp only [wEnv, wCPU, wRefMem]
    rw [ite_eq_left ⟨hlo, hsz ▸ hhi⟩, hsub]
  have hImgReadW : ∀ q, Within wEnv.base.toNat (fetchTextBytes .minimal) q → wEnv.canRead q 1 = true := by
    intro q hq
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl hq))
  have hv0 : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by decide
  have hImgW : HasImage wEnv ⟨none, .minimal, some .phase0, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨wEnv, wRefMem, wArgs, hEnt, ⟨⟨⟨_, hv0, hImgW⟩, ?_⟩, ⟨_, hv0, rfl, hImgW⟩⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, Lantern.Reference.GetTotalBalance.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs,
        Lantern.Reference.GetTotalBalance.argsList, addr, Lantern.Reference.addr]
  · intro x hx
    simp only [Lantern.Reference.GetTotalBalance.argsList,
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
    have hsz : fetchTextBytes .minimal = 80 := by decide
    simp only [wEnv] at hImg; rw [hwb, hsz] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes .minimal) p ∨
      Within (wArgs.state + validatorsPartOffset wRefMem wArgs) (validatorMemBytes * validatorsCount wRefMem wArgs) p ∨
      Within wArgs.indices (indexListFixedOffset + 8 * indicesCount wRefMem wArgs) p at hp
    rw [hvpart, hvcnt, hicnt] at hp
    rcases hp with hp | hp | hp
    · unfold Within at hp; simp [wArgs] at hp; exact Or.inl (Or.inl (Or.inr hp))
    · unfold Within at hp; omega
    · unfold Within at hp; simp [wArgs] at hp; exact Or.inl (Or.inr hp)
  · intro p hp
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr hp
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_get_total_balance
