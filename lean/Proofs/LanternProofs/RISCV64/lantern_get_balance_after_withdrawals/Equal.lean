import LanternReference.GetBalanceAfterWithdrawals
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_balance_after_withdrawalsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_get_balance_after_withdrawals`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetBalanceAfterWithdrawals.spec` (backed by
`EthLib.Consensus.Transition.Withdrawals.getBalanceAfterWithdrawals`)
across `.mainnet` and `.minimal` presets and forks `capella`..`gloas` on RISC-V (`linux` and `macos`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_balance_after_withdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_balance_after_withdrawals
open Lantern.Reference
open Lantern.Reference.GetBalanceAfterWithdrawals
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetBalanceAfterWithdrawals.spec
abbrev argsList := Lantern.Reference.GetBalanceAfterWithdrawals.argsList

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 102
  | .minimal => 98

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
      if i = 0x0a then 0x85
      else if i = 0x0b then 0xc3
      else if i = 0x10 then 0x63
      else if i = 0x11 then 0x19
      else if i = 0x1c then 0x63
      else if i = 0x1d then 0xe3
      else if i = 0x1e then 0x53
      else if i = 0x1f then 0x04
      else if i = 0x28 then 0xcd
      else if i = 0x29 then 0xb7
      else if i = 0x52 then 0x63
      else if i = 0x53 then 0x68
      else raw
    | .minimal =>
      if i = 0x0a then 0x85
      else if i = 0x0b then 0xc3
      else if i = 0x10 then 0x63
      else if i = 0x11 then 0x19
      else if i = 0x1c then 0x63
      else if i = 0x1d then 0xe1
      else if i = 0x1e then 0x53
      else if i = 0x1f then 0x04
      else if i = 0x28 then 0xcd
      else if i = 0x29 then 0xb7
      else if i = 0x4e then 0x63
      else if i = 0x4f then 0x68
      else raw
  BitVec.ofNat 8 patched.toNat

private theorem relocs_check :
    relocations0 = [
      ⟨0x0a, ".local+0x2a", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x10, ".local+0x22", "R_RISCV_BRANCH"⟩,
      ⟨0x1c, ".local+0x62", "R_RISCV_BRANCH"⟩,
      ⟨0x28, ".local+0xa", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x52, ".local+0x62", "R_RISCV_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0x0a, ".local+0x2a", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x10, ".local+0x22", "R_RISCV_BRANCH"⟩,
      ⟨0x1c, ".local+0x5e", "R_RISCV_BRANCH"⟩,
      ⟨0x28, ".local+0xa", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x4e, ".local+0x5e", "R_RISCV_BRANCH"⟩
    ] ∧
    bytes0.size = 102 ∧ bytes1.size = 98 :=
  ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private def tailOff : Preset → Nat
  | .mainnet => 0x46
  | .minimal => 0x42

private def errOff (p : Preset) : Nat :=
  tailOff p + 0x1c

/-! ### Exact Byte Checks -/

private theorem ch_00 (p : Preset) : lHalf p 0x00 = 0x6198#16 := by cases p <;> decide
private theorem ch_02 (p : Preset) : lHalf p 0x02 = 0x6a1c#16 := by cases p <;> decide
private theorem cw_04 (p : Preset) : lWord p 0x04 = 0x01860813#32 := by cases p <;> decide
private theorem ch_08 (p : Preset) : lHalf p 0x08 = 0x4281#16 := by cases p <;> decide
private theorem ch_0a (p : Preset) : lHalf p 0x0a = 0xc385#16 := by cases p <;> decide
private theorem cw_0c (p : Preset) : lWord p 0x0c = 0x00883303#32 := by cases p <;> decide
private theorem cw_10 (p : Preset) : lWord p 0x10 = 0x00e31963#32 := by cases p <;> decide
private theorem cw_14 (p : Preset) : lWord p 0x14 = 0x02883303#32 := by cases p <;> decide
private theorem cw_18 (p : Preset) : lWord p 0x18 = 0x006283b3#32 := by cases p <;> decide
private theorem mw_1c : lWord .mainnet 0x1c = 0x0453e363#32 := by decide
private theorem nw_1c : lWord .minimal 0x1c = 0x0453e163#32 := by decide
private theorem ch_20 (p : Preset) : lHalf p 0x20 = 0x829e#16 := by cases p <;> decide
private theorem cw_22 (p : Preset) : lWord p 0x22 = 0x03080813#32 := by cases p <;> decide
private theorem ch_26 (p : Preset) : lHalf p 0x26 = 0x17fd#16 := by cases p <;> decide
private theorem ch_28 (p : Preset) : lHalf p 0x28 = 0xb7cd#16 := by cases p <;> decide

private theorem mw_2a : lWord .mainnet 0x2a = 0x000808b7#32 := by decide
private theorem mw_2e : lWord .mainnet 0x2e = 0x14088893#32 := by decide
private theorem mh_32 : lHalf .mainnet 0x32 = 0x98aa#16 := by decide
private theorem mw_34 : lWord .mainnet 0x34 = 0x0008b383#32 := by decide
private theorem mw_38 : lWord .mainnet 0x38 = 0x000808b7#32 := by decide
private theorem mw_3c : lWord .mainnet 0x3c = 0x13888893#32 := by decide
private theorem mh_40 : lHalf .mainnet 0x40 = 0x98aa#16 := by decide
private theorem mw_42 : lWord .mainnet 0x42 = 0x0008b303#32 := by decide

private theorem nh_2a : lHalf .minimal 0x2a = 0x6885#16 := by decide
private theorem nw_2c : lWord .minimal 0x2c = 0x14088893#32 := by decide
private theorem nh_30 : lHalf .minimal 0x30 = 0x98aa#16 := by decide
private theorem nw_32 : lWord .minimal 0x32 = 0x0008b383#32 := by decide
private theorem nh_36 : lHalf .minimal 0x36 = 0x6885#16 := by decide
private theorem nw_38 : lWord .minimal 0x38 = 0x13888893#32 := by decide
private theorem nh_3c : lHalf .minimal 0x3c = 0x98aa#16 := by decide
private theorem nw_3e : lWord .minimal 0x3e = 0x0008b303#32 := by decide

private theorem ch_tl_00 (p : Preset) : lHalf p (tailOff p) = 0x932a#16 := by cases p <;> decide
private theorem cw_tl_02 (p : Preset) : lWord p (tailOff p + 2) = 0x00371393#32 := by cases p <;> decide
private theorem ch_tl_06 (p : Preset) : lHalf p (tailOff p + 6) = 0x931e#16 := by cases p <;> decide
private theorem cw_tl_08 (p : Preset) : lWord p (tailOff p + 8) = 0x00033303#32 := by cases p <;> decide
private theorem cw_tl_0c (p : Preset) : lWord p (tailOff p + 12) = 0x00536863#32 := by cases p <;> decide
private theorem cw_tl_10 (p : Preset) : lWord p (tailOff p + 16) = 0x40530333#32 := by cases p <;> decide
private theorem cw_tl_14 (p : Preset) : lWord p (tailOff p + 20) = 0x0066b023#32 := by cases p <;> decide
private theorem ch_tl_18 (p : Preset) : lHalf p (tailOff p + 24) = 0x4501#16 := by cases p <;> decide
private theorem ch_tl_1a (p : Preset) : lHalf p (tailOff p + 26) = 0x8082#16 := by cases p <;> decide
private theorem ch_err_00 (p : Preset) : lHalf p (errOff p) = 0x4511#16 := by cases p <;> decide
private theorem ch_err_02 (p : Preset) : lHalf p (errOff p + 2) = 0x8082#16 := by cases p <;> decide

private theorem nrvc_04 (p : Preset) : isRVC (lHalf p 0x04) = false := by cases p <;> decide
private theorem nrvc_0c (p : Preset) : isRVC (lHalf p 0x0c) = false := by cases p <;> decide
private theorem nrvc_10 (p : Preset) : isRVC (lHalf p 0x10) = false := by cases p <;> decide
private theorem nrvc_14 (p : Preset) : isRVC (lHalf p 0x14) = false := by cases p <;> decide
private theorem nrvc_18 (p : Preset) : isRVC (lHalf p 0x18) = false := by cases p <;> decide
private theorem nrvc_22 (p : Preset) : isRVC (lHalf p 0x22) = false := by cases p <;> decide
private theorem nrvc_tl_02 (p : Preset) : isRVC (lHalf p (tailOff p + 2)) = false := by cases p <;> decide
private theorem nrvc_tl_08 (p : Preset) : isRVC (lHalf p (tailOff p + 8)) = false := by cases p <;> decide
private theorem nrvc_tl_0c (p : Preset) : isRVC (lHalf p (tailOff p + 12)) = false := by cases p <;> decide
private theorem nrvc_tl_10 (p : Preset) : isRVC (lHalf p (tailOff p + 16)) = false := by cases p <;> decide
private theorem nrvc_tl_14 (p : Preset) : isRVC (lHalf p (tailOff p + 20)) = false := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iCld14    : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev iCld15    : instruction := .Make_instruction_C (.C_LD (2#5, .Cregidx 4#3, .Cregidx 7#3))
private abbrev iAddi16_24 : instruction := .Make_instruction_I (.ITYPE (0x18#12, .Regidx 12#5, .Regidx 16#5, .ADDI))
private abbrev iCli5_0   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))
private abbrev iCbeqz15  : instruction := .Make_instruction_C (.C_BEQZ (0x10#8, .Cregidx 7#3))
private abbrev iLd6_8    : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 16#5, .Regidx 6#5, false, 8))
private abbrev iBne6_14  : instruction := .Make_instruction_B (.BTYPE (0x12#13, .Regidx 14#5, .Regidx 6#5, .BNE))
private abbrev iLd6_40   : instruction := .Make_instruction_L (.LOAD (40#12, .Regidx 16#5, .Regidx 6#5, false, 8))
private abbrev iAdd7_5_6 : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 7#5, .ADD))
private abbrev iBltuErr (p : Preset) : instruction :=
  .Make_instruction_B (.BTYPE ((match p with | .mainnet => 0x46#13 | .minimal => 0x42#13),
    .Regidx 5#5, .Regidx 7#5, .BLTU))
private abbrev iCmv5_7   : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 7#5))
private abbrev iAddi16_48 : instruction := .Make_instruction_I (.ITYPE (0x30#12, .Regidx 16#5, .Regidx 16#5, .ADDI))
private abbrev iCaddi15_m1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev iCjLoop   : instruction := .Make_instruction_C (.C_J (0x7f1#11))

private abbrev iLui17    : instruction := .Make_instruction_U (.UTYPE (0x80#20, .Regidx 17#5, .LUI))
private abbrev iClui17   : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi17 (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17_10 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd7_17   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 7#5, false, 8))
private abbrev iLd6_17   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 6#5, false, 8))

private abbrev iCadd6_10 : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 10#5))
private abbrev iSlli7_14 : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 14#5, .Regidx 7#5, .SLLI))
private abbrev iCadd6_7  : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 7#5))
private abbrev iLd6_6    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 6#5, false, 8))
private abbrev iBltuTail : instruction := .Make_instruction_B (.BTYPE (0x10#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
private abbrev iSub6_6_5 : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, .SUB))
private abbrev iSd6_13   : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 13#5, 8))
private abbrev iCli10_0  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iCli10_4  : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iRet      : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_cld14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6198#16).run m = .ok iCld14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCld14
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cld15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6a1c#16).run m = .ok iCld15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCld15
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi16_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01860813#32).run m = .ok iAddi16_24 m := by
  unfold ext_decode encdec_backwards iAddi16_24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli5_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4281#16).run m = .ok iCli5_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cbeqz15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc385#16).run m = .ok iCbeqz15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCbeqz15
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld6_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00883303#32).run m = .ok iLd6_8 m := by
  unfold ext_decode encdec_backwards iLd6_8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne6_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e31963#32).run m = .ok iBne6_14 m := by
  unfold ext_decode encdec_backwards iBne6_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld6_40 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02883303#32).run m = .ok iLd6_40 m := by
  unfold ext_decode encdec_backwards iLd6_40
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add7_5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x006283b3#32).run m = .ok iAdd7_5_6 m := by
  unfold ext_decode encdec_backwards iAdd7_5_6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_main (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0453e363#32).run m = .ok (iBltuErr .mainnet) m := by
  unfold ext_decode encdec_backwards iBltuErr
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_min (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0453e163#32).run m = .ok (iBltuErr .minimal) m := by
  unfold ext_decode encdec_backwards iBltuErr
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmv5_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x829e#16).run m = .ok iCmv5_7 m := by
  have hne : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv5_7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi16_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03080813#32).run m = .ok iAddi16_48 m := by
  unfold ext_decode encdec_backwards iAddi16_48
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi15_m1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok iCaddi15_m1 m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi15_m1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj_loop (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7cd#16).run m = .ok iCjLoop m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCjLoop
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000808b7#32).run m = .ok iLui17 m := by
  unfold ext_decode encdec_backwards iLui17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok iClui17 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui17
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_140 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14088893#32).run m = .ok (iAddi17 0x140#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_138 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x13888893#32).run m = .ok (iAddi17 0x138#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd17_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd17_10 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd17_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld7_17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b383#32).run m = .ok iLd7_17 m := by
  unfold ext_decode encdec_backwards iLd7_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld6_17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b303#32).run m = .ok iLd6_17 m := by
  unfold ext_decode encdec_backwards iLd6_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd6_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x932a#16).run m = .ok iCadd6_10 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd6_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli7_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00371393#32).run m = .ok iSlli7_14 m := by
  unfold ext_decode encdec_backwards iSlli7_14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd6_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x931e#16).run m = .ok iCadd6_7 m := by
  have hne : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd6_7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld6_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00033303#32).run m = .ok iLd6_6 m := by
  unfold ext_decode encdec_backwards iLd6_6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_tail (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536863#32).run m = .ok iBltuTail m := by
  unfold ext_decode encdec_backwards iBltuTail
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sub6_6_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x40530333#32).run m = .ok iSub6_6_5 m := by
  unfold ext_decode encdec_backwards iSub6_6_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd6_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0066b023#32).run m = .ok iSd6_13 m := by
  unfold ext_decode encdec_backwards iSd6_13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli10_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok iCli10_4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_4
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
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      [{ write := false, address := s.reg 11#5, bytes := 8 }]
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      [{ write := false, address := s.reg 12#5 + 16#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 13#5, 8)) =>
      [{ write := true, address := s.reg 13#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + 16#64))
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
  | .Make_instruction_C (.C_BEQZ (0x10#8, .Cregidx 7#3)) =>
      { s with pc := if s.reg 15#5 = 0#64
          then s.pc + 0x20#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_B (.BTYPE (0x12#13, .Regidx 14#5, .Regidx 6#5, .BNE)) =>
      { s with pc := if s.reg 6#5 ≠ s.reg 14#5
          then s.pc + 0x12#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx 5#5, .Regidx 7#5, .BLTU)) =>
      { s with pc := if (s.reg 7#5).toNat < (s.reg 5#5).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (0x10#13, .Regidx 5#5, .Regidx 6#5, .BLTU)) =>
      { s with pc := if (s.reg 6#5).toNat < (s.reg 5#5).toNat
          then s.pc + 0x10#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 7#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 7#5)
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J (0x7f1#11)) =>
      { s with pc := s.pc + (-0x1e#64 : Addr) }
  | .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 14#5, .Regidx 7#5, .SLLI)) =>
      cpuPut (cpuAdvance s 4) 7#5 (s.reg 14#5 <<< 3)
  | .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 13#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 6#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cld14 (s : CPU) :
    cpuStep s iCld14 = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_cld15 (s : CPU) :
    cpuStep s iCld15 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + 16#64)) := rfl
private theorem cpuStep_lui17 (s : CPU) :
    cpuStep s iLui17 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_clui17 (s : CPU) :
    cpuStep s iClui17 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_addi17 (s : CPU) (imm12 : BitVec 12) :
    cpuStep s (iAddi17 imm12) = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64) := rfl
private theorem cpuStep_cadd17_10 (s : CPU) :
    cpuStep s iCadd17_10 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_ld7_17 (s : CPU) :
    cpuStep s iLd7_17 = cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ld6_17 (s : CPU) :
    cpuStep s iLd6_17 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_addi16_24 (s : CPU) :
    cpuStep s iAddi16_24 = cpuPut (cpuAdvance s 4) 16#5 (s.reg 12#5 + 0x18#64) := rfl
private theorem cpuStep_cli5_0 (s : CPU) :
    cpuStep s iCli5_0 = cpuPut (cpuAdvance s 2) 5#5 0#64 := rfl
private theorem cpuStep_cbeqz15 (s : CPU) :
    cpuStep s iCbeqz15 = { s with pc := if s.reg 15#5 = 0#64 then s.pc + 0x20#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_ld6_8 (s : CPU) :
    cpuStep s iLd6_8 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 16#5 + 8#64)) := rfl
private theorem cpuStep_bne6_14 (s : CPU) :
    cpuStep s iBne6_14 = { s with pc := if s.reg 6#5 ≠ s.reg 14#5 then s.pc + 0x12#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_ld6_40 (s : CPU) :
    cpuStep s iLd6_40 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 16#5 + 40#64)) := rfl
private theorem cpuStep_add7_5_6 (s : CPU) :
    cpuStep s iAdd7_5_6 = cpuPut (cpuAdvance s 4) 7#5 (s.reg 5#5 + s.reg 6#5) := rfl
private theorem cpuStep_bltuErr (s : CPU) (p : Preset) :
    cpuStep s (iBltuErr p) = { s with pc := if (s.reg 7#5).toNat < (s.reg 5#5).toNat
      then s.pc + (match p with | .mainnet => 0x46#64 | .minimal => 0x42#64) else (cpuAdvance s 4).pc } := by
  cases p <;> rfl
private theorem cpuStep_cmv5_7 (s : CPU) :
    cpuStep s iCmv5_7 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 7#5) := rfl
private theorem cpuStep_addi16_48 (s : CPU) :
    cpuStep s iAddi16_48 = cpuPut (cpuAdvance s 4) 16#5 (s.reg 16#5 + 0x30#64) := rfl
private theorem cpuStep_caddi15_m1 (s : CPU) :
    cpuStep s iCaddi15_m1 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + (-1#64 : Addr)) := rfl
private theorem cpuStep_cjLoop (s : CPU) :
    cpuStep s iCjLoop = { s with pc := s.pc + (-0x1e#64 : Addr) } := rfl
private theorem cpuStep_cadd6_10 (s : CPU) :
    cpuStep s iCadd6_10 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + s.reg 10#5) := rfl
private theorem cpuStep_slli7_14 (s : CPU) :
    cpuStep s iSlli7_14 = cpuPut (cpuAdvance s 4) 7#5 (s.reg 14#5 <<< 3) := rfl
private theorem cpuStep_cadd6_7 (s : CPU) :
    cpuStep s iCadd6_7 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + s.reg 7#5) := rfl
private theorem cpuStep_ld6_6 (s : CPU) :
    cpuStep s iLd6_6 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_bltuTail (s : CPU) :
    cpuStep s iBltuTail = { s with pc := if (s.reg 6#5).toNat < (s.reg 5#5).toNat
      then s.pc + 0x10#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_sub6_6_5 (s : CPU) :
    cpuStep s iSub6_6_5 = cpuPut (cpuAdvance s 4) 6#5 (s.reg 6#5 - s.reg 5#5) := rfl
private theorem cpuStep_sd6_13 (s : CPU) :
    cpuStep s iSd6_13 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 6#5) } := rfl
private theorem cpuStep_cli10_0 (s : CPU) :
    cpuStep s iCli10_0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_cli10_4 (s : CPU) :
    cpuStep s iCli10_4 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl
private theorem cpuStep_cbeqz15_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iCbeqz15).reg r = s.reg r := by rw [cpuStep_cbeqz15]; dsimp only [CPU.reg]
private theorem cpuStep_bne6_14_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBne6_14).reg r = s.reg r := by rw [cpuStep_bne6_14]; dsimp only [CPU.reg]
private theorem cpuStep_bltuErr_reg (s : CPU) (p : Preset) (r : BitVec 5) :
    (cpuStep s (iBltuErr p)).reg r = s.reg r := by rw [cpuStep_bltuErr]; dsimp only [CPU.reg]
private theorem cpuStep_cjLoop_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iCjLoop).reg r = s.reg r := by rw [cpuStep_cjLoop]; dsimp only [CPU.reg]
private theorem cpuStep_bltuTail_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBltuTail).reg r = s.reg r := by rw [cpuStep_bltuTail]; dsimp only [CPU.reg]
private theorem cpuStep_sd6_13_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iSd6_13).reg r = s.reg r := by rw [cpuStep_sd6_13]; dsimp only [CPU.reg]; rfl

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
  22 + 10 * withdrawalsCount m a

/-! ## Address, Memory, Alignment, and Filter Helpers -/

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem cpuPut_mem (s : CPU) (d : Reg) (v : Addr) : (cpuPut s d v).mem = s.mem := by
  simp only [cpuPut, writeRegCpu]; split <;> rfl
private theorem cpuPut_pc (s : CPU) (d : Reg) (v : Addr) : (cpuPut s d v).pc = s.pc := by
  simp only [cpuPut, writeRegCpu]; split <;> rfl

private theorem cpuAdvance_mem (s : CPU) (k : Nat) : (cpuAdvance s k).mem = s.mem := rfl
private theorem cpuAdvance_reg (s : CPU) (k : Nat) (r : Reg) : (cpuAdvance s k).reg r = s.reg r := rfl
private theorem cpuAdvance_pc (s : CPU) (k : Nat) : (cpuAdvance s k).pc = s.pc + BitVec.ofNat 64 k := rfl

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧
    BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧
    BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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
    by_cases hi1 : i < w1 <;> simp [hi1]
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
  rw [had, h0, h1]; rfl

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
  rw [had1, had2, had3, h0, h1, h2, h3]; rfl

private theorem code_canReadSpan {canRead : Addr → Nat → Bool} {base : Addr} {textBytes : Nat}
    (him : ∀ q, Within base.toNat textBytes q → canRead q 1 = true)
    (hwin : RAMWindow base textBytes) {off n : Nat} (hle : off + n ≤ textBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  unfold Within
  have hno := hwin.noWrap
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
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem pc_step (base : Addr) (off k : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem pc_sub_1e (base : Addr) :
    (base + 0x28#64) + (-0x1e#64 : Addr) = base + 0x0a#64 := by
  bv_omega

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
  unfold Fits at hfit; unfold Within at hp
  refine ⟨p.toNat - a, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [addr_add_nat a (p.toNat - a) (by omega)]
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a + (p.toNat - a) < 2 ^ 64)]
  omega

private theorem balances_offset_fits (p : Preset) :
    balancesOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem balances_count_offset_fits (p : Preset) :
    balancesOffset p + 8 + 8 ≤ beaconStateMinBytes p := by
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

private theorem fits_val_idx (a : Args) (hfit : Fits a.validator_index 8) :
    Fits a.validator_index 8 := hfit

private theorem within_val_idx (a : Args) (hfit : Fits a.validator_index 8) (j : Nat) (hj : j < 8) :
    Within a.validator_index 8 (addr a.validator_index + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.validator_index = a.validator_index + 0 from (Nat.add_zero _).symm]
  exact addr_within_sub (base := a.validator_index) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem fits_wdr_cnt (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem within_wdr_cnt (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals) (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold withdrawalsBytes at hfit
  exact addr_within_sub (base := a.withdrawals) (off := 16) (j := j)
    (len := withdrawalsBytes m a.withdrawals) hfit (by unfold withdrawalsBytes; omega) hj

private theorem fits_wdr_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {idx foff : Nat} (hidx : idx < withdrawalsCount m a) (hfoff : foff + 8 ≤ withdrawalStride) :
    Fits (withdrawalAddr a idx + foff) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit
  unfold withdrawalAddr withdrawalsCount listCount withdrawalStride at *
  have hm : 48 * (idx + 1) ≤ 48 * u64At m (a.withdrawals + 16) := Nat.mul_le_mul_left 48 hidx
  rw [Nat.mul_succ] at hm; omega

private theorem within_wdr_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {idx foff : Nat} (hidx : idx < withdrawalsCount m a) (hfoff : foff + 8 ≤ withdrawalStride)
    (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (withdrawalAddr a idx + foff) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold withdrawalsBytes at hfit
  unfold withdrawalAddr withdrawalsCount listCount withdrawalStride at *
  have hm : 48 * (idx + 1) ≤ 48 * u64At m (a.withdrawals + 16) := Nat.mul_le_mul_left 48 hidx
  rw [Nat.mul_succ] at hm
  rw [show a.withdrawals + 24 + idx * 48 + foff = a.withdrawals + (24 + idx * 48 + foff) from by omega]
  exact addr_within_sub (base := a.withdrawals) (off := 24 + idx * 48 + foff) (j := j)
    (len := withdrawalsBytes m a.withdrawals) hfit (by unfold withdrawalsBytes listCount withdrawalStride; omega) hj

private theorem fits_bal_elem (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    (hlt : targetValidatorIndex m a < balancesCount m a) :
    Fits (balanceAddr m a (targetValidatorIndex m a)) 8 := by
  unfold Fits balanceAddr at *
  have hm : 8 * (targetValidatorIndex m a + 1) ≤ 8 * balancesCount m a := Nat.mul_le_mul_left 8 hlt
  rw [Nat.mul_succ] at hm; omega

private theorem within_bal_elem (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    (hlt : targetValidatorIndex m a < balancesCount m a) (j : Nat) (hj : j < 8) :
    Within (a.state + balancesPartOffset m a) (8 * balancesCount m a)
      (addr (balanceAddr m a (targetValidatorIndex m a)) + BitVec.ofNat 64 j) := by
  unfold Fits balanceAddr at *
  have hm : 8 * (targetValidatorIndex m a + 1) ≤ 8 * balancesCount m a := Nat.mul_le_mul_left 8 hlt
  rw [Nat.mul_succ] at hm
  exact addr_within_sub (base := a.state + balancesPartOffset m a) (off := 8 * targetValidatorIndex m a)
    (j := j) (len := 8 * balancesCount m a) hfit (by omega) hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.out = a.out + 0 from (Nat.add_zero a.out).symm]
  exact addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr b + BitVec.ofNat 64 j) = m₂ (addr b + BitVec.ofNat 64 j)) :
    u64At m₁ b = u64At m₂ b := by
  change readLE m₁ b 8 = readLE m₂ b 8
  have hgen : ∀ w ≤ 8, ∀ off : Nat,
      (∀ j < w, m₁ (addr (b + off) + BitVec.ofNat 64 j) = m₂ (addr (b + off) + BitVec.ofNat 64 j)) →
      readLE m₁ (b + off) w = readLE m₂ (b + off) w := by
    intro w; induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [BitVec.add_zero] at h0
      have hb : byteAt m₁ (b + off) = byteAt m₂ (b + off) := by unfold byteAt; rw [h0]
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

private theorem step_lui17 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes .mainnet) (hev : off % 2 = 0)
    (hw : lWord .mainnet off = 0x000808b7#32) (hnrvc : isRVC (lHalf .mainnet off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iLui17) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui17) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x000808b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iLui17).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x80000#64) := by
    simpa [iLui17] using exec_UTYPE_LUI next 0x80#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iLui17 17#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x000808b7#32 hread4 hnrvc' iLui17 (dec_lui17 m hboard) hret, hb', hag'⟩

private theorem step_clui17 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes .minimal) (hev : off % 2 = 0)
    (hw : lHalf .minimal off = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iClui17) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iClui17) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm20 : BitVec 20 := (1#6 : BitVec 6).signExtend 20
  let exp : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui17).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iClui17, exp, imm20]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : (imm20 +++ 0#12).signExtend 64 = 0x1000#64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, himm] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui17 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) iClui17 (dec_clui17 m hboard) hret, hb', hag'⟩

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

private theorem step_r_add_sub {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (rs2 rs1 rd : Reg) (op : rop) (hop : op = .ADD ∨ op = .SUB)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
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
  rcases hop with rfl | rfl
  · have hexec : (executeSupported ins).run next =
        .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + s.reg rs2)) := by
      simpa [ins] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .ADD
    obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
    exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩
  · have hexec : (executeSupported ins).run next =
        .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 - s.reg rs2)) := by
      simpa [ins] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .SUB
    obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
    exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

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
    have he := execute_LOAD8_RAM next s rs1 rd imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin hal hspan
    simpa [ins] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_cld14 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x6198#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 11#5) 8)
    (hal : (s.reg 11#5).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 11#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCld14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCld14) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x6198#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCld14).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have himm0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 11#5))) := by
    have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
      simpa [himm0] using hwin
    have hal' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      simpa [himm0] using hal
    have hspan' : canReadSpan canRead (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
      simpa [himm0] using hspan
    have he := execute_LOAD8_RAM next s 11#5 14#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin' hal' hspan'
    simpa [exp, himm0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCld14 exp 14#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6198#16 hread2 (by decide) iCld14 (dec_cld14 m hboard) hret, hb', hag'⟩

private theorem step_cld15 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x6a1c#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 12#5 + 16#64) 8)
    (hal : (s.reg 12#5 + 16#64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 12#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCld15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCld15) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x6a1c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 12#5, .Regidx 15#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCld15).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have himm16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 12#5 + 16#64))) := by
    have he := execute_LOAD8_RAM next s 12#5 15#5 16#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (himm16 ▸ hwin) (himm16 ▸ hal) (himm16 ▸ hspan)
    simpa [exp, himm16] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCld15 exp 15#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6a1c#16 hread2 (by decide) iCld15 (dec_cld15 m hboard) hret, hb', hag'⟩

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
    dsimp only at he; rw [hz, BitVec.zero_add, himm] at he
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
    rw [himm] at he; simpa [exp] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_slli7_14 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00371393#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iSlli7_14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSlli7_14) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00371393#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iSlli7_14).run next =
      .ok (.Retire_Success ()) (writeGpr next 7#5 (s.reg 14#5 <<< 3)) := by
    simpa [iSlli7_14] using exec_SHIFTIOP next s (hagree.regs.next pc') 3#6 14#5 7#5 .SLLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iSlli7_14 7#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00371393#32 hread4 hnrvc' iSlli7_14 (dec_slli7_14 m hboard) hret, hb', hag'⟩

private theorem step_cbeqz15 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xc385#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCbeqz15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCbeqz15) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xc385#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm9 : BitVec 9 := (0x10#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 15#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCbeqz15).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iCbeqz15, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 0x20#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 = 0#64) then setNextPC next (s.pc + 0x20#64) else next) := by
    have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 15#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 15#5 = 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 iCbeqz15 exp (decide (s.reg 15#5 = 0#64)) (s.pc + 0x20#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 15#5 = 0#64) = true then s.pc + 0x20#64 else pc' } = cpuStep s iCbeqz15 := by
    rw [cpuStep_cbeqz15]
    by_cases hc : s.reg 15#5 = 0#64 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xc385#16 hread2 (by decide) iCbeqz15 (dec_cbeqz15 m hboard) hret, hb', hag'⟩

private theorem step_bne6_14 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00e31963#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBne6_14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBne6_14) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00e31963#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (0x12#13 : BitVec 13).signExtend 64 = 0x12#64 := by decide
  have himm2 : ((0x12#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBne6_14).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 6#5 ≠ s.reg 14#5) = true then setNextPC next (s.pc + 0x12#64) else next) := by
    have he := run_BTYPE_BNE next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 6#5 14#5 0x12#13 himm2 hm2
    rw [himm] at he
    by_cases hc : s.reg 6#5 ≠ s.reg 14#5
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBne6_14 (decide (s.reg 6#5 ≠ s.reg 14#5)) (s.pc + 0x12#64) hexec
  have hcpu : { s with pc := if decide (s.reg 6#5 ≠ s.reg 14#5) = true then s.pc + 0x12#64 else pc' } = cpuStep s iBne6_14 := by
    rw [cpuStep_bne6_14]
    by_cases hc : s.reg 6#5 ≠ s.reg 14#5 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00e31963#32 hread4 hnrvc' iBne6_14 (dec_bne6_14 m hboard) hret, hb', hag'⟩

private theorem step_bltuErr_main {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes .mainnet) (hev : off % 2 = 0)
    (hw : lWord .mainnet off = 0x0453e363#32) (hnrvc : isRVC (lHalf .mainnet off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iBltuErr .mainnet)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBltuErr .mainnet)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0453e363#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (0x46#13 : BitVec 13).signExtend 64 = 0x46#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (0x46#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have hsum2 : (s.pc + (0x46#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
      rw [himm, BitVec.toNat_add, show (0x46#64 : Addr).toNat = 0x46 from rfl,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    have hb : (s.pc + (0x46#13 : BitVec 13).signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hsum2]; rfl
    exact congrArg BitVec.ofBool hb
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 0x46#13 5#5 7#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported (iBltuErr .mainnet)).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC next (s.pc + 0x46#64) else next) := by
    simpa [iBltuErr, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 (iBltuErr .mainnet)
      (decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat)) (s.pc + 0x46#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat) = true
        then s.pc + 0x46#64 else pc' } = cpuStep s (iBltuErr .mainnet) := by
    rw [cpuStep_bltuErr]
    by_cases hcmp : (s.reg 7#5).toNat < (s.reg 5#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0453e363#32 hread4 hnrvc' (iBltuErr .mainnet) (dec_bltu_main m hboard) hret, hb', hag'⟩

private theorem step_bltuErr_min {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes .minimal) (hev : off % 2 = 0)
    (hw : lWord .minimal off = 0x0453e163#32) (hnrvc : isRVC (lHalf .minimal off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iBltuErr .minimal)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBltuErr .minimal)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0453e163#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (0x42#13 : BitVec 13).signExtend 64 = 0x42#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (0x42#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have hsum2 : (s.pc + (0x42#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
      rw [himm, BitVec.toNat_add, show (0x42#64 : Addr).toNat = 0x42 from rfl,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    have hb : (s.pc + (0x42#13 : BitVec 13).signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hsum2]; rfl
    exact congrArg BitVec.ofBool hb
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 0x42#13 5#5 7#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported (iBltuErr .minimal)).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC next (s.pc + 0x42#64) else next) := by
    simpa [iBltuErr, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 (iBltuErr .minimal)
      (decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat)) (s.pc + 0x42#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat) = true
        then s.pc + 0x42#64 else pc' } = cpuStep s (iBltuErr .minimal) := by
    rw [cpuStep_bltuErr]
    by_cases hcmp : (s.reg 7#5).toNat < (s.reg 5#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0453e163#32 hread4 hnrvc' (iBltuErr .minimal) (dec_bltu_min m hboard) hret, hb', hag'⟩

private theorem step_bltuTail {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00536863#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltuTail) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltuTail) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00536863#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (0x10#13 : BitVec 13).signExtend 64 = 0x10#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (0x10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have hsum2 : (s.pc + (0x10#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
      rw [himm, BitVec.toNat_add, show (0x10#64 : Addr).toNat = 16 from rfl,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    have hb : (s.pc + (0x10#13 : BitVec 13).signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hsum2]; rfl
    exact congrArg BitVec.ofBool hb
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 0x10#13 5#5 6#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported iBltuTail).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC next (s.pc + 0x10#64) else next) := by
    simpa [iBltuTail, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltuTail
      (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat)) (s.pc + 0x10#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true
        then s.pc + 0x10#64 else pc' } = cpuStep s iBltuTail := by
    rw [cpuStep_bltuTail]
    by_cases hcmp : (s.reg 6#5).toNat < (s.reg 5#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00536863#32 hread4 hnrvc' iBltuTail (dec_bltu_tail m hboard) hret, hb', hag'⟩

private theorem step_cmv5_7 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x829e#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCmv5_7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv5_7) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x829e#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 7#5, zreg, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv5_7).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 7#5)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') 7#5 0#5 5#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCmv5_7 exp 5#5 (s.reg 7#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x829e#16 hread2 (by decide) iCmv5_7 (dec_cmv5_7 m hboard) hret, hb', hag'⟩

private theorem step_cjLoop {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xb7cd#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCjLoop) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCjLoop) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7cd#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f1#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCjLoop).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-0x1e#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCjLoop exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7cd#16 hread2 (by decide) iCjLoop (dec_cj_loop m hboard) hret, hb', hag'⟩

private theorem step_sd6_13 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0066b023#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha13 : s.reg 13#5 = addr a.out)
    (hfit : Fits a.out 8) (hal : a.out % 8 = 0)
    (hwin : RAMWindow (addr a.out) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd6_13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd6_13) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0066b023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [h0, BitVec.add_zero, ha13]
  have hal_a : (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.out < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 6#5 13#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd6_13) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0066b023#32 hread4 hnrvc' iSd6_13 (dec_sd6_13 m hboard) hret, hb', hag'⟩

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

/-! ## Expected Accesses, Step Counts, and Trace Predicates -/

def expectedLoopAccesses (m : Lantern.Reference.Memory) (a : Args)
    (acc rem idx : Nat) : List DataAccess :=
  match rem with
  | 0 => []
  | rem' + 1 =>
    let valAcc : DataAccess := ⟨false, addr (withdrawalAddr a idx + 8), 8⟩
    let amtAcc : DataAccess := ⟨false, addr (withdrawalAddr a idx + 40), 8⟩
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        valAcc :: amtAcc :: expectedLoopAccesses m a sum rem' (idx + 1)
      else
        [valAcc, amtAcc]
    else
      valAcc :: expectedLoopAccesses m a acc rem' (idx + 1)

def expectedLoopSteps (m : Lantern.Reference.Memory) (a : Args)
    (acc rem idx : Nat) : Nat :=
  match rem with
  | 0 => 1
  | rem' + 1 =>
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        10 + expectedLoopSteps m a sum rem' (idx + 1)
      else
        8
    else
      6 + expectedLoopSteps m a acc rem' (idx + 1)

def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let pre : List DataAccess :=
    [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩]
  let loop := expectedLoopAccesses m a 0 (withdrawalsCount m a) 0
  match expectedWithdrawn m a with
  | .error _ => pre ++ loop
  | .ok w =>
    let tailBase : List DataAccess :=
      [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
       ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
       ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩]
    if w ≤ targetBalance m a then
      pre ++ loop ++ tailBase ++ [⟨true, addr a.out, 8⟩]
    else
      pre ++ loop ++ tailBase

def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let pre := 4
  let loop := expectedLoopSteps m a 0 (withdrawalsCount m a) 0
  match expectedWithdrawn m a with
  | .error _ => pre + loop
  | .ok w =>
    if w ≤ targetBalance m a then
      pre + loop + 17
    else
      pre + loop + 15

private theorem expectedLoopSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    ∀ (rem acc idx : Nat), expectedLoopSteps m a acc rem idx ≤ 1 + 10 * rem := by
  intro rem
  induction rem with
  | zero => intro acc idx; simp [expectedLoopSteps]
  | succ rem' ih =>
    intro acc idx
    unfold expectedLoopSteps
    split
    · dsimp only; split
      · have := ih (acc + withdrawalAmount m a idx) (idx + 1); omega
      · omega
    · have := ih acc (idx + 1); omega

private theorem expectedSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  have hlb := expectedLoopSteps_bound m a (withdrawalsCount m a) 0 0
  unfold expectedSteps stepBound
  cases hexp : expectedWithdrawn m a with
  | error _ => dsimp only; omega
  | ok w => by_cases hle : w ≤ targetBalance m a <;> simp [hle] <;> omega

private theorem bal_addr_eq (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    (hlt : targetValidatorIndex m a < balancesCount m a) :
    addr (balancesPartOffset m a) + addr a.state + (BitVec.ofNat 64 (targetValidatorIndex m a) <<< 3) =
      addr (balanceAddr m a (targetValidatorIndex m a)) := by
  have hvi_lt := GetBalanceAfterWithdrawals.u64At_lt m a.validator_index
  change targetValidatorIndex m a < 2 ^ 64 at hvi_lt
  have hfit_bal := fits_bal_elem m a hfit_part hlt
  unfold Fits balanceAddr at *
  have hshl : (BitVec.ofNat 64 (targetValidatorIndex m a) <<< 3).toNat = 8 * targetValidatorIndex m a := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvi_lt, Nat.shiftLeft_eq]
    have hmul : targetValidatorIndex m a * 2 ^ 3 = 8 * targetValidatorIndex m a := by omega
    rw [hmul]
    exact Nat.mod_eq_of_lt (by
      have hm : 8 * (targetValidatorIndex m a + 1) ≤ 8 * balancesCount m a := Nat.mul_le_mul_left 8 hlt
      rw [Nat.mul_succ] at hm; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, hshl]
  have hbo_lt : balancesPartOffset m a < 2 ^ 64 := by omega
  have hst_lt : a.state < 2 ^ 64 := by omega
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbo_lt, Nat.mod_eq_of_lt hst_lt]
  rw [Nat.mod_eq_of_lt (by omega : balancesPartOffset m a + a.state < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : balancesPartOffset m a + a.state + 8 * targetValidatorIndex m a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.state + balancesPartOffset m a + 8 * targetValidatorIndex m a < 2 ^ 64)]
  omega

private theorem step_err_tail {canRead : Addr → Nat → Bool}
    (p : Preset) (base : Addr) (ra : Addr) (hra : ra.toNat % 2 = 0)
    (hpl : CodePlaced p base m)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (sail0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees canRead sail0 s0)
    (hpc0 : s0.pc = base + BitVec.ofNat 64 (errOff p))
    (hmem0 : s0.mem = m)
    (hra0 : s0.reg 1#5 = ra) :
    ∃ fSail fCpu evs, SailWalk canRead sail0 s0 fSail fCpu evs ∧
      fCpu.pc = ra ∧ fCpu.mem = m ∧ fCpu.reg 10#5 = 4#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      evs.flatMap Event.accesses = [] ∧ evs.length = 2 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = s0.reg 2#5) := by
  have hoff_e0 : errOff p + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hoff_e1 : errOff p + 2 + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hev_e0 : (errOff p) % 2 = 0 := by cases p <;> decide
  have hev_e1 : (errOff p + 2) % 2 = 0 := by cases p <;> decide
  -- e0: c.li a0, 4
  obtain ⟨sail1, hst1, hb1, hag1⟩ :=
    step_c_li p sail0 s0 base (errOff p) hoff_e0 hev_e0 0x4511#16 (ch_err_00 p) (by decide)
      4#6 10#5 (dec_cli10_4 sail0 hb0) hb0 hag0 (hmem0 ▸ hpl) him hpc0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iCli10_4 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (errOff p + 2) := by
    rw [hs1, cpuStep_cli10_4, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_step base _ 2
  have hs1_mem : s1.mem = m := by rw [hs1, cpuStep_cli10_4, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by
    rw [hs1, cpuStep_cli10_4, cpuPut_reg_ne _ (by decide) (by decide) _, cpuAdvance_reg]
  have hs1_ra : s1.reg 1#5 = ra := by
    rw [hs1, cpuStep_cli10_4, cpuPut_reg_ne _ (by decide) (by decide) _, cpuAdvance_reg, hra0]
  have hs1_x10 : s1.reg 10#5 = 4#64 := by
    rw [hs1, cpuStep_cli10_4, cpuPut_reg_eq _ (by decide)]
  -- e1: ret
  obtain ⟨sail2, hst2, hb2, hag2⟩ :=
    step_ret p sail1 s1 base (errOff p + 2) hoff_e1 hev_e1 (ch_err_02 p)
      hb1 hag1 (hs1_mem ▸ hpl) him hs1_pc (hs1_ra ▸ hra)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iRet := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pc : s2.pc = ra := by
    rw [hs2, cpuStep_ret, hs1_ra, mask1_eq_of_even _ hra]
  have hs2_mem : s2.mem = m := by rw [hs2, cpuStep_ret, hs1_mem]
  have hs2_x10 : s2.reg 10#5 = 4#64 := by rw [hs2, cpuStep_ret]; exact hs1_x10
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hn0, _, _, _, hn10, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs2, cpuStep_ret]
    change s1.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)
    rw [hs1, cpuStep_cli10_4, cpuPut_reg_ne _ hn0 hn10 _, cpuAdvance_reg]
  let ev0 : Event := { pc := s0.pc, sp := s0.reg 2#5, accesses := dataAccessesAt s0 iCli10_4, target := none }
  let ev1 : Event := { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 iRet, target := none }
  have hw2 : SailWalk canRead sail1 s1 sail2 s2 [ev1] :=
    .last rfl hst2 hs2 hag2
  have hw0 : SailWalk canRead sail0 s0 sail2 s2 [ev0, ev1] :=
    .step rfl hst1 hs1 hag1 hw2
  refine ⟨sail2, s2, [ev0, ev1], hw0, hs2_pc, hs2_mem, hs2_x10, hs2_pres, ?_, rfl, ?_⟩
  · simp [ev0, ev1, dataAccessesAt]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hs1_sp⟩

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {sum : Nat} (hsum_lt : sum < 2 ^ 64)
    (sailT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard sailT) (hagT : StateAgrees e.canRead sailT sT)
    (hpcT : sT.pc = e.base + 0x2a#64)
    (hmemT : sT.mem = e.cpu.mem)
    (ha10 : sT.reg 10#5 = addr a.state)
    (ha13 : sT.reg 13#5 = addr a.out)
    (ha14 : sT.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a))
    (ht0 : sT.reg 5#5 = BitVec.ofNat 64 sum)
    (hra : sT.reg 1#5 = e.cpu.reg 1#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu evs, SailWalk e.canRead sailT sT fSail fCpu evs ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (sum ≤ targetBalance m a →
        fCpu.reg 10#5 = 0#64 ∧
        fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) ∧
        evs.flatMap Event.accesses =
          [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
           ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
           ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
           ⟨true, addr a.out, 8⟩] ∧
        evs.length = 17) ∧
      (targetBalance m a < sum →
        fCpu.reg 10#5 = 4#64 ∧
        fCpu.mem = e.cpu.mem ∧
        evs.flatMap Event.accesses =
          [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
           ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
           ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
        evs.length = 15) ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  have hfix' := hfix
  obtain ⟨v, _, hvp, hvImg⟩ := hfix'
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    (hvImg.2.2.2.1 ▸ hadm.board).2
  have hmem_m := hadm.memory
  have hrp := hadm.readPerm
  have hwp := hadm.writePerm
  obtain ⟨hst8, hfit_st, hpo8, _, hfit_bal, _, _, hlt_bal, _, _, hal_out_tup, hfit_out, _⟩ := hent
  have hsp_eq : sT.reg 2#5 = e.cpu.reg 2#5 := hpres 2 (by decide)
  have hbo_off_lt := balances_offset_fits a.preset
  have hbc_off_lt := balances_count_offset_fits a.preset
  have hfit_bo := fits_state_field a hfit_st (balancesOffset a.preset) hbo_off_lt
  have hfit_bc := fits_state_field a hfit_st (balancesOffset a.preset + 8) hbc_off_lt
  have hfit_bal_e := fits_bal_elem m a hfit_bal hlt_bal
  have hwin_bo : RAMWindow (addr (a.state + balancesOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_bo (fun j hj => hrp _ (Or.inl (within_state_field a hfit_st _ hbo_off_lt j hj)))
  have hwin_bc : RAMWindow (addr (a.state + balancesOffset a.preset + 8)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_bc (fun j hj => hrp _ (Or.inl (within_state_field a hfit_st _ hbc_off_lt j hj)))
  have hwin_bal : RAMWindow (addr (balanceAddr m a (targetValidatorIndex m a))) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_bal_e (fun j hj => hrp _ (Or.inr (Or.inl (within_bal_elem m a hfit_bal hlt_bal j hj))))
  have hwin_out : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_out (fun j hj => (hwp _ (within_out a hfit_out j hj)).1)
  have hspan_bo : canReadSpan e.canRead (addr (a.state + balancesOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inl (within_state_field a hfit_st _ hbo_off_lt j hj)))
  have hspan_bc : canReadSpan e.canRead (addr (a.state + balancesOffset a.preset + 8)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inl (within_state_field a hfit_st _ hbc_off_lt j hj)))
  have hspan_bal : canReadSpan e.canRead (addr (balanceAddr m a (targetValidatorIndex m a))) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inr (Or.inl (within_bal_elem m a hfit_bal hlt_bal j hj))))
  have hval_bo : read64Mem e.cpu.mem (addr (a.state + balancesOffset a.preset)) = addr (balancesPartOffset m a) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_bo]; rfl
  have hval_bc : read64Mem e.cpu.mem (addr (a.state + balancesOffset a.preset + 8)) =
      BitVec.ofNat 64 (balancesCount m a) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    have hfit_bc' : Fits (a.state + balancesOffset a.preset + 8) 8 := by
      unfold Fits at hfit_bc ⊢; omega
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_bc']; rfl
  have hval_bal : read64Mem e.cpu.mem (addr (balanceAddr m a (targetValidatorIndex m a))) =
      BitVec.ofNat 64 (targetBalance m a) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_bal_e]; rfl
  have hal_bo : (addr (a.state + balancesOffset a.preset)).toNat % 8 = 0 := by
    -- hst8 bound above
    have hoff8 : balancesOffset a.preset % 8 = 0 := by cases a.preset <;> decide
    unfold Fits at hfit_bo
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.state + balancesOffset a.preset < 2 ^ 64)]; omega
  have hal_bc : (addr (a.state + balancesOffset a.preset + 8)).toNat % 8 = 0 := by
    -- hst8 bound above
    have hoff8 : balancesOffset a.preset % 8 = 0 := by cases a.preset <;> decide
    unfold Fits at hfit_bc
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.state + balancesOffset a.preset + 8 < 2 ^ 64)]; omega
  have hal_bal : (addr (balanceAddr m a (targetValidatorIndex m a))).toNat % 8 = 0 := by
    -- hst8 bound above
    -- hpo8 bound above
    unfold Fits at hfit_bal_e; unfold balanceAddr at hfit_bal_e ⊢
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.state + balancesPartOffset m a + 8 * targetValidatorIndex m a < 2 ^ 64)]; omega
  have hal_out : a.out % 8 = 0 := hal_out_tup
  have hea_bo : BitVec.ofNat 64 (balancesOffset a.preset) + addr a.state =
      addr (a.state + balancesOffset a.preset) := by
    unfold Fits at hfit_bo
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : balancesOffset a.preset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : balancesOffset a.preset + a.state < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.state + balancesOffset a.preset < 2 ^ 64)]
    omega
  have hea_bc : BitVec.ofNat 64 (balancesOffset a.preset + 8) + addr a.state =
      addr (a.state + balancesOffset a.preset + 8) := by
    unfold Fits at hfit_bc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : balancesOffset a.preset + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : balancesOffset a.preset + 8 + a.state < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.state + balancesOffset a.preset + 8 < 2 ^ 64)]
    omega
  -- Shared post-PART tail starting at `tailOff a.preset` (`0x46` mainnet / `0x42` minimal)
  have hshared : ∀ (sailP : SailMachine) (sP : CPU),
      ScalarBoard sailP → StateAgrees e.canRead sailP sP →
      sP.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) →
      sP.mem = e.cpu.mem →
      sP.reg 1#5 = e.cpu.reg 1#5 →
      sP.reg 2#5 = e.cpu.reg 2#5 →
      sP.reg 5#5 = BitVec.ofNat 64 sum →
      sP.reg 6#5 = addr (balancesPartOffset m a) →
      sP.reg 10#5 = addr a.state →
      sP.reg 13#5 = addr a.out →
      sP.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailP sP fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (sum ≤ targetBalance m a →
          fCpu.reg 10#5 = 0#64 ∧
          fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) ∧
          evs.flatMap Event.accesses =
            [⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩, ⟨true, addr a.out, 8⟩] ∧
          evs.length = 9) ∧
        (targetBalance m a < sum →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses =
            [⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
          evs.length = 7) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
    intro sailP sP hbP hagP hpcP hmemP hraP hspP hP5 hP6 hP10 hP13 hP14 hpresP
    have hlt_0 : tailOff a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_2 : tailOff a.preset + 2 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_6 : tailOff a.preset + 6 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_8 : tailOff a.preset + 8 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_c : tailOff a.preset + 12 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_10 : tailOff a.preset + 16 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_14 : tailOff a.preset + 20 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_18 : tailOff a.preset + 24 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hlt_1a : tailOff a.preset + 26 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev_t : tailOff a.preset % 2 = 0 := by cases a.preset <;> decide
    -- t0: c.add x6, x10
    obtain ⟨sailT1, hstT1, hbT1, hagT1⟩ :=
      step_c_add a.preset sailP sP e.base (tailOff a.preset) hlt_0 hev_t 0x932a#16 (ch_tl_00 a.preset) (by decide)
        6#5 10#5 (dec_cadd6_10 sailP hbP) hbP hagP (hmemP ▸ hpl) him hpcP
    obtain ⟨sT1, hsT1⟩ : ∃ sT1, sT1 = cpuStep sP iCadd6_10 := ⟨_, rfl⟩
    rw [← hsT1] at hagT1
    have hsT1_pc : sT1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 2) := by
      rw [hsT1, cpuStep_cadd6_10, cpuPut_pc, cpuAdvance_pc, hpcP]; exact pc_step e.base _ 2
    have hsT1_mem : sT1.mem = e.cpu.mem := by rw [hsT1, cpuStep_cadd6_10, cpuPut_mem, cpuAdvance_mem, hmemP]
    have hsT1_6 : sT1.reg 6#5 = addr (balancesPartOffset m a) + addr a.state := by
      rw [hsT1, cpuStep_cadd6_10, cpuPut_reg_eq _ (by decide), hP6, hP10]
    have hsT1_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → sT1.reg r = sP.reg r := by
      intro r h0 h6; rw [hsT1, cpuStep_cadd6_10]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
    -- t1: slli x7, x14, 3
    obtain ⟨sailT2, hstT2, hbT2, hagT2⟩ :=
      step_slli7_14 a.preset sailT1 sT1 e.base (tailOff a.preset + 2) hlt_2 (by omega)
        (cw_tl_02 a.preset) (nrvc_tl_02 a.preset)
        hbT1 hagT1 (hsT1_mem ▸ hpl) him hsT1_pc
    obtain ⟨sT2, hsT2⟩ : ∃ sT2, sT2 = cpuStep sT1 iSlli7_14 := ⟨_, rfl⟩
    rw [← hsT2] at hagT2
    have hsT2_pc : sT2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 6) := by
      rw [hsT2, cpuStep_slli7_14, cpuPut_pc, cpuAdvance_pc, hsT1_pc]; exact pc_step e.base _ 4
    have hsT2_mem : sT2.mem = e.cpu.mem := by rw [hsT2, cpuStep_slli7_14, cpuPut_mem, cpuAdvance_mem, hsT1_mem]
    have hsT2_7 : sT2.reg 7#5 = BitVec.ofNat 64 (targetValidatorIndex m a) <<< 3 := by
      rw [hsT2, cpuStep_slli7_14, cpuPut_reg_eq _ (by decide), hsT1_ne 14#5 (by decide) (by decide), hP14]
    have hsT2_ne : ∀ r, r ≠ 0#5 → r ≠ 7#5 → sT2.reg r = sT1.reg r := by
      intro r h0 h7; rw [hsT2, cpuStep_slli7_14]; rw [cpuPut_reg_ne _ h0 h7 _, cpuAdvance_reg]
    -- t2: c.add x6, x7
    obtain ⟨sailT3, hstT3, hbT3, hagT3⟩ :=
      step_c_add a.preset sailT2 sT2 e.base (tailOff a.preset + 6) hlt_6 (by omega)
        0x931e#16 (ch_tl_06 a.preset) (by decide)
        6#5 7#5 (dec_cadd6_7 sailT2 hbT2) hbT2 hagT2 (hsT2_mem ▸ hpl) him hsT2_pc
    obtain ⟨sT3, hsT3⟩ : ∃ sT3, sT3 = cpuStep sT2 iCadd6_7 := ⟨_, rfl⟩
    rw [← hsT3] at hagT3
    have hsT3_pc : sT3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
      rw [hsT3, cpuStep_cadd6_7, cpuPut_pc, cpuAdvance_pc, hsT2_pc]; exact pc_step e.base _ 2
    have hsT3_mem : sT3.mem = e.cpu.mem := by rw [hsT3, cpuStep_cadd6_7, cpuPut_mem, cpuAdvance_mem, hsT2_mem]
    have hsT3_6 : sT3.reg 6#5 = addr (balanceAddr m a (targetValidatorIndex m a)) := by
      rw [hsT3, cpuStep_cadd6_7, cpuPut_reg_eq _ (by decide), hsT2_ne 6#5 (by decide) (by decide), hsT1_6, hsT2_7]
      exact bal_addr_eq m a hfit_bal hlt_bal
    have hsT3_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → sT3.reg r = sT2.reg r := by
      intro r h0 h6; rw [hsT3, cpuStep_cadd6_7]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
    -- t3: ld x6, 0(x6)
    have h0se : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    have hea_bal3 : sT3.reg 6#5 + (0#12 : BitVec 12).signExtend 64 =
        addr (balanceAddr m a (targetValidatorIndex m a)) := by
      rw [h0se, BitVec.add_zero, hsT3_6]
    obtain ⟨sailT4, hstT4, hbT4, hagT4⟩ :=
      step_i_ld_off a.preset sailT3 sT3 e.base (tailOff a.preset + 8) hlt_8 (by omega)
        0x00033303#32 (cw_tl_08 a.preset) (nrvc_tl_08 a.preset)
        0#12 6#5 6#5 (dec_ld6_6 sailT3 hbT3) hbT3 hagT3 (hsT3_mem ▸ hpl) him hsT3_pc
        (hea_bal3 ▸ hwin_bal) (hea_bal3 ▸ hal_bal) (hea_bal3 ▸ hspan_bal)
    obtain ⟨sT4, hsT4⟩ : ∃ sT4, sT4 = cpuStep sT3 iLd6_6 := ⟨_, rfl⟩
    rw [← hsT4] at hagT4
    have hsT4_pc : sT4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
      rw [hsT4, cpuStep_ld6_6, cpuPut_pc, cpuAdvance_pc, hsT3_pc]; exact pc_step e.base _ 4
    have hsT4_mem : sT4.mem = e.cpu.mem := by rw [hsT4, cpuStep_ld6_6, cpuPut_mem, cpuAdvance_mem, hsT3_mem]
    have hsT4_6 : sT4.reg 6#5 = BitVec.ofNat 64 (targetBalance m a) := by
      rw [hsT4, cpuStep_ld6_6, cpuPut_reg_eq _ (by decide), hsT3_mem, hea_bal3, hval_bal]
    have hsT4_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → sT4.reg r = sT3.reg r := by
      intro r h0 h6; rw [hsT4, cpuStep_ld6_6]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
    have hT4_pres_reg : ∀ r, r ≠ 0#5 → r ≠ 6#5 → r ≠ 7#5 → sT4.reg r = sP.reg r := by
      intro r h0 h6 h7
      rw [hsT4_ne r h0 h6, hsT3_ne r h0 h6, hsT2_ne r h0 h7, hsT1_ne r h0 h6]
    have hsT4_5 : sT4.reg 5#5 = BitVec.ofNat 64 sum := by
      rw [hT4_pres_reg 5#5 (by decide) (by decide) (by decide), hP5]
    have hsT4_13 : sT4.reg 13#5 = addr a.out := by
      rw [hT4_pres_reg 13#5 (by decide) (by decide) (by decide), hP13]
    have hsT4_1 : sT4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hT4_pres_reg 1#5 (by decide) (by decide) (by decide), hraP]
    have hsT4_2 : sT4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hT4_pres_reg 2#5 (by decide) (by decide) (by decide), hspP]
    have hsT4_pres : ∀ r ∈ lp64dPreservedRegs, sT4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      obtain ⟨hn0, _, hn6, hn7, _, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hT4_pres_reg _ hn0 hn6 hn7]; exact hpresP r hr
    -- t4: bltu x6, x5, +0x10
    obtain ⟨sailT5, hstT5, hbT5, hagT5⟩ :=
      step_bltuTail a.preset sailT4 sT4 e.base (tailOff a.preset + 12) hlt_c (by omega)
        (cw_tl_0c a.preset) (nrvc_tl_0c a.preset)
        hbT4 hagT4 (hsT4_mem ▸ hpl) him hsT4_pc
    obtain ⟨sT5, hsT5⟩ : ∃ sT5, sT5 = cpuStep sT4 iBltuTail := ⟨_, rfl⟩
    rw [← hsT5] at hagT5
    have hsT5_mem : sT5.mem = e.cpu.mem := by rw [hsT5, cpuStep_bltuTail, hsT4_mem]
    have hsT5_reg : ∀ r, sT5.reg r = sT4.reg r := by intro r; rw [hsT5]; exact cpuStep_bltuTail_reg _ _
    have hbal_lt : targetBalance m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
    have hcmp_eq : ((sT4.reg 6#5).toNat < (sT4.reg 5#5).toNat) ↔ (targetBalance m a < sum) := by
      rw [hsT4_6, hsT4_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hsum_lt]
    have hev0 : dataAccessesAt sP iCadd6_10 = [] := rfl
    have hev1 : dataAccessesAt sT1 iSlli7_14 = [] := rfl
    have hev2 : dataAccessesAt sT2 iCadd6_7 = [] := rfl
    have hev3 : dataAccessesAt sT3 iLd6_6 =
        [⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] := by
      simp only [dataAccessesAt]; rw [hea_bal3]
    have hev4 : dataAccessesAt sT4 iBltuTail = [] := rfl
    by_cases hle : sum ≤ targetBalance m a
    · -- No underflow: falls through to `tailOff a.preset + 16`
      have hnot : ¬((sT4.reg 6#5).toNat < (sT4.reg 5#5).toNat) := by rw [hcmp_eq]; omega
      have hsT5_pc : sT5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
        rw [hsT5, cpuStep_bltuTail]; simp only [hnot, ↓reduceIte, cpuAdvance, hsT4_pc]; exact pc_step e.base _ 4
      -- t5: sub x6, x6, x5
      obtain ⟨sailT6, hstT6, hbT6, hagT6⟩ :=
        step_r_add_sub a.preset sailT5 sT5 e.base (tailOff a.preset + 16) hlt_10 (by omega)
          0x40530333#32 (cw_tl_10 a.preset) (nrvc_tl_10 a.preset)
          5#5 6#5 6#5 .SUB (Or.inr rfl) (dec_sub6_6_5 sailT5 hbT5)
          hbT5 hagT5 (hsT5_mem ▸ hpl) him hsT5_pc
      obtain ⟨sT6, hsT6⟩ : ∃ sT6, sT6 = cpuStep sT5 iSub6_6_5 := ⟨_, rfl⟩
      rw [← hsT6] at hagT6
      have hsT6_pc : sT6.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
        rw [hsT6, cpuStep_sub6_6_5, cpuPut_pc, cpuAdvance_pc, hsT5_pc]; exact pc_step e.base _ 4
      have hsT6_mem : sT6.mem = e.cpu.mem := by rw [hsT6, cpuStep_sub6_6_5, cpuPut_mem, cpuAdvance_mem, hsT5_mem]
      have hsT6_6 : sT6.reg 6#5 = BitVec.ofNat 64 (targetBalance m a - sum) := by
        rw [hsT6, cpuStep_sub6_6_5, cpuPut_reg_eq _ (by decide), hsT5_reg, hsT5_reg, hsT4_6, hsT4_5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hsum_lt,
          Nat.mod_eq_of_lt (by omega : targetBalance m a - sum < 2 ^ 64)]
        omega
      have hsT6_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → sT6.reg r = sT5.reg r := by
        intro r h0 h6; rw [hsT6, cpuStep_sub6_6_5]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
      have hsT6_13 : sT6.reg 13#5 = addr a.out := by
        rw [hsT6_ne 13#5 (by decide) (by decide), hsT5_reg, hsT4_13]
      have hsT6_2 : sT6.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hsT6_ne 2#5 (by decide) (by decide), hsT5_reg, hsT4_2]
      -- t6: sd x6, 0(x13)
      obtain ⟨sailT7, hstT7, hbT7, hagT7⟩ :=
        step_sd6_13 a.preset sailT6 sT6 e.base a (tailOff a.preset + 20) hlt_14 (by omega)
          (cw_tl_14 a.preset) (nrvc_tl_14 a.preset)
          hbT6 hagT6 (hsT6_mem ▸ hpl) him hsT6_pc hsT6_13 hfit_out hal_out hwin_out
      obtain ⟨sT7, hsT7⟩ : ∃ sT7, sT7 = cpuStep sT6 iSd6_13 := ⟨_, rfl⟩
      rw [← hsT7] at hagT7
      have hsT7_pc : sT7.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 24) := by
        rw [hsT7, cpuStep_sd6_13]; simp only [cpuAdvance, hsT6_pc]; exact pc_step e.base _ 4
      have hsT7_mem : sT7.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) := by
        rw [hsT7, cpuStep_sd6_13, hsT6_mem, hsT6_13, hsT6_6]
      have hpl7 : CodePlaced a.preset e.base sT7.mem := by
        rw [hsT7_mem]
        exact codePlaced_store64 hpl a.out _
          (fun q hq hw => hadm.dataApart q
            (by obtain ⟨j, hj, rfl⟩ := exists_within_lt_8 a.out hfit_out q hw; exact within_out a hfit_out j hj)
            (by change Within e.base.toNat e.textBytes q; rw [hvImg.1, hvp]; exact hq)) hfit_out
      have hsT7_reg : ∀ r, sT7.reg r = sT6.reg r := by intro r; rw [hsT7]; exact cpuStep_sd6_13_reg _ _
      -- t7: c.li a0, 0
      obtain ⟨sailT8, hstT8, hbT8, hagT8⟩ :=
        step_c_li a.preset sailT7 sT7 e.base (tailOff a.preset + 24) hlt_18 (by omega)
          0x4501#16 (ch_tl_18 a.preset) (by decide) 0#6 10#5 (dec_cli10_0 sailT7 hbT7)
          hbT7 hagT7 hpl7 him hsT7_pc
      obtain ⟨sT8, hsT8⟩ : ∃ sT8, sT8 = cpuStep sT7 iCli10_0 := ⟨_, rfl⟩
      rw [← hsT8] at hagT8
      have hsT8_pc : sT8.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 26) := by
        rw [hsT8, cpuStep_cli10_0, cpuPut_pc, cpuAdvance_pc, hsT7_pc]; exact pc_step e.base _ 2
      have hsT8_mem : sT8.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) := by
        rw [hsT8, cpuStep_cli10_0, cpuPut_mem, cpuAdvance_mem, hsT7_mem]
      have hsT8_10 : sT8.reg 10#5 = 0#64 := by
        rw [hsT8, cpuStep_cli10_0, cpuPut_reg_eq _ (by decide)]
      have hsT8_1 : sT8.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hsT8, cpuStep_cli10_0, cpuPut_reg_ne _ (by decide) (by decide) _, cpuAdvance_reg, hsT7_reg, hsT6_ne 1#5 (by decide) (by decide), hsT5_reg, hsT4_1]
      have hsT8_2 : sT8.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hsT8, cpuStep_cli10_0, cpuPut_reg_ne _ (by decide) (by decide) _, cpuAdvance_reg, hsT7_reg, hsT6_2]
      -- t8: ret
      have hpl8 : CodePlaced a.preset e.base sT8.mem := hsT8_mem ▸ (hsT7_mem ▸ hpl7)
      obtain ⟨sailT9, hstT9, hbT9, hagT9⟩ :=
        step_ret a.preset sailT8 sT8 e.base (tailOff a.preset + 26) hlt_1a (by omega)
          (ch_tl_1a a.preset) hbT8 hagT8 hpl8 him hsT8_pc (hsT8_1 ▸ hadm.raEven)
      obtain ⟨sT9, hsT9⟩ : ∃ sT9, sT9 = cpuStep sT8 iRet := ⟨_, rfl⟩
      rw [← hsT9] at hagT9
      have hsT9_pc : sT9.pc = e.cpu.reg 1#5 := by
        rw [hsT9, cpuStep_ret, hsT8_1]; exact mask1_eq_of_even _ hadm.raEven
      have hsT9_mem : sT9.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - sum)) := by
        rw [hsT9, cpuStep_ret, hsT8_mem]
      have hsT9_10 : sT9.reg 10#5 = 0#64 := by rw [hsT9, cpuStep_ret]; exact hsT8_10
      have hsT9_pres : ∀ r ∈ lp64dPreservedRegs, sT9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        obtain ⟨hn0, _, hn6, _, hn10, _, _, _, _⟩ := lp64d_preserved_ne hr
        rw [hsT9, cpuStep_ret]
        change sT8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
        rw [hsT8, cpuStep_cli10_0, cpuPut_reg_ne _ hn0 hn10 _, cpuAdvance_reg, hsT7_reg, hsT6_ne _ hn0 hn6, hsT5_reg]
        exact hsT4_pres r hr
      let ev5 : Event := { pc := sT5.pc, sp := sT5.reg 2#5, accesses := dataAccessesAt sT5 iSub6_6_5, target := none }
      let ev6 : Event := { pc := sT6.pc, sp := sT6.reg 2#5, accesses := dataAccessesAt sT6 iSd6_13, target := none }
      let ev7 : Event := { pc := sT7.pc, sp := sT7.reg 2#5, accesses := dataAccessesAt sT7 iCli10_0, target := none }
      let ev8 : Event := { pc := sT8.pc, sp := sT8.reg 2#5, accesses := dataAccessesAt sT8 iRet, target := none }
      let evs := [
        { pc := sP.pc, sp := sP.reg 2#5, accesses := dataAccessesAt sP iCadd6_10, target := none },
        { pc := sT1.pc, sp := sT1.reg 2#5, accesses := dataAccessesAt sT1 iSlli7_14, target := none },
        { pc := sT2.pc, sp := sT2.reg 2#5, accesses := dataAccessesAt sT2 iCadd6_7, target := none },
        { pc := sT3.pc, sp := sT3.reg 2#5, accesses := dataAccessesAt sT3 iLd6_6, target := none },
        { pc := sT4.pc, sp := sT4.reg 2#5, accesses := dataAccessesAt sT4 iBltuTail, target := none },
        ev5, ev6, ev7, ev8]
      have hwalk : SailWalk e.canRead sailP sP sailT9 sT9 evs := by
        refine .step rfl hstT1 hsT1 hagT1 ?_
        refine .step rfl hstT2 hsT2 hagT2 ?_
        refine .step rfl hstT3 hsT3 hagT3 ?_
        refine .step rfl hstT4 hsT4 hagT4 ?_
        refine .step rfl hstT5 hsT5 hagT5 ?_
        refine .step rfl hstT6 hsT6 hagT6 ?_
        refine .step rfl hstT7 hsT7 hagT7 ?_
        refine .step rfl hstT8 hsT8 hagT8 ?_
        exact .last rfl hstT9 hsT9 hagT9
      refine ⟨sailT9, sT9, evs, hwalk, hsT9_pc, hsT9_pres, ?_, ?_, ?_⟩
      · intro _
        refine ⟨hsT9_10, hsT9_mem, ?_, rfl⟩
        have hev5 : ev5.accesses = [] := rfl
        have hev6 : ev6.accesses = [⟨true, addr a.out, 8⟩] := by simp only [ev6, dataAccessesAt]; rw [hsT6_13]
        have hev7 : ev7.accesses = [] := rfl
        have hev8 : ev8.accesses = [] := rfl
        simp only [evs, List.flatMap_cons, List.flatMap_nil, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, List.nil_append, List.append_nil, List.cons_append]
      · intro hgt; omega
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, hspP⟩
        · exact ⟨rfl, hsT1_ne 2#5 (by decide) (by decide) |>.trans hspP⟩
        · exact ⟨rfl, hsT2_ne 2#5 (by decide) (by decide) |>.trans (hsT1_ne 2#5 (by decide) (by decide)) |>.trans hspP⟩
        · exact ⟨rfl, hsT3_ne 2#5 (by decide) (by decide) |>.trans (hsT2_ne 2#5 (by decide) (by decide)) |>.trans (hsT1_ne 2#5 (by decide) (by decide)) |>.trans hspP⟩
        · exact ⟨rfl, hsT4_2⟩
        · exact ⟨rfl, hsT5_reg 2#5 |>.trans hsT4_2⟩
        · exact ⟨rfl, hsT6_2⟩
        · exact ⟨rfl, hsT7_reg 2#5 |>.trans hsT6_2⟩
        · exact ⟨rfl, hsT8_2⟩
    · -- Underflow: jumps to `errOff a.preset`
      have hgt : targetBalance m a < sum := by omega
      have hcmp : (sT4.reg 6#5).toNat < (sT4.reg 5#5).toNat := by rw [hcmp_eq]; exact hgt
      have hsT5_pc : sT5.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := by
        rw [hsT5, cpuStep_bltuTail]; simp only [hcmp, ↓reduceIte, hsT4_pc]
        rw [pc_step]; rfl
      obtain ⟨fSail, fCpu, evs_e, hwe, hf_pc, hf_mem, hf_10, hf_pres, hacc_e, hlen_e, hevs_e⟩ :=
        step_err_tail a.preset e.base (e.cpu.reg 1#5) hadm.raEven hpl him
          sailT5 sT5 hbT5 hagT5 hsT5_pc hsT5_mem (hsT5_reg 1#5 |>.trans hsT4_1)
      have hf_pres' : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hf_pres r hr, hsT5_reg]; exact hsT4_pres r hr
      let evs :=
        { pc := sP.pc, sp := sP.reg 2#5, accesses := dataAccessesAt sP iCadd6_10, target := none } ::
        { pc := sT1.pc, sp := sT1.reg 2#5, accesses := dataAccessesAt sT1 iSlli7_14, target := none } ::
        { pc := sT2.pc, sp := sT2.reg 2#5, accesses := dataAccessesAt sT2 iCadd6_7, target := none } ::
        { pc := sT3.pc, sp := sT3.reg 2#5, accesses := dataAccessesAt sT3 iLd6_6, target := none } ::
        { pc := sT4.pc, sp := sT4.reg 2#5, accesses := dataAccessesAt sT4 iBltuTail, target := none } :: evs_e
      have hwalk : SailWalk e.canRead sailP sP fSail fCpu evs := by
        refine .step rfl hstT1 hsT1 hagT1 ?_
        refine .step rfl hstT2 hsT2 hagT2 ?_
        refine .step rfl hstT3 hsT3 hagT3 ?_
        refine .step rfl hstT4 hsT4 hagT4 ?_
        refine .step rfl hstT5 hsT5 hagT5 hwe
      refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres', ?_, ?_, ?_⟩
      · intro hle'; omega
      · intro _
        refine ⟨hf_10, hf_mem, ?_, by simp [evs, hlen_e]⟩
        simp [evs, hev0, hev1, hev2, hev3, hev4, hacc_e]
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, hspP⟩
        · exact ⟨rfl, hsT1_ne 2#5 (by decide) (by decide) |>.trans hspP⟩
        · exact ⟨rfl, hsT2_ne 2#5 (by decide) (by decide) |>.trans (hsT1_ne 2#5 (by decide) (by decide)) |>.trans hspP⟩
        · exact ⟨rfl, hsT3_ne 2#5 (by decide) (by decide) |>.trans (hsT2_ne 2#5 (by decide) (by decide)) |>.trans (hsT1_ne 2#5 (by decide) (by decide)) |>.trans hspP⟩
        · exact ⟨rfl, hsT4_2⟩
        · obtain ⟨ht, hsp'⟩ := hevs_e ev hev'
          exact ⟨ht, hsp'.trans (hsT5_reg 2#5 |>.trans hsT4_2)⟩
  -- Preset-specific PART load (`0x2a .. tailOff a.preset`)
  cases hpr : a.preset
  · -- Mainnet PART (`0x2a .. 0x46`)
    have hpl0 : CodePlaced .mainnet e.base e.cpu.mem := hpr ▸ hpl
    have him0 : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hpr ▸ him
    -- p0: 0x2a: lui x17, 0x80
    obtain ⟨sailP1, hstP1, hbP1, hagP1⟩ :=
      step_lui17 sailT sT e.base 0x2a (by decide) (by decide) mw_2a (by decide)
        hbT hagT (hmemT ▸ hpl0) him0 hpcT
    obtain ⟨sP1, hsP1⟩ : ∃ sP1, sP1 = cpuStep sT iLui17 := ⟨_, rfl⟩
    rw [← hsP1] at hagP1
    have hsP1_pc : sP1.pc = e.base + 0x2e#64 := by
      rw [hsP1, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hpcT]; exact pc_step e.base _ 4
    have hsP1_mem : sP1.mem = e.cpu.mem := by rw [hsP1, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hmemT]
    have hsP1_17 : sP1.reg 17#5 = 0x80000#64 := by
      rw [hsP1, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
    have hsP1_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP1.reg r = sT.reg r := by
      intro r h0 h17; rw [hsP1, cpuStep_lui17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p1: 0x2e: addi x17, x17, 0x140
    obtain ⟨sailP2, hstP2, hbP2, hagP2⟩ :=
      step_i_addi .mainnet sailP1 sP1 e.base 0x2e (by decide) (by decide)
        0x14088893#32 mw_2e (by decide) 0x140#12 17#5 17#5 (dec_addi17_140 sailP1 hbP1)
        hbP1 hagP1 (hsP1_mem ▸ hpl0) him0 hsP1_pc
    obtain ⟨sP2, hsP2⟩ : ∃ sP2, sP2 = cpuStep sP1 (iAddi17 0x140#12) := ⟨_, rfl⟩
    rw [← hsP2] at hagP2
    have hsP2_pc : sP2.pc = e.base + 0x32#64 := by
      rw [hsP2, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hsP1_pc]; exact pc_step e.base _ 4
    have hsP2_mem : sP2.mem = e.cpu.mem := by rw [hsP2, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hsP1_mem]
    have hsP2_17 : sP2.reg 17#5 = BitVec.ofNat 64 (balancesOffset .mainnet + 8) := by
      rw [hsP2, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hsP1_17]; decide
    have hsP2_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP2.reg r = sP1.reg r := by
      intro r h0 h17; rw [hsP2, cpuStep_addi17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p2: 0x32: c.add x17, x10
    obtain ⟨sailP3, hstP3, hbP3, hagP3⟩ :=
      step_c_add .mainnet sailP2 sP2 e.base 0x32 (by decide) (by decide)
        0x98aa#16 mh_32 (by decide) 17#5 10#5 (dec_cadd17_10 sailP2 hbP2)
        hbP2 hagP2 (hsP2_mem ▸ hpl0) him0 hsP2_pc
    obtain ⟨sP3, hsP3⟩ : ∃ sP3, sP3 = cpuStep sP2 iCadd17_10 := ⟨_, rfl⟩
    rw [← hsP3] at hagP3
    have hsP3_pc : sP3.pc = e.base + 0x34#64 := by
      rw [hsP3, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hsP2_pc]; exact pc_step e.base _ 2
    have hsP3_mem : sP3.mem = e.cpu.mem := by rw [hsP3, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hsP2_mem]
    have hsP3_17 : sP3.reg 17#5 = addr (a.state + balancesOffset a.preset + 8) := by
      rw [hsP3, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide),
        hsP2_ne 10#5 (by decide) (by decide), hsP1_ne 10#5 (by decide) (by decide), ha10, hsP2_17, hpr]
      simpa [hpr] using hea_bc
    have hsP3_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP3.reg r = sP2.reg r := by
      intro r h0 h17; rw [hsP3, cpuStep_cadd17_10]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p3: 0x34: ld x7, 0(x17)
    have h0se : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    have heaP3 : sP3.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + balancesOffset a.preset + 8) := by
      rw [h0se, BitVec.add_zero, hsP3_17]
    obtain ⟨sailP4, hstP4, hbP4, hagP4⟩ :=
      step_i_ld_off .mainnet sailP3 sP3 e.base 0x34 (by decide) (by decide)
        0x0008b383#32 mw_34 (by decide) 0#12 17#5 7#5 (dec_ld7_17 sailP3 hbP3)
        hbP3 hagP3 (hsP3_mem ▸ hpl0) him0 hsP3_pc
        (heaP3 ▸ hwin_bc) (heaP3 ▸ hal_bc) (heaP3 ▸ hspan_bc)
    obtain ⟨sP4, hsP4⟩ : ∃ sP4, sP4 = cpuStep sP3 iLd7_17 := ⟨_, rfl⟩
    rw [← hsP4] at hagP4
    have hsP4_pc : sP4.pc = e.base + 0x38#64 := by
      rw [hsP4, cpuStep_ld7_17, cpuPut_pc, cpuAdvance_pc, hsP3_pc]; exact pc_step e.base _ 4
    have hsP4_mem : sP4.mem = e.cpu.mem := by rw [hsP4, cpuStep_ld7_17, cpuPut_mem, cpuAdvance_mem, hsP3_mem]
    have hsP4_ne : ∀ r, r ≠ 0#5 → r ≠ 7#5 → sP4.reg r = sP3.reg r := by
      intro r h0 h7; rw [hsP4, cpuStep_ld7_17]; rw [cpuPut_reg_ne _ h0 h7 _, cpuAdvance_reg]
    -- p4: 0x38: lui x17, 0x80
    obtain ⟨sailP5, hstP5, hbP5, hagP5⟩ :=
      step_lui17 sailP4 sP4 e.base 0x38 (by decide) (by decide) mw_38 (by decide)
        hbP4 hagP4 (hsP4_mem ▸ hpl0) him0 hsP4_pc
    obtain ⟨sP5, hsP5⟩ : ∃ sP5, sP5 = cpuStep sP4 iLui17 := ⟨_, rfl⟩
    rw [← hsP5] at hagP5
    have hsP5_pc : sP5.pc = e.base + 0x3c#64 := by
      rw [hsP5, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hsP4_pc]; exact pc_step e.base _ 4
    have hsP5_mem : sP5.mem = e.cpu.mem := by rw [hsP5, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hsP4_mem]
    have hsP5_17 : sP5.reg 17#5 = 0x80000#64 := by
      rw [hsP5, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
    have hsP5_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP5.reg r = sP4.reg r := by
      intro r h0 h17; rw [hsP5, cpuStep_lui17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p5: 0x3c: addi x17, x17, 0x138
    obtain ⟨sailP6, hstP6, hbP6, hagP6⟩ :=
      step_i_addi .mainnet sailP5 sP5 e.base 0x3c (by decide) (by decide)
        0x13888893#32 mw_3c (by decide) 0x138#12 17#5 17#5 (dec_addi17_138 sailP5 hbP5)
        hbP5 hagP5 (hsP5_mem ▸ hpl0) him0 hsP5_pc
    obtain ⟨sP6, hsP6⟩ : ∃ sP6, sP6 = cpuStep sP5 (iAddi17 0x138#12) := ⟨_, rfl⟩
    rw [← hsP6] at hagP6
    have hsP6_pc : sP6.pc = e.base + 0x40#64 := by
      rw [hsP6, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hsP5_pc]; exact pc_step e.base _ 4
    have hsP6_mem : sP6.mem = e.cpu.mem := by rw [hsP6, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hsP5_mem]
    have hsP6_17 : sP6.reg 17#5 = BitVec.ofNat 64 (balancesOffset .mainnet) := by
      rw [hsP6, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hsP5_17]; decide
    have hsP6_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP6.reg r = sP5.reg r := by
      intro r h0 h17; rw [hsP6, cpuStep_addi17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p6: 0x40: c.add x17, x10
    obtain ⟨sailP7, hstP7, hbP7, hagP7⟩ :=
      step_c_add .mainnet sailP6 sP6 e.base 0x40 (by decide) (by decide)
        0x98aa#16 mh_40 (by decide) 17#5 10#5 (dec_cadd17_10 sailP6 hbP6)
        hbP6 hagP6 (hsP6_mem ▸ hpl0) him0 hsP6_pc
    obtain ⟨sP7, hsP7⟩ : ∃ sP7, sP7 = cpuStep sP6 iCadd17_10 := ⟨_, rfl⟩
    rw [← hsP7] at hagP7
    have hsP7_pc : sP7.pc = e.base + 0x42#64 := by
      rw [hsP7, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hsP6_pc]; exact pc_step e.base _ 2
    have hsP7_mem : sP7.mem = e.cpu.mem := by rw [hsP7, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hsP6_mem]
    have hsP7_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP7.reg r = sP6.reg r := by
      intro r h0 h17; rw [hsP7, cpuStep_cadd17_10]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    have hP7_pres : ∀ r, r ≠ 0#5 → r ≠ 7#5 → r ≠ 17#5 → sP7.reg r = sT.reg r := by
      intro r h0 h7 h17
      rw [hsP7_ne r h0 h17, hsP6_ne r h0 h17, hsP5_ne r h0 h17, hsP4_ne r h0 h7,
        hsP3_ne r h0 h17, hsP2_ne r h0 h17, hsP1_ne r h0 h17]
    have hsP7_17 : sP7.reg 17#5 = addr (a.state + balancesOffset a.preset) := by
      rw [hsP7, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide),
        hsP6_ne 10#5 (by decide) (by decide), hsP5_ne 10#5 (by decide) (by decide),
        hsP4_ne 10#5 (by decide) (by decide), hsP3_ne 10#5 (by decide) (by decide),
        hsP2_ne 10#5 (by decide) (by decide), hsP1_ne 10#5 (by decide) (by decide),
        ha10, hsP6_17, hpr]
      simpa [hpr] using hea_bo
    -- p7: 0x42: ld x6, 0(x17)
    have heaP7 : sP7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + balancesOffset a.preset) := by
      rw [h0se, BitVec.add_zero, hsP7_17]
    obtain ⟨sailP8, hstP8, hbP8, hagP8⟩ :=
      step_i_ld_off .mainnet sailP7 sP7 e.base 0x42 (by decide) (by decide)
        0x0008b303#32 mw_42 (by decide) 0#12 17#5 6#5 (dec_ld6_17 sailP7 hbP7)
        hbP7 hagP7 (hsP7_mem ▸ hpl0) him0 hsP7_pc
        (heaP7 ▸ hwin_bo) (heaP7 ▸ hal_bo) (heaP7 ▸ hspan_bo)
    obtain ⟨sP8, hsP8⟩ : ∃ sP8, sP8 = cpuStep sP7 iLd6_17 := ⟨_, rfl⟩
    rw [← hsP8] at hagP8
    have hsP8_pc : sP8.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hsP8, cpuStep_ld6_17, cpuPut_pc, cpuAdvance_pc, hsP7_pc, pc_step, hpr]; rfl
    have hsP8_mem : sP8.mem = e.cpu.mem := by rw [hsP8, cpuStep_ld6_17, cpuPut_mem, cpuAdvance_mem, hsP7_mem]
    have hsP8_6 : sP8.reg 6#5 = addr (balancesPartOffset m a) := by
      rw [hsP8, cpuStep_ld6_17, cpuPut_reg_eq _ (by decide), hsP7_mem, heaP7, hval_bo]
    have hsP8_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → sP8.reg r = sP7.reg r := by
      intro r h0 h6; rw [hsP8, cpuStep_ld6_17]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
    have hP8_pres_reg : ∀ r, r ≠ 0#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 17#5 → sP8.reg r = sT.reg r := by
      intro r h0 h6 h7 h17; rw [hsP8_ne r h0 h6, hP7_pres r h0 h7 h17]
    obtain ⟨fSail, fCpu, evs_sh, hw_sh, hf_pc, hf_pres, hok_sh, huf_sh, hevs_sh⟩ :=
      hshared sailP8 sP8 hbP8 hagP8 hsP8_pc hsP8_mem
        (hP8_pres_reg 1#5 (by decide) (by decide) (by decide) (by decide) |>.trans hra)
        (hP8_pres_reg 2#5 (by decide) (by decide) (by decide) (by decide) |>.trans hsp_eq)
        (hP8_pres_reg 5#5 (by decide) (by decide) (by decide) (by decide) |>.trans ht0)
        hsP8_6
        (hP8_pres_reg 10#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha10)
        (hP8_pres_reg 13#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha13)
        (hP8_pres_reg 14#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha14)
        (fun r hr => by
          obtain ⟨hn0, _, hn6, hn7, _, _, _, _, hn17⟩ := lp64d_preserved_ne hr
          rw [hP8_pres_reg _ hn0 hn6 hn7 hn17]; exact hpres r hr)
    let evs :=
      { pc := sT.pc, sp := sT.reg 2#5, accesses := dataAccessesAt sT iLui17, target := none } ::
      { pc := sP1.pc, sp := sP1.reg 2#5, accesses := dataAccessesAt sP1 (iAddi17 0x140#12), target := none } ::
      { pc := sP2.pc, sp := sP2.reg 2#5, accesses := dataAccessesAt sP2 iCadd17_10, target := none } ::
      { pc := sP3.pc, sp := sP3.reg 2#5, accesses := dataAccessesAt sP3 iLd7_17, target := none } ::
      { pc := sP4.pc, sp := sP4.reg 2#5, accesses := dataAccessesAt sP4 iLui17, target := none } ::
      { pc := sP5.pc, sp := sP5.reg 2#5, accesses := dataAccessesAt sP5 (iAddi17 0x138#12), target := none } ::
      { pc := sP6.pc, sp := sP6.reg 2#5, accesses := dataAccessesAt sP6 iCadd17_10, target := none } ::
      { pc := sP7.pc, sp := sP7.reg 2#5, accesses := dataAccessesAt sP7 iLd6_17, target := none } :: evs_sh
    have hwalk : SailWalk e.canRead sailT sT fSail fCpu evs := by
      refine .step rfl hstP1 hsP1 hagP1 ?_
      refine .step rfl hstP2 hsP2 hagP2 ?_
      refine .step rfl hstP3 hsP3 hagP3 ?_
      refine .step rfl hstP4 hsP4 hagP4 ?_
      refine .step rfl hstP5 hsP5 hagP5 ?_
      refine .step rfl hstP6 hsP6 hagP6 ?_
      refine .step rfl hstP7 hsP7 hagP7 ?_
      exact .step rfl hstP8 hsP8 hagP8 hw_sh
    have hacc_p3 : dataAccessesAt sP3 iLd7_17 = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
      simp only [dataAccessesAt]; rw [heaP3]
    have hacc_p7 : dataAccessesAt sP7 iLd6_17 = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
      simp only [dataAccessesAt]; rw [heaP7]
    refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres, ?_, ?_, ?_⟩
    · intro hle
      obtain ⟨h1, h2, h3, h4⟩ := hok_sh hle
      refine ⟨h1, h2, ?_, by simp [evs, h4]⟩
      simp only [evs, List.flatMap_cons, hacc_p3, hacc_p7, h3, hpr, List.cons_append]
      simp [dataAccessesAt]
    · intro hgt
      obtain ⟨h1, h2, h3, h4⟩ := huf_sh hgt
      refine ⟨h1, h2, ?_, by simp [evs, h4]⟩
      simp only [evs, List.flatMap_cons, hacc_p3, hacc_p7, h3, hpr, List.cons_append]
      simp [dataAccessesAt]
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · exact ⟨rfl, hsp_eq⟩
      · exact ⟨rfl, hsP1_ne 2#5 (by decide) (by decide) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP2_ne 2#5 (by decide) (by decide) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP3_ne 2#5 (by decide) (by decide) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP4_ne 2#5 (by decide) (by decide) |>.trans (hsP3_ne 2#5 (by decide) (by decide)) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP5_ne 2#5 (by decide) (by decide) |>.trans (hsP4_ne 2#5 (by decide) (by decide)) |>.trans (hsP3_ne 2#5 (by decide) (by decide)) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP6_ne 2#5 (by decide) (by decide) |>.trans (hsP5_ne 2#5 (by decide) (by decide)) |>.trans (hsP4_ne 2#5 (by decide) (by decide)) |>.trans (hsP3_ne 2#5 (by decide) (by decide)) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hP7_pres 2#5 (by decide) (by decide) (by decide) |>.trans hsp_eq⟩
      · exact hevs_sh ev hev'
  · -- Minimal PART (`0x2a .. 0x42`)
    have hpl1 : CodePlaced .minimal e.base e.cpu.mem := hpr ▸ hpl
    have him1 : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hpr ▸ him
    -- p0: 0x2a: c.lui x17, 1
    obtain ⟨sailP1, hstP1, hbP1, hagP1⟩ :=
      step_clui17 sailT sT e.base 0x2a (by decide) (by decide) nh_2a
        hbT hagT (hmemT ▸ hpl1) him1 hpcT
    obtain ⟨sP1, hsP1⟩ : ∃ sP1, sP1 = cpuStep sT iClui17 := ⟨_, rfl⟩
    rw [← hsP1] at hagP1
    have hsP1_pc : sP1.pc = e.base + 0x2c#64 := by
      rw [hsP1, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hpcT]; exact pc_step e.base _ 2
    have hsP1_mem : sP1.mem = e.cpu.mem := by rw [hsP1, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hmemT]
    have hsP1_17 : sP1.reg 17#5 = 0x1000#64 := by
      rw [hsP1, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
    have hsP1_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP1.reg r = sT.reg r := by
      intro r h0 h17; rw [hsP1, cpuStep_clui17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p1: 0x2c: addi x17, x17, 0x140
    obtain ⟨sailP2, hstP2, hbP2, hagP2⟩ :=
      step_i_addi .minimal sailP1 sP1 e.base 0x2c (by decide) (by decide)
        0x14088893#32 nw_2c (by decide) 0x140#12 17#5 17#5 (dec_addi17_140 sailP1 hbP1)
        hbP1 hagP1 (hsP1_mem ▸ hpl1) him1 hsP1_pc
    obtain ⟨sP2, hsP2⟩ : ∃ sP2, sP2 = cpuStep sP1 (iAddi17 0x140#12) := ⟨_, rfl⟩
    rw [← hsP2] at hagP2
    have hsP2_pc : sP2.pc = e.base + 0x30#64 := by
      rw [hsP2, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hsP1_pc]; exact pc_step e.base _ 4
    have hsP2_mem : sP2.mem = e.cpu.mem := by rw [hsP2, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hsP1_mem]
    have hsP2_17 : sP2.reg 17#5 = BitVec.ofNat 64 (balancesOffset .minimal + 8) := by
      rw [hsP2, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hsP1_17]; decide
    have hsP2_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP2.reg r = sP1.reg r := by
      intro r h0 h17; rw [hsP2, cpuStep_addi17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p2: 0x30: c.add x17, x10
    obtain ⟨sailP3, hstP3, hbP3, hagP3⟩ :=
      step_c_add .minimal sailP2 sP2 e.base 0x30 (by decide) (by decide)
        0x98aa#16 nh_30 (by decide) 17#5 10#5 (dec_cadd17_10 sailP2 hbP2)
        hbP2 hagP2 (hsP2_mem ▸ hpl1) him1 hsP2_pc
    obtain ⟨sP3, hsP3⟩ : ∃ sP3, sP3 = cpuStep sP2 iCadd17_10 := ⟨_, rfl⟩
    rw [← hsP3] at hagP3
    have hsP3_pc : sP3.pc = e.base + 0x32#64 := by
      rw [hsP3, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hsP2_pc]; exact pc_step e.base _ 2
    have hsP3_mem : sP3.mem = e.cpu.mem := by rw [hsP3, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hsP2_mem]
    have hsP3_17 : sP3.reg 17#5 = addr (a.state + balancesOffset a.preset + 8) := by
      rw [hsP3, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide),
        hsP2_ne 10#5 (by decide) (by decide), hsP1_ne 10#5 (by decide) (by decide), ha10, hsP2_17, hpr]
      simpa [hpr] using hea_bc
    have hsP3_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP3.reg r = sP2.reg r := by
      intro r h0 h17; rw [hsP3, cpuStep_cadd17_10]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p3: 0x32: ld x7, 0(x17)
    have h0se : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    have heaP3 : sP3.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + balancesOffset a.preset + 8) := by
      rw [h0se, BitVec.add_zero, hsP3_17]
    obtain ⟨sailP4, hstP4, hbP4, hagP4⟩ :=
      step_i_ld_off .minimal sailP3 sP3 e.base 0x32 (by decide) (by decide)
        0x0008b383#32 nw_32 (by decide) 0#12 17#5 7#5 (dec_ld7_17 sailP3 hbP3)
        hbP3 hagP3 (hsP3_mem ▸ hpl1) him1 hsP3_pc
        (heaP3 ▸ hwin_bc) (heaP3 ▸ hal_bc) (heaP3 ▸ hspan_bc)
    obtain ⟨sP4, hsP4⟩ : ∃ sP4, sP4 = cpuStep sP3 iLd7_17 := ⟨_, rfl⟩
    rw [← hsP4] at hagP4
    have hsP4_pc : sP4.pc = e.base + 0x36#64 := by
      rw [hsP4, cpuStep_ld7_17, cpuPut_pc, cpuAdvance_pc, hsP3_pc]; exact pc_step e.base _ 4
    have hsP4_mem : sP4.mem = e.cpu.mem := by rw [hsP4, cpuStep_ld7_17, cpuPut_mem, cpuAdvance_mem, hsP3_mem]
    have hsP4_ne : ∀ r, r ≠ 0#5 → r ≠ 7#5 → sP4.reg r = sP3.reg r := by
      intro r h0 h7; rw [hsP4, cpuStep_ld7_17]; rw [cpuPut_reg_ne _ h0 h7 _, cpuAdvance_reg]
    -- p4: 0x36: c.lui x17, 1
    obtain ⟨sailP5, hstP5, hbP5, hagP5⟩ :=
      step_clui17 sailP4 sP4 e.base 0x36 (by decide) (by decide) nh_36
        hbP4 hagP4 (hsP4_mem ▸ hpl1) him1 hsP4_pc
    obtain ⟨sP5, hsP5⟩ : ∃ sP5, sP5 = cpuStep sP4 iClui17 := ⟨_, rfl⟩
    rw [← hsP5] at hagP5
    have hsP5_pc : sP5.pc = e.base + 0x38#64 := by
      rw [hsP5, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hsP4_pc]; exact pc_step e.base _ 2
    have hsP5_mem : sP5.mem = e.cpu.mem := by rw [hsP5, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hsP4_mem]
    have hsP5_17 : sP5.reg 17#5 = 0x1000#64 := by
      rw [hsP5, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
    have hsP5_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP5.reg r = sP4.reg r := by
      intro r h0 h17; rw [hsP5, cpuStep_clui17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p5: 0x38: addi x17, x17, 0x138
    obtain ⟨sailP6, hstP6, hbP6, hagP6⟩ :=
      step_i_addi .minimal sailP5 sP5 e.base 0x38 (by decide) (by decide)
        0x13888893#32 nw_38 (by decide) 0x138#12 17#5 17#5 (dec_addi17_138 sailP5 hbP5)
        hbP5 hagP5 (hsP5_mem ▸ hpl1) him1 hsP5_pc
    obtain ⟨sP6, hsP6⟩ : ∃ sP6, sP6 = cpuStep sP5 (iAddi17 0x138#12) := ⟨_, rfl⟩
    rw [← hsP6] at hagP6
    have hsP6_pc : sP6.pc = e.base + 0x3c#64 := by
      rw [hsP6, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hsP5_pc]; exact pc_step e.base _ 4
    have hsP6_mem : sP6.mem = e.cpu.mem := by rw [hsP6, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hsP5_mem]
    have hsP6_17 : sP6.reg 17#5 = BitVec.ofNat 64 (balancesOffset .minimal) := by
      rw [hsP6, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hsP5_17]; decide
    have hsP6_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP6.reg r = sP5.reg r := by
      intro r h0 h17; rw [hsP6, cpuStep_addi17]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    -- p6: 0x3c: c.add x17, x10
    obtain ⟨sailP7, hstP7, hbP7, hagP7⟩ :=
      step_c_add .minimal sailP6 sP6 e.base 0x3c (by decide) (by decide)
        0x98aa#16 nh_3c (by decide) 17#5 10#5 (dec_cadd17_10 sailP6 hbP6)
        hbP6 hagP6 (hsP6_mem ▸ hpl1) him1 hsP6_pc
    obtain ⟨sP7, hsP7⟩ : ∃ sP7, sP7 = cpuStep sP6 iCadd17_10 := ⟨_, rfl⟩
    rw [← hsP7] at hagP7
    have hsP7_pc : sP7.pc = e.base + 0x3e#64 := by
      rw [hsP7, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hsP6_pc]; exact pc_step e.base _ 2
    have hsP7_mem : sP7.mem = e.cpu.mem := by rw [hsP7, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hsP6_mem]
    have hsP7_ne : ∀ r, r ≠ 0#5 → r ≠ 17#5 → sP7.reg r = sP6.reg r := by
      intro r h0 h17; rw [hsP7, cpuStep_cadd17_10]; rw [cpuPut_reg_ne _ h0 h17 _, cpuAdvance_reg]
    have hP7_pres : ∀ r, r ≠ 0#5 → r ≠ 7#5 → r ≠ 17#5 → sP7.reg r = sT.reg r := by
      intro r h0 h7 h17
      rw [hsP7_ne r h0 h17, hsP6_ne r h0 h17, hsP5_ne r h0 h17, hsP4_ne r h0 h7,
        hsP3_ne r h0 h17, hsP2_ne r h0 h17, hsP1_ne r h0 h17]
    have hsP7_17 : sP7.reg 17#5 = addr (a.state + balancesOffset a.preset) := by
      rw [hsP7, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide),
        hsP6_ne 10#5 (by decide) (by decide), hsP5_ne 10#5 (by decide) (by decide),
        hsP4_ne 10#5 (by decide) (by decide), hsP3_ne 10#5 (by decide) (by decide),
        hsP2_ne 10#5 (by decide) (by decide), hsP1_ne 10#5 (by decide) (by decide),
        ha10, hsP6_17, hpr]
      simpa [hpr] using hea_bo
    -- p7: 0x3e: ld x6, 0(x17)
    have heaP7 : sP7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + balancesOffset a.preset) := by
      rw [h0se, BitVec.add_zero, hsP7_17]
    obtain ⟨sailP8, hstP8, hbP8, hagP8⟩ :=
      step_i_ld_off .minimal sailP7 sP7 e.base 0x3e (by decide) (by decide)
        0x0008b303#32 nw_3e (by decide) 0#12 17#5 6#5 (dec_ld6_17 sailP7 hbP7)
        hbP7 hagP7 (hsP7_mem ▸ hpl1) him1 hsP7_pc
        (heaP7 ▸ hwin_bo) (heaP7 ▸ hal_bo) (heaP7 ▸ hspan_bo)
    obtain ⟨sP8, hsP8⟩ : ∃ sP8, sP8 = cpuStep sP7 iLd6_17 := ⟨_, rfl⟩
    rw [← hsP8] at hagP8
    have hsP8_pc : sP8.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hsP8, cpuStep_ld6_17, cpuPut_pc, cpuAdvance_pc, hsP7_pc]; rw [pc_step, hpr]; rfl
    have hsP8_mem : sP8.mem = e.cpu.mem := by rw [hsP8, cpuStep_ld6_17, cpuPut_mem, cpuAdvance_mem, hsP7_mem]
    have hsP8_6 : sP8.reg 6#5 = addr (balancesPartOffset m a) := by
      rw [hsP8, cpuStep_ld6_17, cpuPut_reg_eq _ (by decide), hsP7_mem, heaP7, hval_bo]
    have hsP8_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → sP8.reg r = sP7.reg r := by
      intro r h0 h6; rw [hsP8, cpuStep_ld6_17]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
    have hP8_pres_reg : ∀ r, r ≠ 0#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 17#5 → sP8.reg r = sT.reg r := by
      intro r h0 h6 h7 h17; rw [hsP8_ne r h0 h6, hP7_pres r h0 h7 h17]
    obtain ⟨fSail, fCpu, evs_sh, hw_sh, hf_pc, hf_pres, hok_sh, huf_sh, hevs_sh⟩ :=
      hshared sailP8 sP8 hbP8 hagP8 hsP8_pc hsP8_mem
        (hP8_pres_reg 1#5 (by decide) (by decide) (by decide) (by decide) |>.trans hra)
        (hP8_pres_reg 2#5 (by decide) (by decide) (by decide) (by decide) |>.trans hsp_eq)
        (hP8_pres_reg 5#5 (by decide) (by decide) (by decide) (by decide) |>.trans ht0)
        hsP8_6
        (hP8_pres_reg 10#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha10)
        (hP8_pres_reg 13#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha13)
        (hP8_pres_reg 14#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha14)
        (fun r hr => by
          obtain ⟨hn0, _, hn6, hn7, _, _, _, _, hn17⟩ := lp64d_preserved_ne hr
          rw [hP8_pres_reg _ hn0 hn6 hn7 hn17]; exact hpres r hr)
    let evs :=
      { pc := sT.pc, sp := sT.reg 2#5, accesses := dataAccessesAt sT iClui17, target := none } ::
      { pc := sP1.pc, sp := sP1.reg 2#5, accesses := dataAccessesAt sP1 (iAddi17 0x140#12), target := none } ::
      { pc := sP2.pc, sp := sP2.reg 2#5, accesses := dataAccessesAt sP2 iCadd17_10, target := none } ::
      { pc := sP3.pc, sp := sP3.reg 2#5, accesses := dataAccessesAt sP3 iLd7_17, target := none } ::
      { pc := sP4.pc, sp := sP4.reg 2#5, accesses := dataAccessesAt sP4 iClui17, target := none } ::
      { pc := sP5.pc, sp := sP5.reg 2#5, accesses := dataAccessesAt sP5 (iAddi17 0x138#12), target := none } ::
      { pc := sP6.pc, sp := sP6.reg 2#5, accesses := dataAccessesAt sP6 iCadd17_10, target := none } ::
      { pc := sP7.pc, sp := sP7.reg 2#5, accesses := dataAccessesAt sP7 iLd6_17, target := none } :: evs_sh
    have hwalk : SailWalk e.canRead sailT sT fSail fCpu evs := by
      refine .step rfl hstP1 hsP1 hagP1 ?_
      refine .step rfl hstP2 hsP2 hagP2 ?_
      refine .step rfl hstP3 hsP3 hagP3 ?_
      refine .step rfl hstP4 hsP4 hagP4 ?_
      refine .step rfl hstP5 hsP5 hagP5 ?_
      refine .step rfl hstP6 hsP6 hagP6 ?_
      refine .step rfl hstP7 hsP7 hagP7 ?_
      exact .step rfl hstP8 hsP8 hagP8 hw_sh
    have hacc_p3 : dataAccessesAt sP3 iLd7_17 = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
      simp only [dataAccessesAt]; rw [heaP3]
    have hacc_p7 : dataAccessesAt sP7 iLd6_17 = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
      simp only [dataAccessesAt]; rw [heaP7]
    refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres, ?_, ?_, ?_⟩
    · intro hle
      obtain ⟨h1, h2, h3, h4⟩ := hok_sh hle
      refine ⟨h1, h2, ?_, by simp [evs, h4]⟩
      simp only [evs, List.flatMap_cons, hacc_p3, hacc_p7, h3, hpr, List.cons_append]
      simp [dataAccessesAt]
    · intro hgt
      obtain ⟨h1, h2, h3, h4⟩ := huf_sh hgt
      refine ⟨h1, h2, ?_, by simp [evs, h4]⟩
      simp only [evs, List.flatMap_cons, hacc_p3, hacc_p7, h3, hpr, List.cons_append]
      simp [dataAccessesAt]
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · exact ⟨rfl, hsp_eq⟩
      · exact ⟨rfl, hsP1_ne 2#5 (by decide) (by decide) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP2_ne 2#5 (by decide) (by decide) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP3_ne 2#5 (by decide) (by decide) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP4_ne 2#5 (by decide) (by decide) |>.trans (hsP3_ne 2#5 (by decide) (by decide)) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP5_ne 2#5 (by decide) (by decide) |>.trans (hsP4_ne 2#5 (by decide) (by decide)) |>.trans (hsP3_ne 2#5 (by decide) (by decide)) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hsP6_ne 2#5 (by decide) (by decide) |>.trans (hsP5_ne 2#5 (by decide) (by decide)) |>.trans (hsP4_ne 2#5 (by decide) (by decide)) |>.trans (hsP3_ne 2#5 (by decide) (by decide)) |>.trans (hsP2_ne 2#5 (by decide) (by decide)) |>.trans (hsP1_ne 2#5 (by decide) (by decide)) |>.trans hsp_eq⟩
      · exact ⟨rfl, hP7_pres 2#5 (by decide) (by decide) (by decide) |>.trans hsp_eq⟩
      · exact hevs_sh ev hev'

private theorem bitvec_succ_add_neg1 (rem' : Nat) (_hrem_lt : rem' + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (rem' + 1) + (-1#64 : Addr) = BitVec.ofNat 64 rem' := by
  have h1 : BitVec.ofNat 64 (rem' + 1) = BitVec.ofNat 64 rem' + (1#64 : Addr) := by
    rw [← BitVec.ofNat_add]
  have h0 : (1#64 : Addr) + (-1#64 : Addr) = 0#64 := by decide
  rw [h1, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem eval_loop_zero (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ (acc idx : Nat) (sailL : SailMachine) (sL : CPU),
      idx + 0 = withdrawalsCount m a →
      acc < 2 ^ 64 →
      ScalarBoard sailL → StateAgrees e.canRead sailL sL →
      sL.pc = e.base + 0x0a#64 →
      sL.mem = e.cpu.mem →
      sL.reg 10#5 = addr a.state →
      sL.reg 13#5 = addr a.out →
      sL.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sL.reg 15#5 = BitVec.ofNat 64 0 →
      sL.reg 16#5 = addr (withdrawalAddr a idx) →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailL sL fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ w : Nat, withdrawnSumLoop m a acc 0 idx = .ok w →
          (w ≤ targetBalance m a →
            fCpu.reg 10#5 = 0#64 ∧
            fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc 0 idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a acc 0 idx + 17) ∧
          (targetBalance m a < w →
            fCpu.reg 10#5 = 4#64 ∧
            fCpu.mem = e.cpu.mem ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc 0 idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a acc 0 idx + 15)) ∧
        (withdrawnSumLoop m a acc 0 idx = .error .overflow →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc 0 idx ∧
          evs.length = expectedLoopSteps m a acc 0 idx) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  intro acc idx sailL sL _ hacc_lt hbL hagL hpcL hmemL ha10 ha13 ha14 ha15 ha16 ht0 hra hpres
  have hfix' := hfix
  obtain ⟨v, _, hvp, hvImg⟩ := hfix'
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hoff_0a : 0x0a + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hsp_eq : sL.reg 2#5 = e.cpu.reg 2#5 := hpres 2 (by decide)
  -- 0x0a: c.beqz x15, +0x20 -> 0x2a
  obtain ⟨sailT, hstT, hbT, hagT⟩ :=
    step_cbeqz15 a.preset sailL sL e.base 0x0a hoff_0a (by decide) (ch_0a a.preset)
      hbL hagL (hmemL ▸ hpl) him hpcL
  obtain ⟨sT, hsT⟩ : ∃ sT, sT = cpuStep sL iCbeqz15 := ⟨_, rfl⟩
  rw [← hsT] at hagT
  have hzero : sL.reg 15#5 = 0#64 := by rw [ha15]
  have hsT_pc : sT.pc = e.base + 0x2a#64 := by
    rw [hsT, cpuStep_cbeqz15]; simp only [hzero, ↓reduceIte, hpcL]; exact pc_step e.base 0x0a 0x20
  have hsT_mem : sT.mem = e.cpu.mem := by rw [hsT, cpuStep_cbeqz15, hmemL]
  have hsT_reg : ∀ r, sT.reg r = sL.reg r := by intro r; rw [hsT]; exact cpuStep_cbeqz15_reg _ _
  obtain ⟨fSail, fCpu, evs_t, hw_t, hf_pc, hf_pres, hok_t, huf_t, hevs_t⟩ :=
    eval_tail e m a hent hfix hadm hacc_lt sailT sT hbT hagT hsT_pc hsT_mem
      (hsT_reg 10#5 |>.trans ha10) (hsT_reg 13#5 |>.trans ha13)
      (hsT_reg 14#5 |>.trans ha14) (hsT_reg 5#5 |>.trans ht0)
      (hsT_reg 1#5 |>.trans hra) (fun r hr => (hsT_reg _).trans (hpres r hr))
  let evs := { pc := sL.pc, sp := sL.reg 2#5, accesses := dataAccessesAt sL iCbeqz15, target := none } :: evs_t
  have hwalk : SailWalk e.canRead sailL sL fSail fCpu evs :=
    .step rfl hstT hsT hagT hw_t
  refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres, ?_, ?_, ?_⟩
  · intro w hw
    have hw_eq : w = acc := by simp [withdrawnSumLoop] at hw; exact hw.symm
    subst hw_eq
    refine ⟨fun hle => ?_, fun hgt => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hok_t hle
      refine ⟨h1, h2, ?_, ?_⟩
      · simp [evs, dataAccessesAt, expectedLoopAccesses, h3]
      · simp [evs, expectedLoopSteps, h4]
    · obtain ⟨h1, h2, h3, h4⟩ := huf_t hgt
      refine ⟨h1, h2, ?_, ?_⟩
      · simp [evs, dataAccessesAt, expectedLoopAccesses, h3]
      · simp [evs, expectedLoopSteps, h4]
  · intro herr; simp [withdrawnSumLoop] at herr
  · intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | hev'
    · exact ⟨rfl, hsp_eq⟩
    · exact hevs_t ev hev'

private theorem eval_loop_next (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hfix : VariantMatch e a.preset)
    (_hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (rem' idx : Nat)
    (ih_next : ∀ (acc idx : Nat) (sailL : SailMachine) (sL : CPU),
      idx + rem' = withdrawalsCount m a →
      acc < 2 ^ 64 →
      ScalarBoard sailL → StateAgrees e.canRead sailL sL →
      sL.pc = e.base + 0x0a#64 →
      sL.mem = e.cpu.mem →
      sL.reg 10#5 = addr a.state →
      sL.reg 13#5 = addr a.out →
      sL.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sL.reg 15#5 = BitVec.ofNat 64 rem' →
      sL.reg 16#5 = addr (withdrawalAddr a idx) →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailL sL fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ w : Nat, withdrawnSumLoop m a acc rem' idx = .ok w →
          (w ≤ targetBalance m a →
            fCpu.reg 10#5 = 0#64 ∧
            fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem' idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem' idx + 17) ∧
          (targetBalance m a < w →
            fCpu.reg 10#5 = 4#64 ∧
            fCpu.mem = e.cpu.mem ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem' idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem' idx + 15)) ∧
        (withdrawnSumLoop m a acc rem' idx = .error .overflow →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem' idx ∧
          evs.length = expectedLoopSteps m a acc rem' idx) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5))
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hrem_lt : rem' + 1 < 2 ^ 64)
    (hea_wnext : addr (withdrawalAddr a idx) + 0x30#64 = addr (withdrawalAddr a (idx + 1)))
    (hsum : idx + (rem' + 1) = withdrawalsCount m a) :
    ∀ (accNext : Nat), accNext < 2 ^ 64 →
      ∀ (sailN : SailMachine) (sN : CPU),
      ScalarBoard sailN → StateAgrees e.canRead sailN sN →
      sN.pc = e.base + 0x22#64 →
      sN.mem = e.cpu.mem →
      sN.reg 10#5 = addr a.state →
      sN.reg 13#5 = addr a.out →
      sN.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sN.reg 15#5 = BitVec.ofNat 64 (rem' + 1) →
      sN.reg 16#5 = addr (withdrawalAddr a idx) →
      sN.reg 5#5 = BitVec.ofNat 64 accNext →
      sN.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, sN.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailN sN fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ w : Nat, withdrawnSumLoop m a accNext rem' (idx + 1) = .ok w →
          (w ≤ targetBalance m a →
            fCpu.reg 10#5 = 0#64 ∧
            fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a accNext rem' (idx + 1) ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a accNext rem' (idx + 1) + 20) ∧
          (targetBalance m a < w →
            fCpu.reg 10#5 = 4#64 ∧
            fCpu.mem = e.cpu.mem ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a accNext rem' (idx + 1) ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a accNext rem' (idx + 1) + 18)) ∧
        (withdrawnSumLoop m a accNext rem' (idx + 1) = .error .overflow →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a accNext rem' (idx + 1) ∧
          evs.length = expectedLoopSteps m a accNext rem' (idx + 1) + 3) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  have hoff_22 : 0x22 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_26 : 0x26 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_28 : 0x28 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  intro accNext haccN_lt sailN sN hbN hagN hpcN hmemN hN10 hN13 hN14 hN15 hN16 hN5 hN1 hpresN
  have hspN : sN.reg 2#5 = e.cpu.reg 2#5 := hpresN 2 (by decide)
  -- 0x22: addi x16, x16, 48
  obtain ⟨sailN1, hstN1, hbN1, hagN1⟩ :=
    step_i_addi a.preset sailN sN e.base 0x22 hoff_22 (by decide)
      0x03080813#32 (cw_22 a.preset) (nrvc_22 a.preset)
      0x30#12 16#5 16#5 (dec_addi16_48 sailN hbN) hbN hagN (hmemN ▸ hpl) him hpcN
  obtain ⟨sN1, hsN1⟩ : ∃ sN1, sN1 = cpuStep sN iAddi16_48 := ⟨_, rfl⟩
  rw [← hsN1] at hagN1
  have hsN1_pc : sN1.pc = e.base + 0x26#64 := by
    rw [hsN1, cpuStep_addi16_48, cpuPut_pc, cpuAdvance_pc, hpcN]; exact pc_step e.base 0x22 4
  have hsN1_mem : sN1.mem = e.cpu.mem := by rw [hsN1, cpuStep_addi16_48, cpuPut_mem, cpuAdvance_mem, hmemN]
  have hsN1_16 : sN1.reg 16#5 = addr (withdrawalAddr a (idx + 1)) := by
    rw [hsN1, cpuStep_addi16_48, cpuPut_reg_eq _ (by decide), hN16, hea_wnext]
  have hsN1_ne : ∀ r, r ≠ 0#5 → r ≠ 16#5 → sN1.reg r = sN.reg r := by
    intro r h0 h16; rw [hsN1, cpuStep_addi16_48]; rw [cpuPut_reg_ne _ h0 h16 _, cpuAdvance_reg]
  -- 0x26: c.addi x15, -1
  obtain ⟨sailN2, hstN2, hbN2, hagN2⟩ :=
    step_c_addi a.preset sailN1 sN1 e.base 0x26 hoff_26 (by decide)
      0x17fd#16 (ch_26 a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sailN1 hbN1)
      hbN1 hagN1 (hsN1_mem ▸ hpl) him hsN1_pc
  obtain ⟨sN2, hsN2⟩ : ∃ sN2, sN2 = cpuStep sN1 iCaddi15_m1 := ⟨_, rfl⟩
  rw [← hsN2] at hagN2
  have hsN2_pc : sN2.pc = e.base + 0x28#64 := by
    rw [hsN2, cpuStep_caddi15_m1, cpuPut_pc, cpuAdvance_pc, hsN1_pc]; exact pc_step e.base 0x26 2
  have hsN2_mem : sN2.mem = e.cpu.mem := by rw [hsN2, cpuStep_caddi15_m1, cpuPut_mem, cpuAdvance_mem, hsN1_mem]
  have hsN2_15 : sN2.reg 15#5 = BitVec.ofNat 64 rem' := by
    rw [hsN2, cpuStep_caddi15_m1, cpuPut_reg_eq _ (by decide), hsN1_ne 15#5 (by decide) (by decide), hN15]
    exact bitvec_succ_add_neg1 rem' hrem_lt
  have hsN2_ne : ∀ r, r ≠ 0#5 → r ≠ 15#5 → sN2.reg r = sN1.reg r := by
    intro r h0 h15; rw [hsN2, cpuStep_caddi15_m1]; rw [cpuPut_reg_ne _ h0 h15 _, cpuAdvance_reg]
  -- 0x28: c.j -0x1e -> 0x0a
  obtain ⟨sailN3, hstN3, hbN3, hagN3⟩ :=
    step_cjLoop a.preset sailN2 sN2 e.base 0x28 hoff_28 (by decide) (ch_28 a.preset)
      hbN2 hagN2 (hsN2_mem ▸ hpl) him hsN2_pc
  obtain ⟨sN3, hsN3⟩ : ∃ sN3, sN3 = cpuStep sN2 iCjLoop := ⟨_, rfl⟩
  rw [← hsN3] at hagN3
  have hsN3_pc : sN3.pc = e.base + 0x0a#64 := by
    rw [hsN3, cpuStep_cjLoop, hsN2_pc]; exact pc_sub_1e e.base
  have hsN3_mem : sN3.mem = e.cpu.mem := by rw [hsN3, cpuStep_cjLoop, hsN2_mem]
  have hsN3_reg : ∀ r, sN3.reg r = sN2.reg r := by intro r; rw [hsN3]; exact cpuStep_cjLoop_reg _ _
  have hN3_pres : ∀ r, r ≠ 0#5 → r ≠ 15#5 → r ≠ 16#5 → sN3.reg r = sN.reg r := by
    intro r h0 h15 h16; rw [hsN3_reg, hsN2_ne r h0 h15, hsN1_ne r h0 h16]
  obtain ⟨fSail, fCpu, evs_ih, hw_ih, hf_pc, hf_pres, hok_ih, hov_ih, hevs_ih⟩ :=
    ih_next accNext (idx + 1) sailN3 sN3 (by omega) haccN_lt hbN3 hagN3 hsN3_pc hsN3_mem
      (hN3_pres 10#5 (by decide) (by decide) (by decide) |>.trans hN10)
      (hN3_pres 13#5 (by decide) (by decide) (by decide) |>.trans hN13)
      (hN3_pres 14#5 (by decide) (by decide) (by decide) |>.trans hN14)
      (hsN3_reg 15#5 |>.trans hsN2_15)
      (hsN3_reg 16#5 |>.trans (hsN2_ne 16#5 (by decide) (by decide)) |>.trans hsN1_16)
      (hN3_pres 5#5 (by decide) (by decide) (by decide) |>.trans hN5)
      (hN3_pres 1#5 (by decide) (by decide) (by decide) |>.trans hN1)
      (fun r hr => by
        obtain ⟨hn0, _, _, _, _, _, hn15, hn16, _⟩ := lp64d_preserved_ne hr
        rw [hN3_pres _ hn0 hn15 hn16]; exact hpresN r hr)
  let evs :=
    { pc := sN.pc, sp := sN.reg 2#5, accesses := dataAccessesAt sN iAddi16_48, target := none } ::
    { pc := sN1.pc, sp := sN1.reg 2#5, accesses := dataAccessesAt sN1 iCaddi15_m1, target := none } ::
    { pc := sN2.pc, sp := sN2.reg 2#5, accesses := dataAccessesAt sN2 iCjLoop, target := none } :: evs_ih
  have hwalk : SailWalk e.canRead sailN sN fSail fCpu evs := by
    refine .step rfl hstN1 hsN1 hagN1 ?_
    refine .step rfl hstN2 hsN2 hagN2 ?_
    exact .step rfl hstN3 hsN3 hagN3 hw_ih
  have hevN0 : dataAccessesAt sN iAddi16_48 = [] := rfl
  have hevN1 : dataAccessesAt sN1 iCaddi15_m1 = [] := rfl
  have hevN2 : dataAccessesAt sN2 iCjLoop = [] := rfl
  refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres, ?_, ?_, ?_⟩
  · intro w hw
    have hok_w := hok_ih w hw
    refine ⟨fun hle => ?_, fun hgt => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hok_w.1 hle
      refine ⟨h1, h2, ?_, ?_⟩
      · simp only [evs, List.flatMap_cons, hevN0, hevN1, hevN2, h3, List.nil_append]
      · simp only [evs, List.length_cons, h4]
    · obtain ⟨h1, h2, h3, h4⟩ := hok_w.2 hgt
      refine ⟨h1, h2, ?_, ?_⟩
      · simp only [evs, List.flatMap_cons, hevN0, hevN1, hevN2, h3, List.nil_append]
      · simp only [evs, List.length_cons, h4]
  · intro herr
    obtain ⟨h1, h2, h3, h4⟩ := hov_ih herr
    refine ⟨h1, h2, ?_, ?_⟩
    · simp only [evs, List.flatMap_cons, hevN0, hevN1, hevN2, h3, List.nil_append]
    · simp only [evs, List.length_cons, h4]
  · intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hev'
    · exact ⟨rfl, hspN⟩
    · exact ⟨rfl, hsN1_ne 2#5 (by decide) (by decide) |>.trans hspN⟩
    · exact ⟨rfl, hsN2_ne 2#5 (by decide) (by decide) |>.trans (hsN1_ne 2#5 (by decide) (by decide)) |>.trans hspN⟩
    · exact hevs_ih ev hev'

private theorem eval_loop_succ (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (rem' : Nat)
    (ih : ∀ (acc idx : Nat) (sailL : SailMachine) (sL : CPU),
      idx + rem' = withdrawalsCount m a →
      acc < 2 ^ 64 →
      ScalarBoard sailL → StateAgrees e.canRead sailL sL →
      sL.pc = e.base + 0x0a#64 →
      sL.mem = e.cpu.mem →
      sL.reg 10#5 = addr a.state →
      sL.reg 13#5 = addr a.out →
      sL.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sL.reg 15#5 = BitVec.ofNat 64 rem' →
      sL.reg 16#5 = addr (withdrawalAddr a idx) →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailL sL fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ w : Nat, withdrawnSumLoop m a acc rem' idx = .ok w →
          (w ≤ targetBalance m a →
            fCpu.reg 10#5 = 0#64 ∧
            fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem' idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem' idx + 17) ∧
          (targetBalance m a < w →
            fCpu.reg 10#5 = 4#64 ∧
            fCpu.mem = e.cpu.mem ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem' idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem' idx + 15)) ∧
        (withdrawnSumLoop m a acc rem' idx = .error .overflow →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem' idx ∧
          evs.length = expectedLoopSteps m a acc rem' idx) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5)) :
    ∀ (acc idx : Nat) (sailL : SailMachine) (sL : CPU),
      idx + (rem' + 1) = withdrawalsCount m a →
      acc < 2 ^ 64 →
      ScalarBoard sailL → StateAgrees e.canRead sailL sL →
      sL.pc = e.base + 0x0a#64 →
      sL.mem = e.cpu.mem →
      sL.reg 10#5 = addr a.state →
      sL.reg 13#5 = addr a.out →
      sL.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sL.reg 15#5 = BitVec.ofNat 64 (rem' + 1) →
      sL.reg 16#5 = addr (withdrawalAddr a idx) →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailL sL fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ w : Nat, withdrawnSumLoop m a acc (rem' + 1) idx = .ok w →
          (w ≤ targetBalance m a →
            fCpu.reg 10#5 = 0#64 ∧
            fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc (rem' + 1) idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a acc (rem' + 1) idx + 17) ∧
          (targetBalance m a < w →
            fCpu.reg 10#5 = 4#64 ∧
            fCpu.mem = e.cpu.mem ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc (rem' + 1) idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a acc (rem' + 1) idx + 15)) ∧
        (withdrawnSumLoop m a acc (rem' + 1) idx = .error .overflow →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc (rem' + 1) idx ∧
          evs.length = expectedLoopSteps m a acc (rem' + 1) idx) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  intro acc idx sailL sL hsum hacc_lt hbL hagL hpcL hmemL ha10 ha13 ha14 ha15 ha16 ht0 hra hpres
  have hfix' := hfix
  obtain ⟨v, _, hvp, hvImg⟩ := hfix'
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    (hvImg.2.2.2.1 ▸ hadm.board).2
  have hmem_m := hadm.memory
  have hrp := hadm.readPerm
  have hent' := hent
  obtain ⟨_, _, _, _, _, _, _, _, hwa8, hfit_w, _, _, _⟩ := hent'
  have hidx : idx < withdrawalsCount m a := by omega
  have hsp_eq : sL.reg 2#5 = e.cpu.reg 2#5 := hpres 2 (by decide)
  have hrem_lt : rem' + 1 < 2 ^ 64 := by
    have hwc := GetBalanceAfterWithdrawals.u64At_lt m (a.withdrawals + 16)
    change withdrawalsCount m a < 2 ^ 64 at hwc; omega
  have hfit_wval := fits_wdr_field m a hfit_w hidx (foff := 8) (by decide)
  have hfit_wamt := fits_wdr_field m a hfit_w hidx (foff := 40) (by decide)
  have hwin_wval : RAMWindow (addr (withdrawalAddr a idx + 8)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_wval (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))))
  have hwin_wamt : RAMWindow (addr (withdrawalAddr a idx + 40)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_wamt (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))))
  have hspan_wval : canReadSpan e.canRead (addr (withdrawalAddr a idx + 8)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))))
  have hspan_wamt : canReadSpan e.canRead (addr (withdrawalAddr a idx + 40)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))))
  have hal_wval : (addr (withdrawalAddr a idx + 8)).toNat % 8 = 0 := by
    have hw8 : a.withdrawals % 8 = 0 := hwa8
    unfold Fits at hfit_wval; unfold withdrawalAddr at hfit_wval ⊢; unfold withdrawalStride at hfit_wval ⊢
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + idx * 48 + 8 < 2 ^ 64)]; omega
  have hal_wamt : (addr (withdrawalAddr a idx + 40)).toNat % 8 = 0 := by
    have hw8 : a.withdrawals % 8 = 0 := hwa8
    unfold Fits at hfit_wamt; unfold withdrawalAddr at hfit_wamt ⊢; unfold withdrawalStride at hfit_wamt ⊢
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + idx * 48 + 40 < 2 ^ 64)]; omega
  have hval_wval : read64Mem e.cpu.mem (addr (withdrawalAddr a idx + 8)) =
      BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_wval]; rfl
  have hval_wamt : read64Mem e.cpu.mem (addr (withdrawalAddr a idx + 40)) =
      BitVec.ofNat 64 (withdrawalAmount m a idx) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_wamt]; rfl
  have hea_wval : addr (withdrawalAddr a idx) + 8#64 = addr (withdrawalAddr a idx + 8) := by
    unfold Fits at hfit_wval
    rw [addr_add_nat _ 8 (by omega)]
  have hea_wamt : addr (withdrawalAddr a idx) + 40#64 = addr (withdrawalAddr a idx + 40) := by
    unfold Fits at hfit_wamt
    rw [addr_add_nat _ 40 (by omega)]
  have hea_wnext : addr (withdrawalAddr a idx) + 0x30#64 = addr (withdrawalAddr a (idx + 1)) := by
    unfold withdrawalAddr withdrawalStride
    change BitVec.ofNat 64 (a.withdrawals + 24 + idx * 48) + BitVec.ofNat 64 48 =
      BitVec.ofNat 64 (a.withdrawals + 24 + (idx + 1) * 48)
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hoff_0a : 0x0a + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_0c : 0x0c + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_10 : 0x10 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_14 : 0x14 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_18 : 0x18 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_1c : 0x1c + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_20 : 0x20 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_22 : 0x22 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_26 : 0x26 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_28 : 0x28 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  -- 0x0a: c.beqz x15, +0x20 (not taken)
  obtain ⟨sail1, hst1, hb1, hag1⟩ :=
    step_cbeqz15 a.preset sailL sL e.base 0x0a hoff_0a (by decide) (ch_0a a.preset)
      hbL hagL (hmemL ▸ hpl) him hpcL
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iCbeqz15 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hnz : sL.reg 15#5 ≠ 0#64 := by
    rw [ha15]; intro h0; have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht; omega
  have hs1_pc : s1.pc = e.base + 0x0c#64 := by
    rw [hs1, cpuStep_cbeqz15]; simp only [hnz, ↓reduceIte, cpuAdvance, hpcL]; exact pc_step e.base 0x0a 2
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_cbeqz15, hmemL]
  have hs1_reg : ∀ r, s1.reg r = sL.reg r := by intro r; rw [hs1]; exact cpuStep_cbeqz15_reg _ _
  -- 0x0c: ld x6, 8(x16)
  have h8se : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  have hea1 : s1.reg 16#5 + (8#12 : BitVec 12).signExtend 64 = addr (withdrawalAddr a idx + 8) := by
    rw [hs1_reg, ha16, h8se, hea_wval]
  obtain ⟨sail2, hst2, hb2, hag2⟩ :=
    step_i_ld_off a.preset sail1 s1 e.base 0x0c hoff_0c (by decide)
      0x00883303#32 (cw_0c a.preset) (nrvc_0c a.preset)
      8#12 16#5 6#5 (dec_ld6_8 sail1 hb1) hb1 hag1 (hs1_mem ▸ hpl) him hs1_pc
      (hea1 ▸ hwin_wval) (hea1 ▸ hal_wval) (hea1 ▸ hspan_wval)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLd6_8 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pc : s2.pc = e.base + 0x10#64 := by
    rw [hs2, cpuStep_ld6_8, cpuPut_pc, cpuAdvance_pc, hs1_pc]; exact pc_step e.base 0x0c 4
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_ld6_8, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
    rw [hs2, cpuStep_ld6_8, cpuPut_reg_eq _ (by decide), hs1_mem]
    rw [show s1.reg 16#5 + 8#64 = addr (withdrawalAddr a idx + 8) from by rw [← h8se]; exact hea1, hval_wval]
  have hs2_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → s2.reg r = s1.reg r := by
    intro r h0 h6; rw [hs2, cpuStep_ld6_8]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
  -- 0x10: bne x6, x14, +0x12
  obtain ⟨sail3, hst3, hb3, hag3⟩ :=
    step_bne6_14 a.preset sail2 s2 e.base 0x10 hoff_10 (by decide) (cw_10 a.preset)
      (nrvc_10 a.preset) hb2 hag2 (hs2_mem ▸ hpl) him hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iBne6_14 := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_bne6_14, hs2_mem]
  have hs3_reg : ∀ r, s3.reg r = s2.reg r := by intro r; rw [hs3]; exact cpuStep_bne6_14_reg _ _
  have hwval_lt : withdrawalValidatorIndex m a idx < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m (withdrawalAddr a idx + 8)
  have htvi_lt : targetValidatorIndex m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m a.validator_index
  have hcmp_val : (s2.reg 6#5 ≠ s2.reg 14#5) ↔
      (withdrawalValidatorIndex m a idx ≠ targetValidatorIndex m a) := by
    rw [hs2_6, hs2_ne 14#5 (by decide) (by decide), hs1_reg, ha14]
    constructor
    · intro h he; apply h; rw [he]
    · intro h he; apply h
      have ht := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwval_lt, Nat.mod_eq_of_lt htvi_lt] at ht
      exact ht
  have hev0 : dataAccessesAt sL iCbeqz15 = [] := rfl
  have hev1 : dataAccessesAt s1 iLd6_8 = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] := by
    simp only [dataAccessesAt]; rw [hea1]
  have hev2 : dataAccessesAt s2 iBne6_14 = [] := rfl
  have hloop_next := eval_loop_next e m a hfix hadm rem' idx ih hpl him hrem_lt hea_wnext hsum
  by_cases heq : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
  · -- Match case: falls through to `0x14`
    have hnot_bne : ¬(s2.reg 6#5 ≠ s2.reg 14#5) := by rw [hcmp_val]; omega
    have hs3_pc : s3.pc = e.base + 0x14#64 := by
      rw [hs3, cpuStep_bne6_14]; simp only [hnot_bne, ↓reduceIte, cpuAdvance, hs2_pc]; exact pc_step e.base 0x10 4
    -- 0x14: ld x6, 40(x16)
    have h40se : (40#12 : BitVec 12).signExtend 64 = 40#64 := rfl
    have hea3 : s3.reg 16#5 + (40#12 : BitVec 12).signExtend 64 = addr (withdrawalAddr a idx + 40) := by
      rw [hs3_reg, hs2_ne 16#5 (by decide) (by decide), hs1_reg, ha16, h40se, hea_wamt]
    obtain ⟨sail4, hst4, hb4, hag4⟩ :=
      step_i_ld_off a.preset sail3 s3 e.base 0x14 hoff_14 (by decide)
        0x02883303#32 (cw_14 a.preset) (nrvc_14 a.preset)
        40#12 16#5 6#5 (dec_ld6_40 sail3 hb3) hb3 hag3 (hs3_mem ▸ hpl) him hs3_pc
        (hea3 ▸ hwin_wamt) (hea3 ▸ hal_wamt) (hea3 ▸ hspan_wamt)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLd6_40 := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_pc : s4.pc = e.base + 0x18#64 := by
      rw [hs4, cpuStep_ld6_40, cpuPut_pc, cpuAdvance_pc, hs3_pc]; exact pc_step e.base 0x14 4
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_ld6_40, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_6 : s4.reg 6#5 = BitVec.ofNat 64 (withdrawalAmount m a idx) := by
      rw [hs4, cpuStep_ld6_40, cpuPut_reg_eq _ (by decide), hs3_mem]
      rw [show s3.reg 16#5 + 40#64 = addr (withdrawalAddr a idx + 40) from by rw [← h40se]; exact hea3, hval_wamt]
    have hs4_ne : ∀ r, r ≠ 0#5 → r ≠ 6#5 → s4.reg r = s3.reg r := by
      intro r h0 h6; rw [hs4, cpuStep_ld6_40]; rw [cpuPut_reg_ne _ h0 h6 _, cpuAdvance_reg]
    -- 0x18: add x7, x5, x6
    obtain ⟨sail5, hst5, hb5, hag5⟩ :=
      step_r_add_sub a.preset sail4 s4 e.base 0x18 hoff_18 (by decide)
        0x006283b3#32 (cw_18 a.preset) (nrvc_18 a.preset)
        6#5 5#5 7#5 .ADD (Or.inl rfl) (dec_add7_5_6 sail4 hb4)
        hb4 hag4 (hs4_mem ▸ hpl) him hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iAdd7_5_6 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pc : s5.pc = e.base + 0x1c#64 := by
      rw [hs5, cpuStep_add7_5_6, cpuPut_pc, cpuAdvance_pc, hs4_pc]; exact pc_step e.base 0x18 4
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_add7_5_6, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs5, cpuStep_add7_5_6, cpuPut_reg_ne _ (by decide) (by decide) _, cpuAdvance_reg,
        hs4_ne 5#5 (by decide) (by decide), hs3_reg, hs2_ne 5#5 (by decide) (by decide), hs1_reg, ht0]
    have hs5_7 : s5.reg 7#5 = BitVec.ofNat 64 acc + BitVec.ofNat 64 (withdrawalAmount m a idx) := by
      rw [hs5, cpuStep_add7_5_6, cpuPut_reg_eq _ (by decide),
        hs4_ne 5#5 (by decide) (by decide), hs3_reg, hs2_ne 5#5 (by decide) (by decide), hs1_reg, ht0, hs4_6]
    have hs5_ne : ∀ r, r ≠ 0#5 → r ≠ 7#5 → s5.reg r = s4.reg r := by
      intro r h0 h7; rw [hs5, cpuStep_add7_5_6]; rw [cpuPut_reg_ne _ h0 h7 _, cpuAdvance_reg]
    have hs5_pres_reg : ∀ r, r ≠ 0#5 → r ≠ 6#5 → r ≠ 7#5 → s5.reg r = sL.reg r := by
      intro r h0 h6 h7
      rw [hs5_ne r h0 h7, hs4_ne r h0 h6, hs3_reg, hs2_ne r h0 h6, hs1_reg]
    -- 0x1c: bltu x7, x5, err
    obtain ⟨sail6, hst6, hb6, hag6⟩ :
        ∃ m', stepScalar.run sail5 = .ok (some (iBltuErr a.preset)) m' ∧
          ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s5 (iBltuErr a.preset)) := by
      cases hpr : a.preset
      · exact step_bltuErr_main sail5 s5 e.base 0x1c (by decide) (by decide) mw_1c (by decide)
          hb5 hag5 (hs5_mem ▸ (hpr ▸ hpl)) (hpr ▸ him) hs5_pc
      · exact step_bltuErr_min sail5 s5 e.base 0x1c (by decide) (by decide) nw_1c (by decide)
          hb5 hag5 (hs5_mem ▸ (hpr ▸ hpl)) (hpr ▸ him) hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iBltuErr a.preset) := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_bltuErr, hs5_mem]
    have hs6_reg : ∀ r, s6.reg r = s5.reg r := by intro r; rw [hs6]; exact cpuStep_bltuErr_reg _ _ _
    have hwamt_lt : withdrawalAmount m a idx < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m (withdrawalAddr a idx + 40)
    have hev3 : dataAccessesAt s3 iLd6_40 = [⟨false, addr (withdrawalAddr a idx + 40), 8⟩] := by
      simp only [dataAccessesAt]; rw [hea3]
    have hev4 : dataAccessesAt s4 iAdd7_5_6 = [] := rfl
    have hev5 : dataAccessesAt s5 (iBltuErr a.preset) = [] := rfl
    by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
    · -- No overflow: `(s5.reg 7).toNat = acc + amt ≥ acc = (s5.reg 5).toNat`
      have hs5_7_val : s5.reg 7#5 = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
        rw [hs5_7]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hwamt_lt, Nat.mod_eq_of_lt hov]
      have hnot_ov : ¬((s5.reg 7#5).toNat < (s5.reg 5#5).toNat) := by
        rw [hs5_7_val, hs5_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt hacc_lt]
        omega
      have hs6_pc : s6.pc = e.base + 0x20#64 := by
        rw [hs6, cpuStep_bltuErr]; simp only [hnot_ov, ↓reduceIte, cpuAdvance, hs5_pc]; exact pc_step e.base 0x1c 4
      -- 0x20: c.mv x5, x7
      obtain ⟨sail7, hst7, hb7, hag7⟩ :=
        step_cmv5_7 a.preset sail6 s6 e.base 0x20 hoff_20 (by decide) (ch_20 a.preset)
          hb6 hag6 (hs6_mem ▸ hpl) him hs6_pc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCmv5_7 := ⟨_, rfl⟩
      rw [← hs7] at hag7
      have hs7_pc : s7.pc = e.base + 0x22#64 := by
        rw [hs7, cpuStep_cmv5_7, cpuPut_pc, cpuAdvance_pc, hs6_pc]; exact pc_step e.base 0x20 2
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_cmv5_7, cpuPut_mem, cpuAdvance_mem, hs6_mem]
      have hs7_5 : s7.reg 5#5 = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
        rw [hs7, cpuStep_cmv5_7, cpuPut_reg_eq _ (by decide), hs6_reg, hs5_7_val]
      have hs7_ne : ∀ r, r ≠ 0#5 → r ≠ 5#5 → s7.reg r = s6.reg r := by
        intro r h0 h5; rw [hs7, cpuStep_cmv5_7]; rw [cpuPut_reg_ne _ h0 h5 _, cpuAdvance_reg]
      have h7_pres : ∀ r, r ≠ 0#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s7.reg r = sL.reg r := by
        intro r h0 h5 h6 h7; rw [hs7_ne r h0 h5, hs6_reg, hs5_pres_reg r h0 h6 h7]
      obtain ⟨fSail, fCpu, evs_n, hw_n, hf_pc, hf_pres, hok_n, hov_n, hevs_n⟩ :=
        hloop_next (acc + withdrawalAmount m a idx) hov sail7 s7 hb7 hag7 hs7_pc hs7_mem
          (h7_pres 10#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha10)
          (h7_pres 13#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha13)
          (h7_pres 14#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha14)
          (h7_pres 15#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha15)
          (h7_pres 16#5 (by decide) (by decide) (by decide) (by decide) |>.trans ha16)
          hs7_5
          (h7_pres 1#5 (by decide) (by decide) (by decide) (by decide) |>.trans hra)
          (fun r hr => by
            obtain ⟨hn0, hn5, hn6, hn7, _, _, _, _, _⟩ := lp64d_preserved_ne hr
            rw [h7_pres _ hn0 hn5 hn6 hn7]; exact hpres r hr)
      let evs :=
        { pc := sL.pc, sp := sL.reg 2#5, accesses := dataAccessesAt sL iCbeqz15, target := none } ::
        { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 iLd6_8, target := none } ::
        { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 iBne6_14, target := none } ::
        { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccessesAt s3 iLd6_40, target := none } ::
        { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccessesAt s4 iAdd7_5_6, target := none } ::
        { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccessesAt s5 (iBltuErr a.preset), target := none } ::
        { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccessesAt s6 iCmv5_7, target := none } :: evs_n
      have hwalk : SailWalk e.canRead sailL sL fSail fCpu evs := by
        refine .step rfl hst1 hs1 hag1 ?_
        refine .step rfl hst2 hs2 hag2 ?_
        refine .step rfl hst3 hs3 hag3 ?_
        refine .step rfl hst4 hs4 hag4 ?_
        refine .step rfl hst5 hs5 hag5 ?_
        refine .step rfl hst6 hs6 hag6 ?_
        exact .step rfl hst7 hs7 hag7 hw_n
      have hev6 : dataAccessesAt s6 iCmv5_7 = [] := rfl
      refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres, ?_, ?_, ?_⟩
      · intro w hw
        simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw
        have hok_w := hok_n w hw
        refine ⟨fun hle => ?_, fun hgt => ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hok_w.1 hle
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
              List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, h3,
              List.cons_append, List.nil_append]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
        · obtain ⟨h1, h2, h3, h4⟩ := hok_w.2 hgt
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
              List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, h3,
              List.cons_append, List.nil_append]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
      · intro herr
        simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at herr
        obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
            List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, h3,
            List.cons_append, List.nil_append]
        · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, hsp_eq⟩
        · exact ⟨rfl, hs1_reg 2#5 |>.trans hsp_eq⟩
        · exact ⟨rfl, hs2_ne 2#5 (by decide) (by decide) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs3_reg 2#5 |>.trans (hs2_ne 2#5 (by decide) (by decide)) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs4_ne 2#5 (by decide) (by decide) |>.trans (hs3_reg 2#5) |>.trans (hs2_ne 2#5 (by decide) (by decide)) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs5_pres_reg 2#5 (by decide) (by decide) (by decide) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs6_reg 2#5 |>.trans (hs5_pres_reg 2#5 (by decide) (by decide) (by decide)) |>.trans hsp_eq⟩
        · exact hevs_n ev hev'
    · -- Overflow: `2^64 ≤ acc + amt`, wraps modulo `2^64` so `(s5.reg 7).toNat < acc`!
      have hs5_7_val : s5.reg 7#5 = BitVec.ofNat 64 (acc + withdrawalAmount m a idx - 2 ^ 64) := by
        rw [hs5_7]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hwamt_lt]
        have hsub_lt : acc + withdrawalAmount m a idx - 2 ^ 64 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        have hlhs : (acc + withdrawalAmount m a idx) % 2 ^ 64 = acc + withdrawalAmount m a idx - 2 ^ 64 := by
          have heq' : acc + withdrawalAmount m a idx = 2 ^ 64 + (acc + withdrawalAmount m a idx - 2 ^ 64) := by omega
          rw [heq', Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]; omega
        exact hlhs
      have hlt_ov : (s5.reg 7#5).toNat < (s5.reg 5#5).toNat := by
        rw [hs5_7_val, hs5_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : acc + withdrawalAmount m a idx - 2 ^ 64 < 2 ^ 64),
          Nat.mod_eq_of_lt hacc_lt]
        omega
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := by
        rw [hs6, cpuStep_bltuErr]; simp only [hlt_ov, ↓reduceIte, hs5_pc]
        cases a.preset
        · exact pc_step e.base 0x1c 0x46
        · exact pc_step e.base 0x1c 0x42
      have h6_pres : ∀ r, r ≠ 0#5 → r ≠ 6#5 → r ≠ 7#5 → s6.reg r = sL.reg r := by
        intro r h0 h6 h7; rw [hs6_reg, hs5_pres_reg r h0 h6 h7]
      obtain ⟨fSail, fCpu, evs_e, hwe, hf_pc, hf_mem, hf_10, hf_pres, hacc_e, hlen_e, hevs_e⟩ :=
        step_err_tail a.preset e.base (e.cpu.reg 1#5) hadm.raEven hpl him
          sail6 s6 hb6 hag6 hs6_pc hs6_mem (h6_pres 1#5 (by decide) (by decide) (by decide) |>.trans hra)
      have hf_pres' : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        obtain ⟨hn0, _, hn6, hn7, _, _, _, _, _⟩ := lp64d_preserved_ne hr
        rw [hf_pres r hr, h6_pres _ hn0 hn6 hn7]; exact hpres r hr
      let evs :=
        { pc := sL.pc, sp := sL.reg 2#5, accesses := dataAccessesAt sL iCbeqz15, target := none } ::
        { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 iLd6_8, target := none } ::
        { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 iBne6_14, target := none } ::
        { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccessesAt s3 iLd6_40, target := none } ::
        { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccessesAt s4 iAdd7_5_6, target := none } ::
        { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccessesAt s5 (iBltuErr a.preset), target := none } :: evs_e
      have hwalk : SailWalk e.canRead sailL sL fSail fCpu evs := by
        refine .step rfl hst1 hs1 hag1 ?_
        refine .step rfl hst2 hs2 hag2 ?_
        refine .step rfl hst3 hs3 hag3 ?_
        refine .step rfl hst4 hs4 hag4 ?_
        refine .step rfl hst5 hs5 hag5 ?_
        exact .step rfl hst6 hs6 hag6 hwe
      refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres', ?_, ?_, ?_⟩
      · intro w hw; simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw; cases hw
      · intro _
        refine ⟨hf_10, hf_mem, ?_, by simp [evs, expectedLoopSteps, heq, hov, hlen_e]⟩
        simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte,
          List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hacc_e,
          List.cons_append, List.nil_append]
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, hsp_eq⟩
        · exact ⟨rfl, hs1_reg 2#5 |>.trans hsp_eq⟩
        · exact ⟨rfl, hs2_ne 2#5 (by decide) (by decide) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs3_reg 2#5 |>.trans (hs2_ne 2#5 (by decide) (by decide)) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs4_ne 2#5 (by decide) (by decide) |>.trans (hs3_reg 2#5) |>.trans (hs2_ne 2#5 (by decide) (by decide)) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
        · exact ⟨rfl, hs5_pres_reg 2#5 (by decide) (by decide) (by decide) |>.trans hsp_eq⟩
        · obtain ⟨ht, hsp'⟩ := hevs_e ev hev'
          exact ⟨ht, hsp'.trans (h6_pres 2#5 (by decide) (by decide) (by decide)) |>.trans hsp_eq⟩
  · -- Mismatch case: jumps to `0x22` via `bne`
    have hne_bne : s2.reg 6#5 ≠ s2.reg 14#5 := by rw [hcmp_val]; exact heq
    have hs3_pc : s3.pc = e.base + 0x22#64 := by
      rw [hs3, cpuStep_bne6_14, ite_eq_left hne_bne, hs2_pc]; exact pc_step e.base 0x10 0x12
    have h3_pres : ∀ r, r ≠ 0#5 → r ≠ 6#5 → s3.reg r = sL.reg r := by
      intro r h0 h6; rw [hs3_reg, hs2_ne r h0 h6, hs1_reg]
    obtain ⟨fSail, fCpu, evs_n, hw_n, hf_pc, hf_pres, hok_n, hov_n, hevs_n⟩ :=
      hloop_next acc hacc_lt sail3 s3 hb3 hag3 hs3_pc hs3_mem
        (h3_pres 10#5 (by decide) (by decide) |>.trans ha10)
        (h3_pres 13#5 (by decide) (by decide) |>.trans ha13)
        (h3_pres 14#5 (by decide) (by decide) |>.trans ha14)
        (h3_pres 15#5 (by decide) (by decide) |>.trans ha15)
        (h3_pres 16#5 (by decide) (by decide) |>.trans ha16)
        (h3_pres 5#5 (by decide) (by decide) |>.trans ht0)
        (h3_pres 1#5 (by decide) (by decide) |>.trans hra)
        (fun r hr => by
          obtain ⟨hn0, _, hn6, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
          rw [h3_pres _ hn0 hn6]; exact hpres r hr)
    let evs :=
      { pc := sL.pc, sp := sL.reg 2#5, accesses := dataAccessesAt sL iCbeqz15, target := none } ::
      { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 iLd6_8, target := none } ::
      { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 iBne6_14, target := none } :: evs_n
    have hwalk : SailWalk e.canRead sailL sL fSail fCpu evs := by
      refine .step rfl hst1 hs1 hag1 ?_
      refine .step rfl hst2 hs2 hag2 ?_
      exact .step rfl hst3 hs3 hag3 hw_n
    refine ⟨fSail, fCpu, evs, hwalk, hf_pc, hf_pres, ?_, ?_, ?_⟩
    · intro w hw
      simp only [withdrawnSumLoop, heq, ↓reduceIte] at hw
      have hok_w := hok_n w hw
      refine ⟨fun hle => ?_, fun hgt => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hok_w.1 hle
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte,
            List.flatMap_cons, hev0, hev1, hev2, h3,
            List.cons_append, List.nil_append]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · obtain ⟨h1, h2, h3, h4⟩ := hok_w.2 hgt
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte,
            List.flatMap_cons, hev0, hev1, hev2, h3,
            List.cons_append, List.nil_append]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
    · intro herr
      simp only [withdrawnSumLoop, heq, ↓reduceIte] at herr
      obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
      refine ⟨h1, h2, ?_, ?_⟩
      · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte,
          List.flatMap_cons, hev0, hev1, hev2, h3,
          List.cons_append, List.nil_append]
      · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev'
      · exact ⟨rfl, hsp_eq⟩
      · exact ⟨rfl, hs1_reg 2#5 |>.trans hsp_eq⟩
      · exact ⟨rfl, hs2_ne 2#5 (by decide) (by decide) |>.trans (hs1_reg 2#5) |>.trans hsp_eq⟩
      · exact hevs_n ev hev'


private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ (rem acc idx : Nat) (sailL : SailMachine) (sL : CPU),
      idx + rem = withdrawalsCount m a →
      acc < 2 ^ 64 →
      ScalarBoard sailL → StateAgrees e.canRead sailL sL →
      sL.pc = e.base + 0x0a#64 →
      sL.mem = e.cpu.mem →
      sL.reg 10#5 = addr a.state →
      sL.reg 13#5 = addr a.out →
      sL.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) →
      sL.reg 15#5 = BitVec.ofNat 64 rem →
      sL.reg 16#5 = addr (withdrawalAddr a idx) →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk e.canRead sailL sL fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ w : Nat, withdrawnSumLoop m a acc rem idx = .ok w →
          (w ≤ targetBalance m a →
            fCpu.reg 10#5 = 0#64 ∧
            fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem idx + 17) ∧
          (targetBalance m a < w →
            fCpu.reg 10#5 = 4#64 ∧
            fCpu.mem = e.cpu.mem ∧
            evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem idx ++
              [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
               ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
               ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩] ∧
            evs.length = expectedLoopSteps m a acc rem idx + 15)) ∧
        (withdrawnSumLoop m a acc rem idx = .error .overflow →
          fCpu.reg 10#5 = 4#64 ∧
          fCpu.mem = e.cpu.mem ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem idx ∧
          evs.length = expectedLoopSteps m a acc rem idx) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  intro rem
  induction rem with
  | zero => exact eval_loop_zero e m a hent hfix hadm
  | succ rem' ih => exact eval_loop_succ e m a hent hfix hadm rem' ih

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have hfix' := hfix
  obtain ⟨v, _, hvp, hvImg⟩ := hfix'
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hb0 : ScalarBoard e.sail := (hvImg.2.2.2.1 ▸ hadm.board).1
  have hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hvImg.2.2.2.1 ▸ hadm.board).2
  have hag0 : StateAgrees e.canRead e.sail e.cpu := hvImg.2.2.1 ▸ hadm.view
  have hmem_m := hadm.memory
  have hrp := hadm.readPerm
  have hpc0 : e.cpu.pc = e.base + 0#64 := by
    rw [hadm.pc, hvImg.2.1]
  have hent' := hent
  obtain ⟨_, hfit_st, _, _, hfit_bal, hvi8, hfit_vi, hlt_bal, hw8_ent, hfit_w, _, hfit_out, _⟩ := hent'
  have ha10 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, GetBalanceAfterWithdrawals.argsList] using hadm.argRegs 0 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have ha11 : e.cpu.reg 11#5 = addr a.validator_index := by
    simpa [argsList, GetBalanceAfterWithdrawals.argsList] using hadm.argRegs 1 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have ha12 : e.cpu.reg 12#5 = addr a.withdrawals := by
    simpa [argsList, GetBalanceAfterWithdrawals.argsList] using hadm.argRegs 2 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have ha13 : e.cpu.reg 13#5 = addr a.out := by
    simpa [argsList, GetBalanceAfterWithdrawals.argsList] using hadm.argRegs 3 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have hfit_wc := fits_wdr_cnt m a hfit_w
  have hwin_vi : RAMWindow (addr a.validator_index) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_vi (fun j hj => hrp _ (Or.inr (Or.inr (Or.inl (within_val_idx a hfit_vi j hj)))))
  have hwin_wc : RAMWindow (addr (a.withdrawals + 16)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_wc (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))))
  have hspan_vi : canReadSpan e.canRead (addr a.validator_index) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inr (Or.inr (Or.inl (within_val_idx a hfit_vi j hj)))))
  have hspan_wc : canReadSpan e.canRead (addr (a.withdrawals + 16)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))))
  have hal_vi : (addr a.validator_index).toNat % 8 = 0 := by
    unfold Fits at hfit_vi
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator_index < 2 ^ 64)]; exact hvi8
  have hal_wc : (addr (a.withdrawals + 16)).toNat % 8 = 0 := by
    have hw8 : a.withdrawals % 8 = 0 := hw8_ent
    unfold Fits at hfit_wc
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.withdrawals + 16 < 2 ^ 64)]; omega
  have hval_vi : read64Mem e.cpu.mem (addr a.validator_index) = BitVec.ofNat 64 (targetValidatorIndex m a) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_vi]; rfl
  have hval_wc : read64Mem e.cpu.mem (addr (a.withdrawals + 16)) = BitVec.ofNat 64 (withdrawalsCount m a) := by
    have hmem_eq : e.cpu.mem = m := funext hmem_m
    rw [hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_wc]; rfl
  have hea_wc : addr a.withdrawals + 16#64 = addr (a.withdrawals + 16) := by
    unfold Fits at hfit_wc; rw [addr_add_nat _ 16 (by omega)]
  have hea_wp : addr a.withdrawals + (0x18#12 : BitVec 12).signExtend 64 = addr (withdrawalAddr a 0) := by
    have h18 : (0x18#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 := rfl
    unfold withdrawalAddr
    rw [h18, ← BitVec.ofNat_add]; simp
  have hoff_00 : 0x00 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_02 : 0x02 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_04 : 0x04 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hoff_08 : 0x08 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  -- 0x00: c.ld x14, 0(x11)
  obtain ⟨sail1, hst1, hb1, hag1⟩ :=
    step_cld14 a.preset e.sail e.cpu e.base 0x00 hoff_00 (by decide) (ch_00 a.preset)
      hb0 hag0 hpl him hpc0 (ha11 ▸ hwin_vi) (ha11 ▸ hal_vi) (ha11 ▸ hspan_vi)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCld14 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pc : s1.pc = e.base + 0x02#64 := by
    rw [hs1, cpuStep_cld14, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_step e.base 0 2
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_cld14, cpuPut_mem, cpuAdvance_mem]
  have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 (targetValidatorIndex m a) := by
    rw [hs1, cpuStep_cld14, cpuPut_reg_eq _ (by decide), ha11, hval_vi]
  have hs1_ne : ∀ r, r ≠ 0#5 → r ≠ 14#5 → s1.reg r = e.cpu.reg r := by
    intro r h0 h14; rw [hs1, cpuStep_cld14]; rw [cpuPut_reg_ne _ h0 h14 _, cpuAdvance_reg]
  -- 0x02: c.ld x15, 16(x12)
  have hea1 : s1.reg 12#5 + 16#64 = addr (a.withdrawals + 16) := by
    rw [hs1_ne 12#5 (by decide) (by decide), ha12, hea_wc]
  obtain ⟨sail2, hst2, hb2, hag2⟩ :=
    step_cld15 a.preset sail1 s1 e.base 0x02 hoff_02 (by decide) (ch_02 a.preset)
      hb1 hag1 (hs1_mem ▸ hpl) him hs1_pc (hea1 ▸ hwin_wc) (hea1 ▸ hal_wc) (hea1 ▸ hspan_wc)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCld15 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pc : s2.pc = e.base + 0x04#64 := by
    rw [hs2, cpuStep_cld15, cpuPut_pc, cpuAdvance_pc, hs1_pc]; exact pc_step e.base 2 2
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_cld15, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 (withdrawalsCount m a) := by
    rw [hs2, cpuStep_cld15, cpuPut_reg_eq _ (by decide), hs1_mem, hea1, hval_wc]
  have hs2_ne : ∀ r, r ≠ 0#5 → r ≠ 15#5 → s2.reg r = s1.reg r := by
    intro r h0 h15; rw [hs2, cpuStep_cld15]; rw [cpuPut_reg_ne _ h0 h15 _, cpuAdvance_reg]
  -- 0x04: addi x16, x12, 24
  obtain ⟨sail3, hst3, hb3, hag3⟩ :=
    step_i_addi a.preset sail2 s2 e.base 0x04 hoff_04 (by decide)
      0x01860813#32 (cw_04 a.preset) (nrvc_04 a.preset)
      0x18#12 12#5 16#5 (dec_addi16_24 sail2 hb2) hb2 hag2 (hs2_mem ▸ hpl) him hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iAddi16_24 := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_pc : s3.pc = e.base + 0x08#64 := by
    rw [hs3, cpuStep_addi16_24, cpuPut_pc, cpuAdvance_pc, hs2_pc]; exact pc_step e.base 4 4
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_addi16_24, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_16 : s3.reg 16#5 = addr (withdrawalAddr a 0) := by
    rw [hs3, cpuStep_addi16_24, cpuPut_reg_eq _ (by decide),
      hs2_ne 12#5 (by decide) (by decide), hs1_ne 12#5 (by decide) (by decide), ha12]
    exact hea_wp
  have hs3_ne : ∀ r, r ≠ 0#5 → r ≠ 16#5 → s3.reg r = s2.reg r := by
    intro r h0 h16; rw [hs3, cpuStep_addi16_24]; rw [cpuPut_reg_ne _ h0 h16 _, cpuAdvance_reg]
  -- 0x08: c.li x5, 0
  obtain ⟨sail4, hst4, hb4, hag4⟩ :=
    step_c_li a.preset sail3 s3 e.base 0x08 hoff_08 (by decide)
      0x4281#16 (ch_08 a.preset) (by decide) 0#6 5#5 (dec_cli5_0 sail3 hb3)
      hb3 hag3 (hs3_mem ▸ hpl) him hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCli5_0 := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_pc : s4.pc = e.base + 0x0a#64 := by
    rw [hs4, cpuStep_cli5_0, cpuPut_pc, cpuAdvance_pc, hs3_pc]; exact pc_step e.base 8 2
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_cli5_0, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 0 := by
    rw [hs4, cpuStep_cli5_0, cpuPut_reg_eq _ (by decide)]
  have hs4_ne : ∀ r, r ≠ 0#5 → r ≠ 5#5 → s4.reg r = s3.reg r := by
    intro r h0 h5; rw [hs4, cpuStep_cli5_0]; rw [cpuPut_reg_ne _ h0 h5 _, cpuAdvance_reg]
  have hs4_pres : ∀ r, r ≠ 0#5 → r ≠ 5#5 → r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 →
      s4.reg r = e.cpu.reg r := by
    intro r h0 h5 h14 h15 h16
    rw [hs4_ne r h0 h5, hs3_ne r h0 h16, hs2_ne r h0 h15, hs1_ne r h0 h14]
  obtain ⟨fSail, fCpu, evs_l, hw_l, hf_pc, hf_pres, hok_l, hov_l, hevs_l⟩ :=
    eval_loop e m a hent hfix hadm (withdrawalsCount m a) 0 0 sail4 s4 (Nat.zero_add _) (by decide)
      hb4 hag4 hs4_pc hs4_mem
      (hs4_pres 10#5 (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans ha10)
      (hs4_pres 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans ha13)
      (hs4_ne 14#5 (by decide) (by decide) |>.trans (hs3_ne 14#5 (by decide) (by decide)) |>.trans (hs2_ne 14#5 (by decide) (by decide)) |>.trans hs1_14)
      (hs4_ne 15#5 (by decide) (by decide) |>.trans (hs3_ne 15#5 (by decide) (by decide)) |>.trans hs2_15)
      (hs4_ne 16#5 (by decide) (by decide) |>.trans hs3_16)
      hs4_5
      (hs4_pres 1#5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun r hr => by
        obtain ⟨hn0, hn5, _, _, _, hn14, hn15, hn16, _⟩ := lp64d_preserved_ne hr
        exact hs4_pres _ hn0 hn5 hn14 hn15 hn16)
  let evs :=
    { pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := dataAccessesAt e.cpu iCld14, target := none } ::
    { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccessesAt s1 iCld15, target := none } ::
    { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccessesAt s2 iAddi16_24, target := none } ::
    { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccessesAt s3 iCli5_0, target := none } :: evs_l
  have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs := by
    refine .step rfl hst1 hs1 hag1 ?_
    refine .step rfl hst2 hs2 hag2 ?_
    refine .step rfl hst3 hs3 hag3 ?_
    exact .step rfl hst4 hs4 hag4 hw_l
  have ha0 : dataAccessesAt e.cpu iCld14 = [⟨false, addr a.validator_index, 8⟩] := by
    simp only [dataAccessesAt]; rw [ha11]
  have ha1 : dataAccessesAt s1 iCld15 = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
    simp only [dataAccessesAt]; rw [hea1]
  have ha2 : dataAccessesAt s2 iAddi16_24 = [] := rfl
  have ha3 : dataAccessesAt s3 iCli5_0 = [] := rfl
  have hevs_tgt : ∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev'
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hs1_ne 2#5 (by decide) (by decide)⟩
    · exact ⟨rfl, hs2_ne 2#5 (by decide) (by decide) |>.trans (hs1_ne 2#5 (by decide) (by decide))⟩
    · exact ⟨rfl, hs3_ne 2#5 (by decide) (by decide) |>.trans (hs2_ne 2#5 (by decide) (by decide)) |>.trans (hs1_ne 2#5 (by decide) (by decide))⟩
    · exact hevs_l ev hev'
  have hcalls : Contract.calls e evs = [] := by
    unfold Contract.calls
    rw [List.filterMap_eq_nil_iff]
    intro ev hev; simp [(hevs_tgt ev hev).1]
  have hstack : Contract.stackUse e evs = 0 := by
    unfold Contract.stackUse
    have hzero : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5) →
        (xs.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx : (e.cpu.reg 2 - x.sp).toNat = 0 := by
          rw [hxs x (by simp)]; simp [BitVec.sub_self]
        simp only [List.map_cons, List.foldl_cons, hx, Nat.max_self]
        exact ih (fun y hy => hxs y (by simp [hy]))
    exact hzero evs (fun ev hev => (hevs_tgt ev hev).2)
  have hreads_loop : ∀ (rem acc idx : Nat), idx + rem ≤ withdrawalsCount m a →
      ∀ da ∈ expectedLoopAccesses m a acc rem idx,
        da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
    intro rem; induction rem with
    | zero => intro acc idx _ da hda; simp [expectedLoopAccesses] at hda
    | succ rem' ih =>
      intro acc idx hle da hda
      have hidx : idx < withdrawalsCount m a := by omega
      unfold expectedLoopAccesses at hda
      split at hda
      · dsimp only at hda; split at hda
        · simp only [List.mem_cons] at hda
          rcases hda with rfl | rfl | hda
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))
          · exact ih _ (idx + 1) (by omega) da hda
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with rfl | rfl
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))
      · simp only [List.mem_cons] at hda
        rcases hda with rfl | hda
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx (by decide) j hj)))
        · exact ih acc (idx + 1) (by omega) da hda
  have hreads_all : ∀ da ∈ expectedAccesses m a,
      (da.write = false → ∀ p ∈ DataAccess.addresses da, spec.readable m a p) ∧
      (da.write = true → ∀ p ∈ DataAccess.addresses da, spec.writable m a p) := by
    have hpre_r : ∀ da ∈ [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩],
        da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
      intro da hda
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr (Or.inl (within_val_idx a hfit_vi j hj)))
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))
    have htail_r : ∀ da ∈ [
        ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩,
        ⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
        ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩],
        da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
      intro da hda
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (within_state_field a hfit_st _ (balances_count_offset_fits a.preset) j hj)
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (within_state_field a hfit_st _ (balances_offset_fits a.preset) j hj)
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inl (within_bal_elem m a hfit_bal hlt_bal j hj))
    intro da hda
    unfold expectedAccesses at hda
    cases hexp : expectedWithdrawn m a <;> simp only [hexp] at hda
    · simp only [List.mem_append] at hda
      rcases hda with h | h
      · have hr := hpre_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
      · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
        exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
    · split at hda
      · simp only [List.mem_append, List.mem_singleton] at hda
        rcases hda with ((h | h) | h) | rfl
        · have hr := hpre_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
          exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := htail_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · refine ⟨(fun hw => by cases hw), fun _ p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_out a hfit_out j hj
      · simp only [List.mem_append] at hda
        rcases hda with (h | h) | h
        · have hr := hpre_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
          exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · have hr := htail_r da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
  have hcore :
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.result m a (fCpu.reg 10#5).toNat fCpu.mem ∧
      (∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p → fCpu.mem p = m p) := by
    have hacc_pre : evs.flatMap Event.accesses =
        [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩] ++
        evs_l.flatMap Event.accesses := by
      simp only [evs, List.flatMap_cons, ha0, ha1, ha2, ha3, List.cons_append, List.nil_append]
    cases hexp : expectedWithdrawn m a with
    | error err =>
      have hov_eq : expectedWithdrawn m a = .error .overflow :=
        (withdrawnSumLoop_error_eq hexp).symm ▸ hexp
      obtain ⟨hx0_f, hmem_f, hacc_f, hlen_f⟩ := hov_l hov_eq
      have hst_f : (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW := by rw [hx0_f]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hov_eq]
      · simp only [evs, List.length_cons, hlen_f]; unfold expectedSteps; simp [hov_eq]; omega
      · exact spec_result_of_cases hlt_bal (fun _ => hst_f)
          (fun w hw _ => by rw [hov_eq] at hw; cases hw)
          (fun w hw _ => by rw [hov_eq] at hw; cases hw)
      · intro p _ _ _; rw [hmem_f, hmem_m p]
    | ok w =>
      have hw_ok := hok_l w hexp
      by_cases hle : w ≤ targetBalance m a
      · obtain ⟨hx0_f, hmem_f, hacc_f, hlen_f⟩ := hw_ok.1 hle
        have hst_f : (fCpu.reg 10#5).toNat = Status.OK := by rw [hx0_f]; rfl
        have hmem_ok : HoldsU64 fCpu.mem a.out (targetBalance m a - w) := by
          have hdiff_lt : targetBalance m a - w < 2 ^ 64 := by
            have := GetBalanceAfterWithdrawals.u64At_lt m (balanceAddr m a (targetValidatorIndex m a))
            change targetBalance m a < 2 ^ 64 at this; omega
          refine ⟨hdiff_lt, ?_⟩
          have hmem_eq : e.cpu.mem = m := funext hmem_m
          have hu_eq : u64At fCpu.mem a.out =
              u64At (store64Mem m (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))) a.out := by
            apply u64At_eq_of_agree; intro j _; rw [hmem_f, hmem_eq]
          rw [hu_eq, u64At_store64Mem m a.out _ hfit_out, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hexp, hle, List.append_assoc]
        · simp only [evs, List.length_cons, hlen_f]; unfold expectedSteps; simp [hexp, hle]; omega
        · exact spec_result_of_cases hlt_bal (fun h => by rw [hexp] at h; cases h)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; exact ⟨hst_f, hmem_ok⟩)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; omega)
        · intro p hnw _ _
          have hmem_eq : e.cpu.mem = m := funext hmem_m
          rw [hmem_f, hmem_eq, store64Mem_outside m a.out _ hfit_out p hnw]
      · have hgt : targetBalance m a < w := by omega
        obtain ⟨hx0_f, hmem_f, hacc_f, hlen_f⟩ := hw_ok.2 hgt
        have hst_f : (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW := by rw [hx0_f]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hexp, hle]
        · simp only [evs, List.length_cons, hlen_f]; unfold expectedSteps; simp [hexp, hle]; omega
        · exact spec_result_of_cases hlt_bal (fun h => by rw [hexp] at h; cases h)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; omega)
            (fun w' hw' _ => by rw [hexp] at hw'; cases hw'; exact hst_f)
        · intro p _ _ _; rw [hmem_f, hmem_m p]
  rcases hcore with ⟨hacc_eq, hlen_eq, hres, hunch⟩
  have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e fCpu evs) :=
    { result := hres
      writes := fun p hp => by
        simp only [project, dataBytes, hacc_eq, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨hp1, _, _⟩
        simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
        rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
        exact Or.inl ((hreads_all da hda_mem).2 hda_w p hp_da)
      reads := fun p hp => by
        simp only [project, dataBytes, hacc_eq, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨hp1, _, _⟩
        simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
        rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
        exact Or.inl ((hreads_all da hda_mem).1 hda_w p hp_da)
      unchanged := hunch
      rollback := fun hnz p _ => by
        cases hexp : expectedWithdrawn m a with
        | error err =>
          have hov_eq : expectedWithdrawn m a = .error .overflow :=
            (withdrawnSumLoop_error_eq hexp).symm ▸ hexp
          change fCpu.mem p = m p; rw [(hov_l hov_eq).2.1]; exact hmem_m p
        | ok w =>
          by_cases hle : w ≤ targetBalance m a
          · have hst0 := ((hok_l w hexp).1 hle).1
            have hok0 : (fCpu.reg 10#5).toNat = Status.OK := by rw [hst0]; rfl
            exact absurd hok0 hnz
          · change fCpu.mem p = m p; rw [((hok_l w hexp).2 (by omega)).2.1]; exact hmem_m p
      noFailedEffects := fun _ => by simp [project]
      calls := by simp [project, hcalls]
      effects := by simp [project, spec, GetBalanceAfterWithdrawals.spec]
      stack := by simp [project, hstack, spec, GetBalanceAfterWithdrawals.spec]
      steps := by
        simp only [project, hlen_eq]
        exact expectedSteps_bound m a }
  exact ⟨fSail, fCpu, evs, hwalk, hacc_eq, hlen_eq, hguar, ⟨hf_pc, hf_pres⟩⟩

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hvar⟩
  obtain ⟨fSail, fCpu, evs, hwalk, _, _, hguar, hret⟩ := eval_fn e m a hent hvar hadm
  obtain ⟨v, _, _, hvImg⟩ := hvar
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hvImg.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hvImg.2.2.2.2.2.2] at hw'
    obtain ⟨hm_eq, hcpu_eq, hevs_eq⟩ := SailWalk.unique hwalk hw'
    have hf_eq : f' = ⟨fSail, fCpu⟩ := by cases f'; cases hm_eq; cases hcpu_eq; rfl
    subst hf_eq; subst hevs_eq; rw [hproj]
    exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  simp only [dataBytes, hacc, pubFilter_eq hpub]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨fSail1, fCpu1, evs1, hwalk1, hacc1, hlen1, hguar1, _⟩ := eval_fn e₁ m₁ a hent1 hadm1.2 hadm1.1.2
  obtain ⟨fSail2, fCpu2, evs2, hwalk2, hacc2, hlen2, hguar2, _⟩ := eval_fn e₂ m₂ a hent2 hadm2.2 hadm2.1.2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨_, _, _, hImg1⟩ := hadm1.2
  obtain ⟨_, _, _, hImg2⟩ := hadm2.2
  rw [hImg1.2.2.2.2.2.2] at hwalk1'
  rw [hImg2.2.2.2.2.2.2] at hwalk2'
  obtain ⟨_, _, hevs1_eq⟩ := SailWalk.unique hwalk1 hwalk1'
  obtain ⟨_, _, hevs2_eq⟩ := SailWalk.unique hwalk2 hwalk2'
  rw [← hevs1_eq] at hproj1
  rw [← hevs2_eq] at hproj2
  rw [hproj1, hproj2]
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
  have hfit_bal : Fits (a.state + balancesPartOffset m₁ a) (8 * balancesCount m₁ a) := hent1.2.2.2.2.1
  have hfit_vi : Fits a.validator_index 8 := hent1.2.2.2.2.2.2.1
  have hlt_bal : targetValidatorIndex m₁ a < balancesCount m₁ a := hent1.2.2.2.2.2.2.2.1
  have hfit_w : Fits a.withdrawals (withdrawalsBytes m₁ a.withdrawals) := hent1.2.2.2.2.2.2.2.2.2.1
  have hnonsec : ∀ (p : Address), spec.readable m₁ a p → m₁ p = m₂ p := fun p hr => hmem_agree p hr id
  --Wait: let's pass `not_false` (since `spec.secret m a p = False`)
  have htvi_eq : targetValidatorIndex m₁ a = targetValidatorIndex m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inl (within_val_idx a hfit_vi j hj)))) not_false
  have hwc_eq : withdrawalsCount m₁ a = withdrawalsCount m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inr (within_wdr_cnt m₁ a hfit_w j hj)))) not_false
  have hbo_eq : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (balances_offset_fits a.preset) j hj)) not_false
  have hba_eq : balanceAddr m₁ a (targetValidatorIndex m₁ a) = balanceAddr m₂ a (targetValidatorIndex m₂ a) := by
    unfold balanceAddr; rw [hbo_eq, htvi_eq]
  have htb_eq : targetBalance m₁ a = targetBalance m₂ a := by
    unfold targetBalance; rw [← hba_eq]
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (within_bal_elem m₁ a hfit_bal hlt_bal j hj))) not_false
  have hwi_eq : ∀ idx < withdrawalsCount m₁ a,
      withdrawalValidatorIndex m₁ a idx = withdrawalValidatorIndex m₂ a idx := by
    intro idx hidx; apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inr (within_wdr_field m₁ a hfit_w hidx (by decide) j hj)))) not_false
  have hwa_eq : ∀ idx < withdrawalsCount m₁ a,
      withdrawalAmount m₁ a idx = withdrawalAmount m₂ a idx := by
    intro idx hidx; apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inr (within_wdr_field m₁ a hfit_w hidx (by decide) j hj)))) not_false
  have hloop_eq : ∀ rem acc idx, idx + rem = withdrawalsCount m₁ a →
      expectedLoopAccesses m₁ a acc rem idx = expectedLoopAccesses m₂ a acc rem idx ∧
      expectedLoopSteps m₁ a acc rem idx = expectedLoopSteps m₂ a acc rem idx ∧
      withdrawnSumLoop m₁ a acc rem idx = withdrawnSumLoop m₂ a acc rem idx := by
    intro rem; induction rem with
    | zero => intro acc idx _; simp [expectedLoopAccesses, expectedLoopSteps, withdrawnSumLoop]
    | succ rem' ih =>
      intro acc idx hsum
      have hidx : idx < withdrawalsCount m₁ a := by omega
      rw [expectedLoopAccesses, expectedLoopAccesses, expectedLoopSteps, expectedLoopSteps,
        withdrawnSumLoop, withdrawnSumLoop, hwi_eq idx hidx, htvi_eq, hwa_eq idx hidx]
      by_cases heq : withdrawalValidatorIndex m₂ a idx = targetValidatorIndex m₂ a
      · simp only [heq, ↓reduceIte]
        by_cases hov : acc + withdrawalAmount m₂ a idx < 2 ^ 64
        · simp only [hov, ↓reduceIte]
          obtain ⟨ihA, ihS, ihW⟩ := ih _ (idx + 1) (by omega)
          exact ⟨congrArg (_ :: ·) (congrArg (_ :: ·) ihA), congrArg (10 + ·) ihS, ihW⟩
        · simp only [hov, ↓reduceIte, and_self]
      · simp only [heq, ↓reduceIte]
        obtain ⟨ihA, ihS, ihW⟩ := ih acc (idx + 1) (by omega)
        exact ⟨congrArg (_ :: ·) ihA, congrArg (6 + ·) ihS, ihW⟩
  obtain ⟨hlA, hlS, hlW⟩ := hloop_eq (withdrawalsCount m₁ a) 0 0 (Nat.zero_add _)
  have hexp_eq : expectedWithdrawn m₁ a = expectedWithdrawn m₂ a := by
    unfold expectedWithdrawn; rw [← hwc_eq, hlW]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2]
    unfold expectedAccesses
    rw [← hwc_eq, hlA, hexp_eq, hba_eq, htb_eq]
  have hlen_eq : evs1.length = evs2.length := by
    rw [hlen1, hlen2]
    unfold expectedSteps
    rw [← hwc_eq, hlS, hexp_eq, htb_eq]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  · change Contract.calls e₁ evs1 = Contract.calls e₂ evs2
    have hc1 : Contract.calls e₁ evs1 = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun c hc => by simpa [project, spec, GetBalanceAfterWithdrawals.spec] using hguar1.calls c hc)
    have hc2 : Contract.calls e₂ evs2 = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun c hc => by simpa [project, spec, GetBalanceAfterWithdrawals.spec] using hguar2.calls c hc)
    rw [hc1, hc2]
  · dsimp only [project]; exact hlen_eq

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wRa   : Addr := 0x80004000#64

private def wArgs : Args where
  preset := .minimal
  state := 0x80020000
  validator_index := 0x80030000
  withdrawals := 0x80038000
  out := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + balancesOffset .minimal then 0xe8#8
  else if p.toNat = wArgs.state + balancesOffset .minimal + 1 then 0x1b#8
  else if p.toNat = wArgs.state + balancesOffset .minimal + 8 then 0x01#8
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
  | 0, k => by simp only [insertCode]; split <;> first | omega | rfl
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
  | 0, k => by simp only [insertZeros]; split <;> first | omega | rfl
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
  (((insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal + 8))
    0x80030000 8)
    0x80038000 24)
    0x80040000 8).insert
      (wArgs.state + balancesOffset .minimal) 0xe8#8).insert
      (wArgs.state + balancesOffset .minimal + 1) 0x1b#8).insert
      (wArgs.state + balancesOffset .minimal + 8) 0x01#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.validator_index
  else if r = 12#5 then addr wArgs.withdrawals
  else if r = 13#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes .minimal) ||
     (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal + 8) ||
     (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ||
     (0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change ((((insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal + 8))
    0x80030000 8)
    0x80038000 24)
    0x80040000 8).insert
      (wArgs.state + balancesOffset .minimal) 0xe8#8).insert
      (wArgs.state + balancesOffset .minimal + 1) 0x1b#8).insert
      (wArgs.state + balancesOffset .minimal + 8) 0x01#8)[p.toNat]? = some (wRefMem p)
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  rw [Std.ExtHashMap.getElem?_insert]
  change (if wArgs.state + balancesOffset .minimal + 8 == p.toNat then some 0x01#8 else _) = some (wRefMem p)
  by_cases hb8 : p.toNat = wArgs.state + balancesOffset .minimal + 8
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      have hsz : presetTextBytes .minimal = 98 := by decide
      simp only [wArgs, balancesOffset] at hb8; rw [hsz]; omega
    have hnot0 : p.toNat ≠ wArgs.state + balancesOffset .minimal := by omega
    have hnot1 : p.toNat ≠ wArgs.state + balancesOffset .minimal + 1 := by omega
    dsimp only [wRefMem]
    rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_left hb8]
    simp [hb8]
  · rw [beq_false_of_ne (Ne.symm hb8)]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Std.ExtHashMap.getElem?_insert]
    change (if wArgs.state + balancesOffset .minimal + 1 == p.toNat then some 0x1b#8 else _) = some (wRefMem p)
    by_cases hb1 : p.toNat = wArgs.state + balancesOffset .minimal + 1
    · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 98 := by decide
        simp only [wArgs, balancesOffset] at hb1; rw [hsz]; omega
      have hnot0 : p.toNat ≠ wArgs.state + balancesOffset .minimal := by omega
      dsimp only [wRefMem]
      rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_left hb1]
      simp [hb1]
    · rw [beq_false_of_ne (Ne.symm hb1)]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Std.ExtHashMap.getElem?_insert]
      change (if wArgs.state + balancesOffset .minimal == p.toNat then some 0xe8#8 else _) = some (wRefMem p)
      by_cases hb0 : p.toNat = wArgs.state + balancesOffset .minimal
      · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          have hsz : presetTextBytes .minimal = 98 := by decide
          simp only [wArgs, balancesOffset] at hb0; rw [hsz]; omega
        dsimp only [wRefMem]
        rw [ite_eq_right hnotCode, ite_eq_left hb0]
        simp [hb0]
      · rw [beq_false_of_ne (Ne.symm hb0)]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (insertZeros _ 0x80040000 8)[p.toNat]? = (insertZeros _ 0x80040000 8).get? p.toNat from rfl]
        rw [insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertCode_get]
        have hsz : presetTextBytes .minimal = 98 := by decide
        have hfsz : fetchTextBytes .minimal = 100 := by decide
        have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
        dsimp only [wRefMem]
        rw [hsz]; rw [hbsz] at hp ⊢; rw [hfsz] at hp
        rw [ite_eq_right hb0, ite_eq_right hb1, ite_eq_right hb8]
        rcases hp with (((hp | hp) | hp) | hp) | hp
        · by_cases hlt : p.toNat < 0x80001000 + 98
          · have h1 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98 := ⟨hp.1, hlt⟩
            have hc : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
            have hc2 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
            have hc3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
            have hc4 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + (0x1be8 + 8)) := by omega
            have hc5 : ¬(0x80001000 + 98 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98 + 2) := by omega
            simp only [hc, hc2, hc3, hc4, hc5, h1, true_and, ↓reduceIte]
          · have hc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98) := by omega
            have h1 : 0x80001000 + 98 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98 + 2 := by omega
            have hc2 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
            have hc3 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
            have hc4 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
            have hc5 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + (0x1be8 + 8)) := by omega
            simp only [hc, hc2, hc3, hc4, hc5, h1, true_and, ↓reduceIte]
        · have hc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98) := by omega
          have h1 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + (0x1be8 + 8) := by omega
          have hc2 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
          have hc3 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
          have hc4 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
          simp only [hc, hc2, hc3, hc4, h1, true_and, ↓reduceIte]
        · have hc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98) := by omega
          have h1 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 := hp
          have hc2 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
          have hc3 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
          simp only [hc, hc2, hc3, h1, true_and, ↓reduceIte]
        · have hc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98) := by omega
          have h1 : 0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24 := hp
          have hc2 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
          simp only [hc, hc2, h1, true_and, ↓reduceIte]
        · have hc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 98) := by omega
          simp only [hc, hp, true_and, ↓reduceIte]

private def wSail : SailMachine :=
  scalarStateInit wBase wRegFn wInitMem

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
  execRun := SailWalk wCanRead
  canRead := wCanRead
  canWrite := wCanWrite

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hbpo : balancesPartOffset wRefMem wArgs = beaconStateMinBytes .minimal := by
    unfold balancesPartOffset
    have heq : readLE wRefMem (wArgs.state + balancesOffset .minimal) 8 = 0x1be8 := by
      have hb0 : wRefMem (addr (wArgs.state + balancesOffset .minimal)) = 0xe8#8 := by
        unfold wRefMem
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      have hb1 : wRefMem (addr (wArgs.state + balancesOffset .minimal + 1)) = 0x1b#8 := by
        unfold wRefMem
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      have hzero : ∀ k, 2 ≤ k → k < 8 → wRefMem (addr (wArgs.state + balancesOffset .minimal + k)) = 0#8 := by
        intro k hk1 hk2
        unfold wRefMem
        have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.state + balancesOffset .minimal + k)).toNat ∧
            (addr (wArgs.state + balancesOffset .minimal + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
          have hsz : presetTextBytes .minimal = 98 := by decide
          rw [hsz]; unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]
          simp only [BitVec.toNat_ofNat]; omega
        have hnot0 : (addr (wArgs.state + balancesOffset .minimal + k)).toNat ≠ wArgs.state + balancesOffset .minimal := by
          unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
        have hnot1 : (addr (wArgs.state + balancesOffset .minimal + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 1 := by
          unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
        have hnot8 : (addr (wArgs.state + balancesOffset .minimal + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 8 := by
          unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
        rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_right hnot8]
      have h2 := hzero 2 (by decide) (by decide)
      have h3 := hzero 3 (by decide) (by decide)
      have h4 := hzero 4 (by decide) (by decide)
      have h5 := hzero 5 (by decide) (by decide)
      have h6 := hzero 6 (by decide) (by decide)
      have h7 := hzero 7 (by decide) (by decide)
      unfold readLE byteAt; rw [hb0]; unfold readLE byteAt; rw [hb1]
      unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
      unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
      unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
      rfl
    change readLE wRefMem (wArgs.state + balancesOffset .minimal) 8 = beaconStateMinBytes .minimal
    rw [heq]; decide
  have hbcnt : balancesCount wRefMem wArgs = 1 := by
    unfold balancesCount
    have hb0 : wRefMem (addr (wArgs.state + balancesOffset .minimal + 8)) = 0x01#8 := by
      unfold wRefMem
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    have hzero : ∀ k, 1 ≤ k → k < 8 → wRefMem (addr (wArgs.state + balancesOffset .minimal + 8 + k)) = 0#8 := by
      intro k hk1 hk2
      unfold wRefMem
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.state + balancesOffset .minimal + 8 + k)).toNat ∧
          (addr (wArgs.state + balancesOffset .minimal + 8 + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 98 := by decide
        rw [hsz]; unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.state + balancesOffset .minimal + 8 + k)).toNat ≠ wArgs.state + balancesOffset .minimal := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot1 : (addr (wArgs.state + balancesOffset .minimal + 8 + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 1 := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot8 : (addr (wArgs.state + balancesOffset .minimal + 8 + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 8 := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_right hnot8]
    have h1 := hzero 1 (by decide) (by decide)
    have h2 := hzero 2 (by decide) (by decide)
    have h3 := hzero 3 (by decide) (by decide)
    have h4 := hzero 4 (by decide) (by decide)
    have h5 := hzero 5 (by decide) (by decide)
    have h6 := hzero 6 (by decide) (by decide)
    have h7 := hzero 7 (by decide) (by decide)
    change readLE wRefMem (wArgs.state + balancesOffset .minimal + 8) 8 = 1
    unfold readLE byteAt; rw [hb0]; unfold readLE byteAt; rw [h1]
    unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
    unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
    unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
    rfl
  have hvi : targetValidatorIndex wRefMem wArgs = 0 := by
    unfold targetValidatorIndex
    have hzero : ∀ k, k < 8 → wRefMem (addr (wArgs.validator_index + k)) = 0#8 := by
      intro k hk; unfold wRefMem
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.validator_index + k)).toNat ∧
          (addr (wArgs.validator_index + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 98 := by decide
        rw [hsz]; unfold wArgs; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.validator_index + k)).toNat ≠ wArgs.state + balancesOffset .minimal := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot1 : (addr (wArgs.validator_index + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 1 := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot8 : (addr (wArgs.validator_index + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 8 := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_right hnot8]
    have h0 : wRefMem (addr wArgs.validator_index) = 0#8 := by simpa using hzero 0 (by decide)
    have h1 := hzero 1 (by decide)
    have h2 := hzero 2 (by decide); have h3 := hzero 3 (by decide)
    have h4 := hzero 4 (by decide); have h5 := hzero 5 (by decide)
    have h6 := hzero 6 (by decide); have h7 := hzero 7 (by decide)
    change readLE wRefMem wArgs.validator_index 8 = 0
    unfold readLE byteAt; rw [h0]; unfold readLE byteAt; rw [h1]
    unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
    unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
    unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
    rfl
  have hwc : withdrawalsCount wRefMem wArgs = 0 := by
    unfold withdrawalsCount
    have hzero : ∀ k, k < 8 → wRefMem (addr (wArgs.withdrawals + 16 + k)) = 0#8 := by
      intro k hk; unfold wRefMem
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.withdrawals + 16 + k)).toNat ∧
          (addr (wArgs.withdrawals + 16 + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 98 := by decide
        rw [hsz]; unfold wArgs; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.withdrawals + 16 + k)).toNat ≠ wArgs.state + balancesOffset .minimal := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot1 : (addr (wArgs.withdrawals + 16 + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 1 := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      have hnot8 : (addr (wArgs.withdrawals + 16 + k)).toNat ≠ wArgs.state + balancesOffset .minimal + 8 := by
        unfold wArgs balancesOffset; simp only [addr, Lantern.Reference.addr]; simp only [BitVec.toNat_ofNat]; omega
      rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_right hnot8]
    have h0 : wRefMem (addr (wArgs.withdrawals + 16)) = 0#8 := by simpa using hzero 0 (by decide)
    have h1 := hzero 1 (by decide)
    have h2 := hzero 2 (by decide); have h3 := hzero 3 (by decide)
    have h4 := hzero 4 (by decide); have h5 := hzero 5 (by decide)
    have h6 := hzero 6 (by decide); have h7 := hzero 7 (by decide)
    change readLE wRefMem (wArgs.withdrawals + 16) 8 = 0
    unfold readLE byteAt; rw [h0]; unfold readLE byteAt; rw [h1]
    unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
    unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
    unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
    rfl
  have hEnt : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide, ?_,
      by decide, ?_, by decide, by unfold Fits; decide, ?_⟩
    · rw [hbpo]; decide
    · rw [hbpo]; decide
    · rw [hbpo, hbcnt]; unfold Fits; decide
    · rw [hvi, hbcnt]; decide
    · unfold Fits withdrawalsBytes
      change wArgs.withdrawals + (24 + withdrawalsCount wRefMem wArgs * withdrawalStride) ≤ 2 ^ 64
      rw [hwc]; decide
    · unfold Apart withdrawalsBytes
      change Apart wArgs.out 8 wArgs.state (beaconStateMinBytes wArgs.preset) ∧
        Apart wArgs.out 8 (wArgs.state + balancesPartOffset wRefMem wArgs) (8 * balancesCount wRefMem wArgs) ∧
        Apart wArgs.out 8 wArgs.validator_index 8 ∧
        Apart wArgs.out 8 wArgs.withdrawals (24 + withdrawalsCount wRefMem wArgs * withdrawalStride)
      rw [hbpo, hbcnt, hwc]; unfold Apart withdrawalStride beaconStateMinBytes; dsimp only [wArgs]; decide
  have wSail_regs : RegistersAgree wSail wCPU :=
    scalarStateInit_regsAgree wCPU wInitMem
  have wSail_ram : RAMAgrees wCanRead wRefMem wSail := by
    intro p hp
    exact wInitMem_get p hp
  have hBoardW : wEnv.board := by
    refine ⟨scalarStateInit_board wBase wRegFn wInitMem, fun q hq => ?_⟩
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hfsz : fetchTextBytes .minimal = 100 := by decide
    have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
    rw [hfsz, hbsz] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : CodePlaced .minimal wEnv.base wEnv.cpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : presetTextBytes .minimal = 98 := by decide
    have hi' : i < 98 := hsz ▸ hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 98 := by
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
    exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
  have hv0 : ⟨none, .minimal, some .capella, 1⟩ ∈ variants := by decide
  have hImgW : HasImage wEnv ⟨none, .minimal, some .capella, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨wEnv, wRefMem, wArgs, hEnt, ⟨⟨⟨_, hv0, hImgW⟩, ?_⟩, ⟨_, hv0, rfl, hImgW⟩⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, GetBalanceAfterWithdrawals.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs,
        GetBalanceAfterWithdrawals.argsList, addr, Lantern.Reference.addr]
  · intro x hx
    simp only [argsList, GetBalanceAfterWithdrawals.argsList,
      wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp; exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : fetchTextBytes .minimal = 100 := by decide
    simp only [wEnv] at hImg; rw [hwb, hsz] at hImg
    omega
  · intro p hp; exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes .minimal) p ∨
      Within (wArgs.state + balancesPartOffset wRefMem wArgs) (8 * balancesCount wRefMem wArgs) p ∨
      Within wArgs.validator_index 8 p ∨
      Within wArgs.withdrawals (withdrawalsBytes wRefMem wArgs.withdrawals) p at hp
    have hwb : withdrawalsBytes wRefMem wArgs.withdrawals = 24 := by
      unfold withdrawalsBytes
      change 24 + withdrawalsCount wRefMem wArgs * withdrawalStride = 24
      rw [hwc]; decide
    rw [hbpo, hbcnt, hwb] at hp
    rcases hp with hp | hp | hp | hp
    · unfold Within at hp; simp [wArgs] at hp; exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))
    · unfold Within at hp; simp [wArgs] at hp; exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))
    · unfold Within at hp; simp [wArgs] at hp; exact Or.inl (Or.inl (Or.inr hp))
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

end Lantern.RISCV64.lantern_get_balance_after_withdrawals
