import LanternReference.IsValidGenesisState
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_valid_genesis_stateImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_is_valid_genesis_state`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.IsValidGenesisState.spec` (backed by
`EthLib.Consensus.isValidGenesisState`) across `.mainnet` and `.minimal`
presets (`phase0`) on RISC-V (`linux` and `macos`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_is_valid_genesis_state

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_valid_genesis_state
open Lantern.Reference
open Lantern.Reference.IsValidGenesisState
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsValidGenesisState.spec
abbrev argsList := Lantern.Reference.IsValidGenesisState.argsList

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 96
  | .minimal => 92

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p

private theorem presetText_le_fetchText (p : Preset) :
    presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

private def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    match p with
    | .mainnet => bytes0[i]?.getD 0
    | .minimal => bytes1[i]?.getD 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x0a then 0x63
      else if i = 0x0b then 0xe7
      else if i = 0x0c then 0x62
      else if i = 0x0d then 0x04
      else if i = 0x2e then 0x63
      else if i = 0x2f then 0x8f
      else if i = 0x30 then 0x0e
      else if i = 0x31 then 0x00
      else if i = 0x40 then 0xe3
      else if i = 0x41 then 0x97
      else if i = 0x42 then 0x02
      else if i = 0x43 then 0xfe
      else if i = 0x44 then 0xe3
      else if i = 0x45 then 0x05
      else if i = 0x46 then 0x03
      else if i = 0x47 then 0xfe
      else if i = 0x4a then 0xd5
      else if i = 0x4b then 0xb7
      else raw
    | .minimal =>
      if i = 0x0a then 0x63
      else if i = 0x0b then 0xe5
      else if i = 0x0c then 0x62
      else if i = 0x0d then 0x04
      else if i = 0x2a then 0x63
      else if i = 0x2b then 0x8f
      else if i = 0x2c then 0x0e
      else if i = 0x2d then 0x00
      else if i = 0x3c then 0xe3
      else if i = 0x3d then 0x97
      else if i = 0x3e then 0x02
      else if i = 0x3f then 0xfe
      else if i = 0x40 then 0xe3
      else if i = 0x41 then 0x05
      else if i = 0x42 then 0x03
      else if i = 0x43 then 0xfe
      else if i = 0x46 then 0xd5
      else if i = 0x47 then 0xb7
      else raw
  BitVec.ofNat 8 patched.toNat

private theorem relocs_check :
    relocations0 = [
      ⟨0xa, ".local+0x58", "R_RISCV_BRANCH"⟩,
      ⟨0x2e, ".local+0x4c", "R_RISCV_BRANCH"⟩,
      ⟨0x40, ".local+0x2e", "R_RISCV_BRANCH"⟩,
      ⟨0x44, ".local+0x2e", "R_RISCV_BRANCH"⟩,
      ⟨0x4a, ".local+0x2e", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0xa, ".local+0x54", "R_RISCV_BRANCH"⟩,
      ⟨0x2a, ".local+0x48", "R_RISCV_BRANCH"⟩,
      ⟨0x3c, ".local+0x2a", "R_RISCV_BRANCH"⟩,
      ⟨0x40, ".local+0x2a", "R_RISCV_BRANCH"⟩,
      ⟨0x46, ".local+0x2a", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    bytes0.size = 96 ∧ bytes1.size = 92 :=
  ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private def loopOff : Preset → Nat
  | .mainnet => 0x2e
  | .minimal => 0x2a

private def epilOff (p : Preset) : Nat := loopOff p + 30
private def tailOff (p : Preset) : Nat := epilOff p + 12

/-! ### Exact Byte Checks -/

private theorem cw_00 (p : Preset) : lWord p 0x00 = 0x00853283#32 := by cases p <;> decide
private theorem cw_04 (p : Preset) : lWord p 0x04 = 0x3a05b303#32 := by cases p <;> decide
private theorem ch_08 (p : Preset) : lHalf p 0x08 = 0x4381#16     := by cases p <;> decide
private theorem mw_0a : lWord .mainnet 0x0a = 0x0462e763#32      := by decide
private theorem nw_0a : lWord .minimal 0x0a = 0x0462e563#32      := by decide

private theorem mw_0e : lWord .mainnet 0x0e = 0x000808b7#32      := by decide
private theorem mw_12 : lWord .mainnet 0x12 = 0x13088893#32      := by decide
private theorem mh_16 : lHalf .mainnet 0x16 = 0x98aa#16          := by decide
private theorem mw_18 : lWord .mainnet 0x18 = 0x0008be83#32      := by decide
private theorem mw_1c : lWord .mainnet 0x1c = 0x000808b7#32      := by decide
private theorem mw_20 : lWord .mainnet 0x20 = 0x12888893#32      := by decide
private theorem mh_24 : lHalf .mainnet 0x24 = 0x98aa#16          := by decide
private theorem mw_26 : lWord .mainnet 0x26 = 0x0008be03#32      := by decide
private theorem mh_2a : lHalf .mainnet 0x2a = 0x9e2a#16          := by decide
private theorem mh_2c : lHalf .mainnet 0x2c = 0x4f01#16          := by decide

private theorem nh_0e : lHalf .minimal 0x0e = 0x6885#16          := by decide
private theorem nw_10 : lWord .minimal 0x10 = 0x13088893#32      := by decide
private theorem nh_14 : lHalf .minimal 0x14 = 0x98aa#16          := by decide
private theorem nw_16 : lWord .minimal 0x16 = 0x0008be83#32      := by decide
private theorem nh_1a : lHalf .minimal 0x1a = 0x6885#16          := by decide
private theorem nw_1c : lWord .minimal 0x1c = 0x12888893#32      := by decide
private theorem nh_20 : lHalf .minimal 0x20 = 0x98aa#16          := by decide
private theorem nw_22 : lWord .minimal 0x22 = 0x0008be03#32      := by decide
private theorem nh_26 : lHalf .minimal 0x26 = 0x9e2a#16          := by decide
private theorem nh_28 : lHalf .minimal 0x28 = 0x4f01#16          := by decide

private theorem cw_lp_00 (p : Preset) : lWord p (loopOff p) = 0x000e8f63#32      := by cases p <;> decide
private theorem cw_lp_04 (p : Preset) : lWord p (loopOff p + 4) = 0x068e3283#32  := by cases p <;> decide
private theorem cw_lp_08 (p : Preset) : lWord p (loopOff p + 8) = 0x070e3303#32  := by cases p <;> decide
private theorem cw_lp_0c (p : Preset) : lWord p (loopOff p + 12) = 0x080e0e13#32 := by cases p <;> decide
private theorem ch_lp_10 (p : Preset) : lHalf p (loopOff p + 16) = 0x1efd#16     := by cases p <;> decide
private theorem cw_lp_12 (p : Preset) : lWord p (loopOff p + 18) = 0xfe0297e3#32 := by cases p <;> decide
private theorem cw_lp_16 (p : Preset) : lWord p (loopOff p + 22) = 0xfe0305e3#32 := by cases p <;> decide
private theorem ch_lp_1a (p : Preset) : lHalf p (loopOff p + 26) = 0x0f05#16     := by cases p <;> decide
private theorem ch_lp_1c (p : Preset) : lHalf p (loopOff p + 28) = 0xb7d5#16     := by cases p <;> decide

private theorem cw_ep_00 (p : Preset) : lWord p (epilOff p) = 0x3a85b303#32      := by cases p <;> decide
private theorem cw_ep_04 (p : Preset) : lWord p (epilOff p + 4) = 0x006f33b3#32  := by cases p <;> decide
private theorem cw_ep_08 (p : Preset) : lWord p (epilOff p + 8) = 0x0013c393#32  := by cases p <;> decide
private theorem cw_tl_00 (p : Preset) : lWord p (tailOff p) = 0x00763023#32      := by cases p <;> decide
private theorem ch_tl_04 (p : Preset) : lHalf p (tailOff p + 4) = 0x4501#16      := by cases p <;> decide
private theorem ch_tl_06 (p : Preset) : lHalf p (tailOff p + 6) = 0x8082#16      := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iLd5 (imm12 : BitVec 12) (rs1 rd : Reg) : instruction :=
  .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
private abbrev iCli (imm6 : BitVec 6) (rd : Reg) : instruction :=
  .Make_instruction_C (.C_LI (imm6, .Regidx rd))
private abbrev iBltu (imm13 : BitVec 13) : instruction :=
  .Make_instruction_B (.BTYPE (imm13, .Regidx 6#5, .Regidx 5#5, .BLTU))
private abbrev iLui80 : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev iClui1 : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi (imm12 : BitVec 12) (rs1 rd : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))
private abbrev iCadd (rsd rs2 : Reg) : instruction :=
  .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
private abbrev iBeqzLp : instruction :=
  .Make_instruction_B (.BTYPE (0x001e#13, .Regidx 0#5, .Regidx 29#5, .BEQ))
private abbrev iCaddi (imm6 : BitVec 6) (rd : Reg) : instruction :=
  .Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
private abbrev iBnezLp : instruction :=
  .Make_instruction_B (.BTYPE (0x1fee#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev iBeqExLp : instruction :=
  .Make_instruction_B (.BTYPE (0x1fea#13, .Regidx 0#5, .Regidx 6#5, .BEQ))
private abbrev iCjLp : instruction := .Make_instruction_C (.C_J (0x7f2#11))
private abbrev iSltu : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 30#5, .Regidx 7#5, .SLTU))
private abbrev iXori1 : instruction :=
  .Make_instruction_I (.ITYPE (1#12, .Regidx 7#5, .Regidx 7#5, .XORI))
private abbrev iSd7 : instruction :=
  .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 12#5, 8))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldGt (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00853283#32).run m = .ok (iLd5 8#12 10#5 5#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldMgt (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3a05b303#32).run m = .ok (iLd5 0x3a0#12 11#5 6#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4381#16).run m = .ok (iCli 0#6 7#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltuMain (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0462e763#32).run m = .ok (iBltu 0x004e#13) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltuMin (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0462e563#32).run m = .ok (iBltu 0x004a#13) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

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
private theorem dec_addi130 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x13088893#32).run m = .ok (iAddi 0x130#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi128 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x12888893#32).run m = .ok (iAddi 0x128#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok (iCadd 17#5 10#5) m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld29 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008be83#32).run m = .ok (iLd5 0#12 17#5 29#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008be03#32).run m = .ok (iLd5 0#12 17#5 28#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9e2a#16).run m = .ok (iCadd 28#5 10#5) m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli30 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4f01#16).run m = .ok (iCli 0#6 30#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beqzLp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000e8f63#32).run m = .ok iBeqzLp m := by
  unfold ext_decode encdec_backwards iBeqzLp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldAct (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x068e3283#32).run m = .ok (iLd5 0x068#12 28#5 5#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldEx (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x070e3303#32).run m = .ok (iLd5 0x070#12 28#5 6#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x080e0e13#32).run m = .ok (iAddi 0x080#12 28#5 28#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi29 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1efd#16).run m = .ok (iCaddi 0x3f#6 29#5) m := by
  have hne : (regidx.Regidx 29#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bnezLp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe0297e3#32).run m = .ok iBnezLp m := by
  unfold ext_decode encdec_backwards iBnezLp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beqExLp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe0305e3#32).run m = .ok iBeqExLp m := by
  unfold ext_decode encdec_backwards iBeqExLp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi30 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0f05#16).run m = .ok (iCaddi 1#6 30#5) m := by
  have hne : (regidx.Regidx 30#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cjLp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7d5#16).run m = .ok iCjLp m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCjLp
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldMcnt (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3a85b303#32).run m = .ok (iLd5 0x3a8#12 11#5 6#5) m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x006f33b3#32).run m = .ok iSltu m := by
  unfold ext_decode encdec_backwards iSltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_xori1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0013c393#32).run m = .ok iXori1 m := by
  unfold ext_decode encdec_backwards iXori1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00763023#32).run m = .ok iSd7 m := by
  unfold ext_decode encdec_backwards iSd7
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (iCli 0#6 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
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
  | .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .XORI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ^^^ imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      { s with pc := if s.reg rs1 = s.reg rs2
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BNE)) =>
      { s with pc := if s.reg rs1 ≠ s.reg rs2
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_J (0x7f2#11)) =>
      { s with pc := s.pc + (-28#64 : Addr) }
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs1).toNat < (s.reg rs2).toNat then 1#64 else 0#64)
  | .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 7#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_lui80 (s : CPU) : cpuStep s iLui80 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_clui1 (s : CPU) : cpuStep s iClui1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_addi (s : CPU) (imm12 : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (iAddi imm12 rs1 rd) = cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64) := rfl
private theorem cpuStep_xori1 (s : CPU) :
    cpuStep s iXori1 = cpuPut (cpuAdvance s 4) 7#5 (s.reg 7#5 ^^^ 1#64) := rfl
private theorem cpuStep_cadd (s : CPU) (rsd rs2 : Reg) :
    cpuStep s (iCadd rsd rs2) = cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2) := rfl
private theorem cpuStep_ld (s : CPU) (imm12 : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (iLd5 imm12 rs1 rd) = cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) := rfl
private theorem cpuStep_cli (s : CPU) (imm6 : BitVec 6) (rd : Reg) :
    cpuStep s (iCli imm6 rd) = cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64) := rfl
private theorem cpuStep_caddi (s : CPU) (imm6 : BitVec 6) (rd : Reg) :
    cpuStep s (iCaddi imm6 rd) = cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64) := rfl
private theorem cpuStep_sltu (s : CPU) :
    cpuStep s iSltu = cpuPut (cpuAdvance s 4) 7#5 (if (s.reg 30#5).toNat < (s.reg 6#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_sd7 (s : CPU) :
    cpuStep s iSd7 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 7#5) } := rfl
private theorem cpuStep_bnezLp_t (s : CPU) (h : s.reg 5#5 = s.reg 0#5) :
    cpuStep s iBnezLp = cpuAdvance s 4 := by
  simp [cpuStep, h, cpuAdvance]

private theorem cpuStep_bnezLp_nt (s : CPU) (h : s.reg 5#5 ≠ s.reg 0#5) :
    cpuStep s iBnezLp = { s with pc := s.pc + (0x1fee#13 : BitVec 13).signExtend 64 } := by
  simp [cpuStep, h]

private theorem cpuStep_beqExLp_t (s : CPU) (h : s.reg 6#5 = s.reg 0#5) :
    cpuStep s iBeqExLp = { s with pc := s.pc + (0x1fea#13 : BitVec 13).signExtend 64 } := by
  simp [cpuStep, h]

private theorem cpuStep_beqExLp_nt (s : CPU) (h : s.reg 6#5 ≠ s.reg 0#5) :
    cpuStep s iBeqExLp = cpuAdvance s 4 := by
  simp [cpuStep, h, cpuAdvance]

private theorem cpuStep_cj (s : CPU) :
    cpuStep s iCjLp = { s with pc := s.pc + (-28#64 : Addr) } := rfl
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
    {m s m₁ s₁ evs₁ m₂ s₂ evs₂}
    (h1 : SailWalk canRead m s m₁ s₁ evs₁)
    (h2 : SailWalk canRead m s m₂ s₂ evs₂) :
    m₁ = m₂ ∧ s₁ = s₂ ∧ evs₁ = evs₂ := by
  induction h1 generalizing m₂ s₂ evs₂ with
  | last hret1 hs1 hs1eq _ =>
    cases h2 with
    | last _ hs2 hs2eq _ =>
      rw [hs1] at hs2; cases hs2
      exact ⟨rfl, hs1eq.trans hs2eq.symm, rfl⟩
    | step hret2 hs2 _ _ _ =>
      rw [hs1] at hs2; cases hs2
      exact absurd hret1 (by simp [hret2])
  | step hret1 hs1 hs1eq _ hrest ih =>
    cases h2 with
    | last hret2 hs2 _ _ =>
      rw [hs1] at hs2; cases hs2
      exact absurd hret2 (by simp [hret1])
    | step _ hs2 hs2eq _ hrest2 =>
      rw [hs1] at hs2; cases hs2
      subst hs1eq; subst hs2eq
      obtain ⟨hm, hs, hev⟩ := ih hrest2
      exact ⟨hm, hs, by rw [hev]⟩

private theorem SailWalk.append {canRead : Addr → Nat → Bool}
    {m m1 m2 : SailMachine} {s s1 s2 : CPU} {evs1 evs2 : List Event}
    (h1 : SailWalk canRead m s m1 s1 evs1) (h2 : SailWalk canRead m1 s1 m2 s2 evs2)
    (hno : ∀ ev ∈ evs1, False) : SailWalk canRead m s m2 s2 (evs1 ++ evs2) := by
  induction h1 with
  | last _ _ _ _ => exact False.elim (hno _ List.mem_cons_self)
  | step hret hs hseq hag _ ih =>
    exact .step hret hs hseq hag (ih h2 (fun ev hev => hno ev (by simp [hev])))

private theorem sailWalk_cons_nc {canRead : Addr → Nat → Bool}
    {m m1 mf : SailMachine} {s s1 sf : CPU} {i : instruction} {evs : List Event}
    (hret : instRet i = false) (hstep : stepScalar.run m = .ok (some i) m1)
    (hs1 : s1 = cpuStep s i) (hag1 : StateAgrees canRead m1 s1)
    (hrest : SailWalk canRead m1 s1 mf sf evs) :
    SailWalk canRead m s mf sf (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs) :=
  .step hret hstep hs1 hag1 hrest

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
  21 + 9 * validatorsCount m a

/-! ## Address, Memory, Alignment, and Filter Helpers -/

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 17#5 ∧
    BitVec.ofNat 5 r ≠ 28#5 ∧ BitVec.ofNat 5 r ≠ 29#5 ∧ BitVec.ofNat 5 r ≠ 30#5 := by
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
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hmsb : (x.signExtend w2).msb = x.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hsub : w2 - 1 < w2 := by omega
    by_cases hlt : w2 - 1 < w1
    · have hw : w2 - 1 = w1 - 1 := by omega
      have hlt2 : w1 - 1 < w2 := by omega
      have hlt1 : w1 - 1 < w1 := by omega
      simp [hw, hlt2, hlt1]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem]
    · simp [hsub, hlt]
  simp only [BitVec.getElem_signExtend, hmsb]
  by_cases hi1 : i < w1
  · simp [hi1, show i < w2 by omega]
  · by_cases hi2 : i < w2 <;> simp [hi1, hi2]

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

private theorem codePlaced_store64 {p : Preset} {e : Env} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced p e.base m)
    (dst : Nat) (v : BitVec 64) (hfit : Fits dst 8)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes p) q → ¬Within dst 8 q) :
    CodePlaced p e.base (store64Mem m (addr dst) v) := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  have hwin : Within e.base.toNat (fetchTextBytes p) (e.base + BitVec.ofNat 64 i) := by
    unfold Within
    have hno := hpl.1.noWrap
    have hle := presetText_le_fetchText p
    have hi64 : i < 2 ^ 64 := by omega
    have hsum : e.base.toNat + i < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
    omega
  rw [store64Mem_outside m dst v hfit (e.base + BitVec.ofNat 64 i) (hApart _ hwin)]
  exact hpl.2.2 i hi

private theorem genesis_time_fits (p : Preset) :
    genesisTimeOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem min_genesis_time_fits :
    configMinGenesisTimeOffset + 8 ≤ configSize := by
  decide

private theorem min_genesis_active_cnt_fits :
    configMinGenesisActiveValidatorCountOffset + 8 ≤ configSize := by
  decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub (base := a.state) (off := off) (j := j) (len := beaconStateMinBytes a.preset)
    hfit hoff hj

private theorem within_config_field (a : Args) (hfit : Fits a.config configSize)
    (off : Nat) (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub (base := a.config) (off := off) (j := j) (len := configSize)
    hfit hoff hj

private theorem fits_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a)
    (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) :
    Fits (validatorAddr m a k + off) 8 := by
  unfold Fits at hfit_part ⊢
  unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  have hmul : 128 * (k + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hk
  rw [Nat.mul_succ] at hmul
  omega

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a)
    (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a k + off) + BitVec.ofNat 64 j) := by
  have hmul : validatorMemBytes * k + off + 8 ≤ validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (k + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left validatorMemBytes hk
    rw [Nat.mul_succ] at this
    unfold validatorMemBytes at *; omega
  unfold Fits at hfit_part
  unfold validatorAddr validatorAddrAt validatorsPartOffset
  rw [show a.state + validatorsPartOffsetAt a.preset m a.state + validatorMemBytes * k + off =
      (a.state + validatorsPartOffsetAt a.preset m a.state) + (validatorMemBytes * k + off) from by omega]
  exact addr_within_sub
    (base := a.state + validatorsPartOffsetAt a.preset m a.state)
    (off := validatorMemBytes * k + off) (j := j) (len := validatorMemBytes * validatorsCount m a)
    hfit_part hmul hj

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
          change BitVec.ofNat 64 (b + off) + BitVec.ofNat 64 (j + 1) =
            BitVec.ofNat 64 (b + (off + 1)) + BitVec.ofNat 64 j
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
    (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hle := presetText_le_fetchText p
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (by omega), ?_,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega), ?_⟩
  · intro hal
    by_cases hm4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (h4 hm4)
    · have hf := pc_align4_false (off := off) hpl.2.1 (by omega) hpl.1 (by omega)
      rw [hpc, hf] at hal; cases hal
  · intro hal
    by_cases hm4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (h4 hm4)
    · have hf := pc_align4_false (off := off) hpl.2.1 (by omega) hpl.1 (by omega)
      rw [hpc, hf] at hal; cases hal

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
      .ok (.Retire_Success ()) (writeGpr next rd ((imm +++ 0#12).signExtend 64)) := by
    simpa [ins] using exec_UTYPE_LUI next imm rd
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_clui1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p off = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iClui1) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev h4
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_U (.UTYPE ((1#6 : BitVec 6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui1).run next = .ok (.ExecuteAs exp) next := rfl
  have hval : (((1#6 : BitVec 6).signExtend 20) +++ 0#12).signExtend 64 = (0x1000#64 : Addr) := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, hval] using exec_UTYPE_LUI next ((1#6 : BitVec 6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) iClui1 (dec_clui1 m hboard) hret, hb', hag'⟩

private theorem step_i_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (iAddi imm12 rs1 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iAddi imm12 rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAddi imm12 rs1 rd)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iAddi imm12 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm12.signExtend 64)) := by
    simpa [iAddi] using exec_ITYPE next s (hagree.regs.next pc') imm12 rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iAddi imm12 rs1 rd) rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' (iAddi imm12 rs1 rd) hdec hret, hb', hag'⟩

private theorem step_i_xori1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0013c393#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iXori1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iXori1) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0013c393#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iXori1).run next =
      .ok (.Retire_Success ()) (writeGpr next 7#5 (s.reg 7#5 ^^^ 1#64)) := by
    have h1 : (1#12 : BitVec 12).signExtend 64 = 1#64 := rfl
    simpa [iXori1, h1] using exec_ITYPE next s (hagree.regs.next pc') 1#12 7#5 7#5 .XORI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iXori1 7#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0013c393#32 hread4 hnrvc' iXori1 (dec_xori1 m hboard) hret, hb', hag'⟩

private theorem step_sltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x006f33b3#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iSltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSltu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x006f33b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iSltu).run next =
      .ok (.Retire_Success ())
        (writeGpr next 7#5 (if (s.reg 30#5).toNat < (s.reg 6#5).toNat then 1#64 else 0#64)) := by
    simpa [iSltu] using exec_RTYPE next s (hagree.regs.next pc') 6#5 30#5 7#5 .SLTU
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iSltu 7#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x006f33b3#32 hread4 hnrvc' iSltu (dec_sltu m hboard) hret, hb', hag'⟩

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCadd rsd rs2) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iCadd rsd rs2)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCadd rsd rs2)) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev h4
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCadd rsd rs2)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCadd rsd rs2) exp rsd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc (iCadd rsd rs2) hdec hret, hb', hag'⟩

private theorem step_i_ld_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (iLd5 imm12 rs1 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha_win : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8)
    (ha_al : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0)
    (ha_read : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLd5 imm12 rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iLd5 imm12 rs1 rd)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have hramNext : RAMAgrees canRead s.mem next := hagree.ram
  have hexec : (executeSupported (iLd5 imm12 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) := by
    simpa [iLd5] using execute_LOAD8_RAM next s rs1 rd imm12 hboardNext (hagree.regs.next pc')
      hramNext ha_win ha_al ha_read
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iLd5 imm12 rs1 rd) rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' (iLd5 imm12 rs1 rd) hdec hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCli imm6 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iCli imm6 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCli imm6 rd)) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev h4
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm12 : BitVec 12 := imm6.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 0#5, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCli imm6 rd)).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm12.signExtend 64 = imm6.signExtend 64 := signExtend_idem_le (by omega) (by omega) imm6
  have hz : s.reg 0#5 + imm12.signExtend 64 = imm6.signExtend 64 := by
    simp [CPU.reg, himm]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm6.signExtend 64)) := by
    simpa [exp, hz] using exec_ITYPE next s (hagree.regs.next pc') imm12 0#5 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCli imm6 rd) exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc (iCli imm6 rd) hdec hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCaddi imm6 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iCaddi imm6 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCaddi imm6 rd)) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev h4
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm12 : BitVec 12 := imm6.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCaddi imm6 rd)).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm12.signExtend 64 = imm6.signExtend 64 := signExtend_idem_le (by omega) (by omega) imm6
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    simpa [exp, himm] using exec_ITYPE next s (hagree.regs.next pc') imm12 rd rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCaddi imm6 rd) exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc (iCaddi imm6 rd) hdec hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm13 : BitVec 13) (himm2 : (imm13.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (iBltu imm13) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iBltu imm13)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBltu imm13)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have haligned : Sail.BitVec.access (s.pc + imm13.signExtend 64) 0 = 0#1 := by
    have hev_add : (s.pc + imm13.signExtend 64).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    have hb : (s.pc + imm13.signExtend 64)[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp hev_add
    exact congrArg BitVec.ofBool hb
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare imm13 6#5 5#5 haligned
  have hexec : (executeSupported (iBltu imm13)).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat) = true then
          setNextPC next (s.pc + imm13.signExtend 64)
        else next) := by
    simpa [iBltu, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 (iBltu imm13) (decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat))
      (s.pc + imm13.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s (iBltu imm13)) := by
    simpa [cpuStep, cpuAdvance, decide_eq_true_eq] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' (iBltu imm13) hdec hret, hb', hag''⟩

private theorem step_beq {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm13 : BitVec 13) (rs1 : Reg) (himm2 : (imm13.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs1, .BEQ))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs1, .BEQ))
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
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have hexec0 := run_BTYPE_BEQ next s (hagree.regs.next pc') hboardNext rs1 0#5 imm13 himm2 hm2
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg rs1 = s.reg 0#5) = true then setNextPC next (s.pc + imm13.signExtend 64) else next) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide (s.reg rs1 = s.reg 0#5)) (s.pc + imm13.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, cpuAdvance, decide_eq_true_eq] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_bne {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm13 : BitVec 13) (rs1 : Reg) (himm2 : (imm13.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs1, .BNE))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs1, .BNE))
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
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have hexec0 := run_BTYPE_BNE next s (hagree.regs.next pc') hboardNext rs1 0#5 imm13 himm2 hm2
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg rs1 ≠ s.reg 0#5) = true then setNextPC next (s.pc + imm13.signExtend 64) else next) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide (s.reg rs1 ≠ s.reg 0#5)) (s.pc + imm13.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, cpuAdvance, decide_eq_true_eq] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p off = 0xb7d5#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCjLp) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCjLp) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev h4
  have hread2 : readValue s.mem s.pc 2 = 0xb7d5#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCjLp).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-28#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCjLp exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7d5#16 hread2 (by decide) iCjLp (dec_cjLp m hboard) hret, hb', hag'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00763023#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (dst : Nat) (ha_eq : s.reg 12#5 = addr dst) (hal : dst % 8 = 0) (hfit : Fits dst 8)
    (hwin : RAMWindow (addr dst) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd7) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00763023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha12 : s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr dst := by
    rw [h0, BitVec.add_zero, ha_eq]
  have hal_a : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : dst < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 7#5 12#5 0#12 (ha12.symm ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd7) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00763023#32 hread4 hnrvc' iSd7 (dec_sd7 m hboard) hret, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (h4 : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev h4
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hra
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet exp _ hexp hexec
  have hpc_eq := mask1_eq_of_even (s.reg 1#5) hra
  have hs_eq : ({ pc := s.reg 1#5, regs := s.regs, mem := s.mem } : CPU) = cpuStep s iRet := by
    change ({ pc := s.reg 1#5, regs := s.regs, mem := s.mem } : CPU) = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
    rw [hpc_eq]
  have hag'' : StateAgrees canRead m' (cpuStep s iRet) := hs_eq ▸ hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag''⟩

/-! ## Abstract Trace & Access Specification -/

private def loopIterAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List DataAccess :=
  [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩,
   ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 => loopIterAccesses m a idx ++ loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if genesisTime m a < minGenesisTime m a then
    [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
     ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
     ⟨true, addr a.out, 8⟩]
  else
    [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
     ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
     ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] ++
      loopAccesses m a 0 (validatorsCount m a) ++
      [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩,
       ⟨true, addr a.out, 8⟩]

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 7
  | idx, rem + 1 =>
    (if validatorActivationEpoch m a idx = 0 then
      (if validatorExitEpoch m a idx = 0 then 7 else 9)
     else 6) + loopSteps m a (idx + 1) rem

private def fullSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if genesisTime m a < minGenesisTime m a then 7
  else 14 + loopSteps m a 0 (validatorsCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 7 + 9 * rem
  | 0, _ => by simp [loopSteps]
  | rem + 1, idx => by
    have ih := loopSteps_le m a rem (idx + 1)
    by_cases h1 : validatorActivationEpoch m a idx = 0 <;>
      by_cases h2 : validatorExitEpoch m a idx = 0 <;>
      simp [loopSteps, h1, h2] <;> omega

private theorem fullSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    fullSteps m a ≤ stepBound m a := by
  unfold fullSteps stepBound
  by_cases hlt : genesisTime m a < minGenesisTime m a
  · simp [hlt]; omega
  · simp only [hlt, ite_false]
    have hl := loopSteps_le m a (validatorsCount m a) 0
    omega

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, ha => by simp [loopAccesses] at ha
  | rem + 1, idx, acc, ha => by
    simp only [loopAccesses, loopIterAccesses, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | hrest
    · rfl
    · rfl
    · exact loopAccesses_writes_empty m a rem (idx + 1) acc hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc,
      idx + rem ≤ validatorsCount m a →
      Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ DataAccess.addresses acc, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc hsum hfit_part ha p hp
    simp only [loopAccesses, loopIterAccesses, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    have hidx : idx < validatorsCount m a := by omega
    have hfit_v : Fits (validatorAddr m a idx) validatorMemBytes := by
      unfold Fits at hfit_part ⊢
      unfold validatorAddr validatorAddrAt validatorsPartOffset at *
      have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hidx
      omega
    rcases ha with (rfl | rfl) | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hidx
        validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hidx
        validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj))
    · exact ih (idx + 1) acc (by omega) hfit_part hrest p hp

/-! ## Tail, Loop & Top-Level Function Evaluation -/

private theorem flatMap_accesses_cons (pc sp : Addr) (accs : List DataAccess)
    (tgt : Option Addr) (evs : List Event) :
    (⟨pc, sp, accs, tgt⟩ :: evs).flatMap Event.accesses = accs ++ evs.flatMap Event.accesses := by
  simp [List.flatMap]

private theorem calls_cons_none (e : Env) (pc sp : Addr) (accs : List DataAccess)
    (evs : List Event) :
    Contract.calls e (⟨pc, sp, accs, none⟩ :: evs) = Contract.calls e evs := by
  simp [Contract.calls]

private theorem dataAccessesAt_ld (s : CPU) (imm12 : BitVec 12) (rs1 rd : Reg) :
    dataAccessesAt s (iLd5 imm12 rs1 rd) =
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }] := rfl

private theorem dataAccessesAt_sd7 (s : CPU) :
    dataAccessesAt s iSd7 = [{ write := true, address := s.reg 12#5, bytes := 8 }] := rfl

private theorem dataAccessesAt_lui80 (s : CPU) : dataAccessesAt s iLui80 = [] := rfl
private theorem dataAccessesAt_clui1 (s : CPU) : dataAccessesAt s iClui1 = [] := rfl
private theorem dataAccessesAt_addi (s : CPU) (imm12 : BitVec 12) (rs1 rd : Reg) :
    dataAccessesAt s (iAddi imm12 rs1 rd) = [] := rfl
private theorem dataAccessesAt_xori1 (s : CPU) : dataAccessesAt s iXori1 = [] := rfl
private theorem dataAccessesAt_cadd (s : CPU) (rsd rs2 : Reg) :
    dataAccessesAt s (iCadd rsd rs2) = [] := rfl
private theorem dataAccessesAt_cli (s : CPU) (imm6 : BitVec 6) (rd : Reg) :
    dataAccessesAt s (iCli imm6 rd) = [] := rfl
private theorem dataAccessesAt_caddi (s : CPU) (imm6 : BitVec 6) (rd : Reg) :
    dataAccessesAt s (iCaddi imm6 rd) = [] := rfl
private theorem dataAccessesAt_bltu (s : CPU) (imm13 : BitVec 13) :
    dataAccessesAt s (iBltu imm13) = [] := rfl
private theorem dataAccessesAt_beqzLp (s : CPU) : dataAccessesAt s iBeqzLp = [] := rfl
private theorem dataAccessesAt_bnezLp (s : CPU) : dataAccessesAt s iBnezLp = [] := rfl
private theorem dataAccessesAt_beqExLp (s : CPU) : dataAccessesAt s iBeqExLp = [] := rfl
private theorem dataAccessesAt_cjLp (s : CPU) : dataAccessesAt s iCjLp = [] := rfl
private theorem dataAccessesAt_sltu (s : CPU) : dataAccessesAt s iSltu = [] := rfl

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hwin_out : RAMWindow (addr a.out) 8)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (mT : SailMachine) (sT : CPU) (resBool : Bool)
    (hbT : ScalarBoard mT) (hagT : StateAgrees e.canRead mT sT)
    (hplT : CodePlaced a.preset e.base sT.mem)
    (hpcT : sT.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hs_ra : sT.reg 1#5 = e.cpu.reg 1#5)
    (hs_t2 : sT.reg 7#5 = if resBool then 1#64 else 0#64)
    (hs_a2 : sT.reg 12#5 = addr a.out)
    (hs_pres : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      SailWalk e.canRead mT sT mf sf evs ∧
      (evs.flatMap Event.accesses) = [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evs.length = 3 ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (sf.reg 10#5).toNat = Status.OK ∧
      (∀ p, sf.mem p = store64Mem sT.mem (addr a.out) (if resBool then 1#64 else 0#64) p) := by
  have hout_al : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.1
  -- +0: sd t2, 0(a2)
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_sd a.preset mT sT e.base (tailOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_tl_00 a.preset) (by cases a.preset <;> decide)
      hbT hagT hplT him hpcT a.out hs_a2 hout_al hfit_out hwin_out
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sT iSd7 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = { cpuAdvance sT 4 with mem := store64Mem sT.mem (sT.reg 12#5) (sT.reg 7#5) } := by
    rw [hs1]; exact cpuStep_sd7 sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs1_cpu]; simp only [cpuAdvance_pc, hpcT, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = store64Mem sT.mem (addr a.out) (if resBool then 1#64 else 0#64) := by
    rw [hs1_cpu, hs_a2, hs_t2]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by
    rw [hs1_mem]; exact codePlaced_store64 hplT a.out _ hfit_out hApart
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu]; exact hs_ra
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_cpu]; exact hs_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs1_cpu]; exact hs_pres r hr
  -- +4: c.li a0, 0
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_c_li a.preset m1 s1 e.base (tailOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (fun _ => by cases a.preset <;> decide)
      0x4501#16 (ch_tl_04 a.preset) (by decide) 0#6 10#5 (dec_cli10 m1 hb1) hb1 hag1 hs1_pl him hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iCli 0#6 10#5) := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 10#5 0#64 := by
    rw [hs2]; exact cpuStep_cli s1 0#6 10#5
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 6) := by
    rw [hs2_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_ra_mod : (s2.reg 1#5).toNat % 2 = 0 := hs2_ra ▸ hra_mod
  have hs2_10 : s2.reg 10#5 = 0#64 := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide)]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
  -- +6: c.jr ra
  obtain ⟨mf, hstepf, _hbf, hagf⟩ :=
    step_ret a.preset m2 s2 e.base (tailOff a.preset + 6) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (fun h => by revert h; cases a.preset <;> decide)
      (ch_tl_06 a.preset) hb2 hag2 hs2_pl him hs2_pc hs2_ra_mod
  obtain ⟨sf, hsf⟩ : ∃ sf, sf = cpuStep s2 iRet := ⟨_, rfl⟩
  rw [← hsf] at hagf
  have hsf_cpu : sf = { s2 with pc := s2.reg 1#5 &&& ~~~(1 : Addr) } := by
    rw [hsf]; exact cpuStep_ret s2
  have hsf_pc : sf.pc = e.cpu.reg 1#5 := by
    rw [hsf_cpu, hs2_ra, mask1_eq_of_even _ hra_mod]
  have hsf_mem : sf.mem = store64Mem sT.mem (addr a.out) (if resBool then 1#64 else 0#64) := by
    rw [hsf_cpu, hs2_mem, hs1_mem]
  have hsf_10 : (sf.reg 10#5).toNat = Status.OK := by
    rw [hsf_cpu]; change (s2.reg 10#5).toNat = Status.OK; rw [hs2_10]; rfl
  have hsf_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hsf_cpu]; exact hs2_pres r hr
  have hwalk : SailWalk e.canRead mT sT mf sf
      [⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iSd7, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iCli 0#6 10#5), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iRet, none⟩] :=
    sailWalk_cons_nc rfl hstep1 hs1 hag1
      (sailWalk_cons_nc rfl hstep2 hs2 hag2
        (SailWalk.last rfl hstepf hsf hagf))
  have hacc : ([⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iSd7, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iCli 0#6 10#5), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iRet, none⟩].flatMap Event.accesses) =
      [{ write := true, address := addr a.out, bytes := 8 }] := by
    simp [dataAccessesAt, hs_a2]
  have hsp : ∀ ev ∈ ([⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iSd7, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iCli 0#6 10#5), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iRet, none⟩] : List Event), ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hs_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs1_sp
    · exact hs2_sp
  exact ⟨mf, sf, _, hwalk, hacc, rfl, by simp [Contract.calls], hsp, hsf_pc, hsf_pres, hsf_10, fun p => congrFun hsf_mem p⟩

private theorem loop_eval_zero (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hwin_mcnt : RAMWindow (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8)
    (hcan_mcnt : canReadSpan e.canRead (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 = true)
    (hwin_out : RAMWindow (addr a.out) 8)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (idx acc : Nat) (mS : SailMachine) (sS : CPU)
    (_hsum : idx + 0 = validatorsCount m a)
    (hbound : acc + 0 < 2 ^ 64)
    (_hbound_cnt : acc + 0 ≤ validatorsCount m a)
    (hbS : ScalarBoard mS)
    (hagS : StateAgrees e.canRead mS sS)
    (hplS : CodePlaced a.preset e.base sS.mem)
    (hmemS : ∀ p, sS.mem p = m p)
    (hpcS : sS.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hs_ra : sS.reg 1#5 = e.cpu.reg 1#5)
    (hs_a1 : sS.reg 11#5 = addr a.config)
    (hs_a2 : sS.reg 12#5 = addr a.out)
    (_hs_t3 : sS.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx))
    (hs_t4 : sS.reg 29#5 = BitVec.ofNat 64 0)
    (hs_t5 : sS.reg 30#5 = BitVec.ofNat 64 acc)
    (hs_pres : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      SailWalk e.canRead mS sS mf sf evs ∧
      (evs.flatMap Event.accesses) = loopAccesses m a idx 0 ++
        [{ write := false, address := addr (a.config + configMinGenesisActiveValidatorCountOffset), bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 }] ∧
      evs.length = loopSteps m a idx 0 ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (sf.reg 10#5).toNat = Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out)
        (if decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx 0 acc) then 1#64 else 0#64) p) := by
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  have hcfg_al : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  -- +0: beqz t4, +0x1e -> epilOff
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_beq a.preset mS sS e.base (loopOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x000e8f63#32 (cw_lp_00 a.preset) (by cases a.preset <;> decide)
      0x001e#13 29#5 (by decide) (dec_beqzLp mS hbS) hbS hagS hplS him hpcS
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sS iBeqzLp := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hzero : sS.reg 29#5 = sS.reg 0#5 := by rw [hs_t4]; rfl
  have hs1_cpu : s1 = { sS with pc := sS.pc + (0x001e#13 : BitVec 13).signExtend 64 } := by
    rw [hs1]; simp [cpuStep, hzero]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (epilOff a.preset) := by
    rw [hs1_cpu]; simp only [hpcS, BitVec.add_assoc]
    have h30 : (0x001e#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 30 := by decide
    rw [h30, ← BitVec.ofNat_add]; cases a.preset <;> rfl
  have hs1_mem : s1.mem = sS.mem := by rw [hs1_cpu]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplS
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu]; exact hs_ra
  have hs1_a1 : s1.reg 11#5 = addr a.config := by rw [hs1_cpu]; exact hs_a1
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [hs1_cpu]; exact hs_a2
  have hs1_t5 : s1.reg 30#5 = BitVec.ofNat 64 acc := by rw [hs1_cpu]; exact hs_t5
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_cpu]; exact hs_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs1_cpu]; exact hs_pres r hr
  -- epil +0: ld t1(6), 0x3a8(a1(11))
  have ha_mcnt : s1.reg 11#5 + (0x3a8#12 : BitVec 12).signExtend 64 =
      addr (a.config + configMinGenesisActiveValidatorCountOffset) := by
    rw [hs1_a1, show (0x3a8#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 configMinGenesisActiveValidatorCountOffset by decide]
    exact addr_add_nat _ _ (by unfold Fits at hfit_cfg; unfold configMinGenesisActiveValidatorCountOffset configSize at *; omega)
  have ha_mcnt_al : (s1.reg 11#5 + (0x3a8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_mcnt]
    have hlt : a.config + configMinGenesisActiveValidatorCountOffset < 2 ^ 64 := by
      unfold Fits at hfit_cfg; unfold configMinGenesisActiveValidatorCountOffset configSize at *; omega
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold configMinGenesisActiveValidatorCountOffset; omega
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_i_ld_off a.preset m1 s1 e.base (epilOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x3a85b303#32 (cw_ep_00 a.preset) (by cases a.preset <;> decide)
      0x3a8#12 11#5 6#5 (dec_ldMcnt m1 hb1) hb1 hag1 hs1_pl him hs1_pc
      (ha_mcnt ▸ hwin_mcnt) ha_mcnt_al (ha_mcnt ▸ hcan_mcnt)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iLd5 0x3a8#12 11#5 6#5) := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem (s1.reg 11#5 + (0x3a8#12 : BitVec 12).signExtend 64)) := by
    rw [hs2]; exact cpuStep_ld s1 0x3a8#12 11#5 6#5
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (epilOff a.preset + 4) := by
    rw [hs2_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hfit_mcnt : Fits (a.config + configMinGenesisActiveValidatorCountOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; unfold configMinGenesisActiveValidatorCountOffset configSize at *; omega
  have hmemS_eq : sS.mem = m := funext hmemS
  have hs2_t1 : s2.reg 6#5 = BitVec.ofNat 64 (minGenesisActiveValidatorCount m a) := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), ha_mcnt, hs1_mem, hmemS_eq, read64Mem_eq_ofNat_u64At m _ hfit_mcnt]
    rfl
  have hs2_t5 : s2.reg 30#5 = BitVec.ofNat 64 acc := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_t5]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_a2 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_a2]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
  -- epil +4: sltu t2(7), t5(30), t1(6)
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_sltu a.preset m2 s2 e.base (epilOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_ep_04 a.preset) (by cases a.preset <;> decide)
      hb2 hag2 hs2_pl him hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iSltu := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 7#5
      (if (s2.reg 30#5).toNat < (s2.reg 6#5).toNat then 1#64 else 0#64) := by
    rw [hs3]; exact cpuStep_sltu s2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (epilOff a.preset + 8) := by
    rw [hs3_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
  have hmc_lt : minGenesisActiveValidatorCount m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hacc_lt : acc < 2 ^ 64 := by omega
  have hs3_t2 : s3.reg 7#5 =
      if decide (acc < minGenesisActiveValidatorCount m a) then 1#64 else 0#64 := by
    rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hs2_t5, hs2_t1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hmc_lt]
    by_cases hlt : acc < minGenesisActiveValidatorCount m a <;> simp [hlt]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_ra]
  have hs3_a2 : s3.reg 12#5 = addr a.out := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_a2]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_sp]
  have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]; exact hs2_pres r hr
  -- epil +8: xori t2(7), t2(7), 1
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_i_xori1 a.preset m3 s3 e.base (epilOff a.preset + 8) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_ep_08 a.preset) (by cases a.preset <;> decide)
      hb3 hag3 hs3_pl him hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iXori1 := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 7#5 (s3.reg 7#5 ^^^ 1#64) := by
    rw [hs4]; exact cpuStep_xori1 s3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
    rw [hs4_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,
        hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, tailOff]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
  have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_t2 : s4.reg 7#5 =
      if decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx 0 acc) then 1#64 else 0#64 := by
    rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_t2]
    change (if decide (acc < minGenesisActiveValidatorCount m a) then 1#64 else 0#64) ^^^ 1#64 =
      if decide (minGenesisActiveValidatorCount m a ≤ acc) then 1#64 else 0#64
    by_cases hle : minGenesisActiveValidatorCount m a ≤ acc
    · have hnot : ¬(acc < minGenesisActiveValidatorCount m a) := by omega
      simp [hle, hnot]
    · have hlt : acc < minGenesisActiveValidatorCount m a := by omega
      simp [hle, hlt]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_a2]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]; exact hs3_pres r hr
  obtain ⟨mf, sf, evs_tl, hwalk_tl, hacc_tl, hlen_tl, hcalls_tl, hsp_tl, hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
    eval_tail e m a hEnt hra_mod him hwin_out hApart m4 s4
      (decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx 0 acc))
      hb4 hag4 hs4_pl hs4_pc hs4_ra hs4_t2 hs4_a2 hs4_pres
  have hwalk : SailWalk e.canRead mS sS mf sf
      (⟨sS.pc, sS.reg 2#5, dataAccessesAt sS iBeqzLp, none⟩ ::
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd5 0x3a8#12 11#5 6#5), none⟩ ::
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iSltu, none⟩ ::
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iXori1, none⟩ :: evs_tl) :=
    sailWalk_cons_nc rfl hstep1 hs1 hag1
      (sailWalk_cons_nc rfl hstep2 hs2 hag2
        (sailWalk_cons_nc rfl hstep3 hs3 hag3
          (sailWalk_cons_nc rfl hstep4 hs4 hag4 hwalk_tl)))
  refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, fun p => ?_⟩
  · simp only [flatMap_accesses_cons, dataAccessesAt_beqzLp, dataAccessesAt_ld, dataAccessesAt_sltu,
      dataAccessesAt_xori1, ha_mcnt, hacc_tl, loopAccesses, List.nil_append, List.cons_append]
  · simp only [List.length_cons, loopSteps, hlen_tl]
  · simp only [calls_cons_none, hcalls_tl]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev
    · exact hs_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs1_sp
    · exact hs2_sp
    · exact hs3_sp
    · exact hsp_tl ev hev
  · rw [hsf_mem p, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmemS_eq]

private theorem loop_eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.canRead p 1 = true)
    (rem idx acc : Nat) (mS : SailMachine) (sS : CPU)
    (hsum : idx + (rem + 1) = validatorsCount m a)
    (hbound : acc + (rem + 1) < 2 ^ 64)
    (_hbound_cnt : acc + (rem + 1) ≤ validatorsCount m a)
    (hbS : ScalarBoard mS)
    (hagS : StateAgrees e.canRead mS sS)
    (hplS : CodePlaced a.preset e.base sS.mem)
    (hmemS : ∀ p, sS.mem p = m p)
    (hpcS : sS.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hs_ra : sS.reg 1#5 = e.cpu.reg 1#5)
    (hs_a1 : sS.reg 11#5 = addr a.config)
    (hs_a2 : sS.reg 12#5 = addr a.out)
    (hs_t3 : sS.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx))
    (hs_t4 : sS.reg 29#5 = BitVec.ofNat 64 (rem + 1))
    (hs_t5 : sS.reg 30#5 = BitVec.ofNat 64 acc)
    (hs_pres : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (m5 : SailMachine) (s5 : CPU) (evs5 : List Event),
      evs5 =
        [⟨sS.pc, e.cpu.reg 2#5, [], none⟩,
         ⟨e.base + BitVec.ofNat 64 (loopOff a.preset + 4), e.cpu.reg 2#5,
           [{ write := false, address := addr (validatorAddr m a idx + validatorActivationEpochOffset), bytes := 8 }], none⟩,
         ⟨e.base + BitVec.ofNat 64 (loopOff a.preset + 8), e.cpu.reg 2#5,
           [{ write := false, address := addr (validatorAddr m a idx + validatorExitEpochOffset), bytes := 8 }], none⟩,
         ⟨e.base + BitVec.ofNat 64 (loopOff a.preset + 12), e.cpu.reg 2#5, [], none⟩,
         ⟨e.base + BitVec.ofNat 64 (loopOff a.preset + 16), e.cpu.reg 2#5, [], none⟩] ∧
      (∀ (mf : SailMachine) (sf : CPU) (evs_rest : List Event),
        SailWalk e.canRead m5 s5 mf sf evs_rest →
        SailWalk e.canRead mS sS mf sf (evs5 ++ evs_rest)) ∧
      ScalarBoard m5 ∧
      StateAgrees e.canRead m5 s5 ∧
      CodePlaced a.preset e.base s5.mem ∧
      (∀ p, s5.mem p = m p) ∧
      s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) ∧
      s5.reg 1#5 = e.cpu.reg 1#5 ∧
      s5.reg 2#5 = e.cpu.reg 2#5 ∧
      s5.reg 11#5 = addr a.config ∧
      s5.reg 12#5 = addr a.out ∧
      s5.reg 5#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) ∧
      s5.reg 6#5 = BitVec.ofNat 64 (validatorExitEpoch m a idx) ∧
      s5.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) ∧
      s5.reg 29#5 = BitVec.ofNat 64 rem ∧
      s5.reg 30#5 = BitVec.ofNat 64 acc ∧
      (∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  have hidx_cnt : idx < validatorsCount m a := by omega
  have hrem_lt : rem + 1 < 2 ^ 64 := by omega
  have hrem_nz : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at this
    change rem + 1 = 0 at this; omega
  have hv_al : validatorAddr m a idx % 8 = 0 := by
    have hst_al : a.state % 8 = 0 := hEnt.1
    have hpo_al : validatorsPartOffset m a % 8 = 0 := hEnt.2.2.1
    unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
    omega
  have hfit_act : Fits (validatorAddr m a idx + validatorActivationEpochOffset) 8 :=
    fits_validator_field m a hfit_part hidx_cnt validatorActivationEpochOffset
      (by unfold validatorActivationEpochOffset validatorMemBytes; omega)
  have hfit_ex : Fits (validatorAddr m a idx + validatorExitEpochOffset) 8 :=
    fits_validator_field m a hfit_part hidx_cnt validatorExitEpochOffset
      (by unfold validatorExitEpochOffset validatorMemBytes; omega)
  have hcan_act : canReadSpan e.canRead (addr (validatorAddr m a idx + validatorActivationEpochOffset)) 8 = true := by
    apply canReadSpan_of_all
    intro j hj
    exact hcanR_part _ (within_validator_field m a hfit_part hidx_cnt
      validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj)
  have hcan_ex : canReadSpan e.canRead (addr (validatorAddr m a idx + validatorExitEpochOffset)) 8 = true := by
    apply canReadSpan_of_all
    intro j hj
    exact hcanR_part _ (within_validator_field m a hfit_part hidx_cnt
      validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj)
  have hwin_act : RAMWindow (addr (validatorAddr m a idx + validatorActivationEpochOffset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_act (fun j hj =>
      hcanR_part _ (within_validator_field m a hfit_part hidx_cnt
        validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj))
  have hwin_ex : RAMWindow (addr (validatorAddr m a idx + validatorExitEpochOffset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_ex (fun j hj =>
      hcanR_part _ (within_validator_field m a hfit_part hidx_cnt
        validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj))
  -- +0: beqz t4, +0x1e (not taken)
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_beq a.preset mS sS e.base (loopOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x000e8f63#32 (cw_lp_00 a.preset) (by cases a.preset <;> decide)
      0x001e#13 29#5 (by decide) (dec_beqzLp mS hbS) hbS hagS hplS him hpcS
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sS iBeqzLp := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hnz : sS.reg 29#5 ≠ sS.reg 0#5 := by rw [hs_t4]; exact hrem_nz
  have hs1_cpu : s1 = cpuAdvance sS 4 := by
    rw [hs1]; simp [cpuStep, hnz, cpuAdvance]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 4) := by
    rw [hs1_cpu]; simp only [cpuAdvance_pc, hpcS, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = sS.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplS
  have hs1_t3 : s1.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) := by
    rw [hs1_cpu]; exact hs_t3
  have hs1_t4 : s1.reg 29#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs1_cpu]; exact hs_t4
  have hs1_t5 : s1.reg 30#5 = BitVec.ofNat 64 acc := by rw [hs1_cpu]; exact hs_t5
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu]; exact hs_ra
  have hs1_a1 : s1.reg 11#5 = addr a.config := by rw [hs1_cpu]; exact hs_a1
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [hs1_cpu]; exact hs_a2
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_cpu]; exact hs_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs1_cpu]; exact hs_pres r hr
  -- +4: ld t0(5), 0x68(t3(28))
  have ha_act : s1.reg 28#5 + (0x068#12 : BitVec 12).signExtend 64 =
      addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
    rw [hs1_t3, show (0x068#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorActivationEpochOffset by decide]
    unfold addr validatorAddr validatorAddrAt validatorsPartOffset; rw [← BitVec.ofNat_add]
  have ha_act_al : (s1.reg 28#5 + (0x068#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_act]
    have hlt : validatorAddr m a idx + validatorActivationEpochOffset < 2 ^ 64 := by
      unfold Fits at hfit_act; omega
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold validatorActivationEpochOffset; omega
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_i_ld_off a.preset m1 s1 e.base (loopOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x068e3283#32 (cw_lp_04 a.preset) (by cases a.preset <;> decide)
      0x068#12 28#5 5#5 (dec_ldAct m1 hb1) hb1 hag1 hs1_pl him hs1_pc
      (ha_act ▸ hwin_act) ha_act_al (ha_act ▸ hcan_act)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iLd5 0x068#12 28#5 5#5) := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 5#5 (read64Mem s1.mem (s1.reg 28#5 + (0x068#12 : BitVec 12).signExtend 64)) := by
    rw [hs2]; exact cpuStep_ld s1 0x068#12 28#5 5#5
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 8) := by
    rw [hs2_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hmemS_eq : sS.mem = m := funext hmemS
  have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), ha_act, hs1_mem, hmemS_eq, read64Mem_eq_ofNat_u64At m _ hfit_act]
    rfl
  have hs2_t3 : s2.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_t3]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  -- +8: ld t1(6), 0x70(t3(28))
  have ha_ex : s2.reg 28#5 + (0x070#12 : BitVec 12).signExtend 64 =
      addr (validatorAddr m a idx + validatorExitEpochOffset) := by
    rw [hs2_t3, show (0x070#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorExitEpochOffset by decide]
    unfold addr validatorAddr validatorAddrAt validatorsPartOffset; rw [← BitVec.ofNat_add]
  have ha_ex_al : (s2.reg 28#5 + (0x070#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_ex]
    have hlt : validatorAddr m a idx + validatorExitEpochOffset < 2 ^ 64 := by
      unfold Fits at hfit_ex; omega
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold validatorExitEpochOffset; omega
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_i_ld_off a.preset m2 s2 e.base (loopOff a.preset + 8) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x070e3303#32 (cw_lp_08 a.preset) (by cases a.preset <;> decide)
      0x070#12 28#5 6#5 (dec_ldEx m2 hb2) hb2 hag2 hs2_pl him hs2_pc
      (ha_ex ▸ hwin_ex) ha_ex_al (ha_ex ▸ hcan_ex)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iLd5 0x070#12 28#5 6#5) := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 6#5 (read64Mem s2.mem (s2.reg 28#5 + (0x070#12 : BitVec 12).signExtend 64)) := by
    rw [hs3]; exact cpuStep_ld s2 0x070#12 28#5 6#5
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 12) := by
    rw [hs3_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
  have hs3_t1 : s3.reg 6#5 = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
    rw [hs3_cpu, cpuPut_reg_eq _ (by decide), ha_ex, hs2_mem, hs1_mem, hmemS_eq, read64Mem_eq_ofNat_u64At m _ hfit_ex]
    rfl
  have hs3_t3 : s3.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_t3]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_sp]
  -- +12: addi t3(28), t3(28), 0x80
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_i_addi a.preset m3 s3 e.base (loopOff a.preset + 12) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x080e0e13#32 (cw_lp_0c a.preset) (by cases a.preset <;> decide)
      0x080#12 28#5 28#5 (dec_addi28 m3 hb3) hb3 hag3 hs3_pl him hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi 0x080#12 28#5 28#5) := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 28#5 (s3.reg 28#5 + (0x080#12 : BitVec 12).signExtend 64) := by
    rw [hs4]; exact cpuStep_addi s3 0x080#12 28#5 28#5
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 16) := by
    rw [hs4_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
  have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_t3 : s4.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) := by
    rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_t3,
      show (0x080#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorMemBytes by decide]
    unfold addr; rw [← BitVec.ofNat_add]
    have hnat : a.state + validatorsPartOffset m a + validatorMemBytes * idx + validatorMemBytes =
        a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1) := by
      unfold validatorMemBytes; omega
    rw [hnat]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_sp]
  -- +16: c.addi t4(29), -1
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_c_addi a.preset m4 s4 e.base (loopOff a.preset + 16) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (fun h => by revert h; cases a.preset <;> decide)
      0x1efd#16 (ch_lp_10 a.preset) (by decide) 0x3f#6 29#5 (dec_caddi29 m4 hb4) hb4 hag4 hs4_pl him hs4_pc
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 (iCaddi 0x3f#6 29#5) := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 29#5 (s4.reg 29#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
    rw [hs5]; exact cpuStep_caddi s4 0x3f#6 29#5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) := by
    rw [hs5_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
  have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
  have hreg5_kept : ∀ r : Reg, r ≠ 0#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 28#5 → r ≠ 29#5 →
      s5.reg r = s1.reg r := by
    intro r h0 h5 h6 h28 h29
    rw [hs5_cpu, cpuPut_reg_ne _ h0 h29, cpuAdvance_reg,
      hs4_cpu, cpuPut_reg_ne _ h0 h28, cpuAdvance_reg,
      hs3_cpu, cpuPut_reg_ne _ h0 h6, cpuAdvance_reg,
      hs2_cpu, cpuPut_reg_ne _ h0 h5, cpuAdvance_reg]
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 :=
    (hreg5_kept 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_ra
  have hs5_a1 : s5.reg 11#5 = addr a.config :=
    (hreg5_kept 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_a1
  have hs5_a2 : s5.reg 12#5 = addr a.out :=
    (hreg5_kept 12#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_a2
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
      hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
      hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_t0]
  have hs5_t1 : s5.reg 6#5 = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
      hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_t1]
  have hs5_t3 : s5.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_t3]
  have hs5_t4 : s5.reg 29#5 = BitVec.ofNat 64 rem := by
    have h4_29 : s4.reg 29#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_t4]
    rw [hs5_cpu, cpuPut_reg_eq _ (by decide), h4_29]
    have hm1 : (0x3f#6 : BitVec 6).signExtend 64 = -1#64 := by decide
    rw [hm1]; apply BitVec.eq_of_toNat_eq; bv_omega
  have hs5_t5 : s5.reg 30#5 = BitVec.ofNat 64 acc :=
    (hreg5_kept 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_t5
  have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    exact (hreg5_kept _ hne.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.1).trans (hs1_pres r hr)
  have hs5_mem : ∀ p, s5.mem p = m p := fun p => by
    rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmemS p
  refine ⟨m5, s5, _, rfl, ?_, hb5, hag5, hs5_pl, hs5_mem, hs5_pc, hs5_ra, hs5_sp, hs5_a1, hs5_a2,
    hs5_t0, hs5_t1, hs5_t3, hs5_t4, hs5_t5, hs5_pres⟩
  intro mf sf evs_rest hrest
  have hsp0 : sS.reg 2#5 = e.cpu.reg 2#5 := hs_pres 2 (by simp [lp64dPreservedRegs])
  have hacc0 : dataAccessesAt sS iBeqzLp = [] := rfl
  have hacc1 : dataAccessesAt s1 (iLd5 0x068#12 28#5 5#5) =
      [{ write := false, address := addr (validatorAddr m a idx + validatorActivationEpochOffset), bytes := 8 }] := by
    simp only [dataAccessesAt_ld]; rw [ha_act]
  have hacc2 : dataAccessesAt s2 (iLd5 0x070#12 28#5 6#5) =
      [{ write := false, address := addr (validatorAddr m a idx + validatorExitEpochOffset), bytes := 8 }] := by
    simp only [dataAccessesAt_ld]; rw [ha_ex]
  have hacc3 : dataAccessesAt s3 (iAddi 0x080#12 28#5 28#5) = [] := rfl
  have hacc4 : dataAccessesAt s4 (iCaddi 0x3f#6 29#5) = [] := rfl
  have hwalk0 := sailWalk_cons_nc rfl hstep1 hs1 hag1
    (sailWalk_cons_nc rfl hstep2 hs2 hag2
      (sailWalk_cons_nc rfl hstep3 hs3 hag3
        (sailWalk_cons_nc rfl hstep4 hs4 hag4
          (sailWalk_cons_nc rfl hstep5 hs5 hag5 hrest))))
  simp only [hsp0, hacc0, hs1_sp, hs1_pc, hacc1, hs2_sp, hs2_pc, hacc2,
    hs3_sp, hs3_pc, hacc3, hs4_sp, hs4_pc, hacc4, List.cons_append, List.nil_append] at hwalk0 ⊢
  exact hwalk0

set_option maxRecDepth 1000000 in
private theorem loop_step_exited (e : Env) (a : Args)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (m6 : SailMachine) (s5 s6 : CPU)
    (hs6_cpu : s6 = cpuAdvance s5 4)
    (hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 22))
    (hs6_pl : CodePlaced a.preset e.base s6.mem)
    (hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5)
    (hb6 : ScalarBoard m6) (hag6 : StateAgrees e.canRead m6 s6)
    (hzero6 : s6.reg 6#5 = s6.reg 0#5) :
    ∃ (m7 : SailMachine) (s7 : CPU) (ev6 : Event),
      ev6 = ⟨s6.pc, e.cpu.reg 2#5, [], none⟩ ∧
      (∀ mf sf evs_rest, SailWalk e.canRead m7 s7 mf sf evs_rest →
        SailWalk e.canRead m6 s6 mf sf (ev6 :: evs_rest)) ∧
      ScalarBoard m7 ∧ StateAgrees e.canRead m7 s7 ∧
      CodePlaced a.preset e.base s7.mem ∧
      (∀ p, s7.mem p = s6.mem p) ∧
      s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      (∀ r : Reg, s7.reg r = s5.reg r) := by
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_beq a.preset m6 s6 e.base (loopOff a.preset + 22) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0xfe0305e3#32 (cw_lp_16 a.preset) (by cases a.preset <;> decide)
      0x1fea#13 6#5 (by decide) (dec_beqExLp m6 hb6) hb6 hag6 hs6_pl him hs6_pc
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iBeqExLp := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = { s6 with pc := s6.pc + (0x1fea#13 : BitVec 13).signExtend 64 } :=
    hs7.trans (cpuStep_beqExLp_t s6 hzero6)
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs7_cpu]; simp only [hs6_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by cases a.preset <;> decide)
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]
  have hs7_pl : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hs6_pl
  have hs7_regs : ∀ r, s7.reg r = s5.reg r := by
    intro r; change (if r = 0 then 0 else s7.regs r) = (if r = 0 then 0 else s5.regs r)
    rw [hs7_cpu, hs6_cpu]; rfl
  refine ⟨m7, s7, ⟨s6.pc, e.cpu.reg 2#5, [], none⟩, rfl, ?_, hb7, hag7, hs7_pl,
    fun p => by rw [hs7_mem], hs7_pc, hs7_regs⟩
  intro mf sf evs_rest hrest
  have hacc6 : dataAccessesAt s6 iBeqExLp = [] := rfl
  have hwalk0 := sailWalk_cons_nc rfl hstep7 hs7 hag7 hrest
  simp only [hs6_sp, hacc6] at hwalk0
  exact hwalk0

set_option maxRecDepth 1000000 in
private theorem loop_step_inactive (e : Env) (a : Args)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (m5 : SailMachine) (s5 : CPU)
    (hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18))
    (hs5_pl : CodePlaced a.preset e.base s5.mem)
    (hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5)
    (hb5 : ScalarBoard m5) (hag5 : StateAgrees e.canRead m5 s5)
    (hnz5 : s5.reg 5#5 ≠ s5.reg 0#5) :
    ∃ (m6 : SailMachine) (s6 : CPU) (ev5 : Event),
      ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ ∧
      (∀ mf sf evs_rest, SailWalk e.canRead m6 s6 mf sf evs_rest →
        SailWalk e.canRead m5 s5 mf sf (ev5 :: evs_rest)) ∧
      ScalarBoard m6 ∧ StateAgrees e.canRead m6 s6 ∧
      CodePlaced a.preset e.base s6.mem ∧
      (∀ p, s6.mem p = s5.mem p) ∧
      s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      (∀ r : Reg, s6.reg r = s5.reg r) := by
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_bne a.preset m5 s5 e.base (loopOff a.preset + 18) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0xfe0297e3#32 (cw_lp_12 a.preset) (by cases a.preset <;> decide)
      0x1fee#13 5#5 (by decide) (dec_bnezLp m5 hb5) hb5 hag5 hs5_pl him hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iBnezLp := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_cpu : s6 = { s5 with pc := s5.pc + (0x1fee#13 : BitVec 13).signExtend 64 } :=
    hs6.trans (cpuStep_bnezLp_nt s5 hnz5)
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs6_cpu]; simp only [hs5_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by cases a.preset <;> decide)
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]
  have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
  have hs6_regs : ∀ r, s6.reg r = s5.reg r := by
    intro r; change (if r = 0 then 0 else s6.regs r) = (if r = 0 then 0 else s5.regs r)
    rw [hs6_cpu]
  refine ⟨m6, s6, ⟨s5.pc, e.cpu.reg 2#5, [], none⟩, rfl, ?_, hb6, hag6, hs6_pl,
    fun p => by rw [hs6_mem], hs6_pc, hs6_regs⟩
  intro mf sf evs_rest hrest
  have hacc5 : dataAccessesAt s5 iBnezLp = [] := rfl
  have hwalk0 := sailWalk_cons_nc rfl hstep6 hs6 hag6 hrest
  simp only [hs5_sp, hacc5] at hwalk0
  exact hwalk0

set_option maxRecDepth 1000000 in
private theorem loop_step_active (e : Env) (a : Args)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (acc : Nat) (m6 : SailMachine) (s5 s6 : CPU)
    (hs6_cpu : s6 = cpuAdvance s5 4)
    (hs5_t5 : s5.reg 30#5 = BitVec.ofNat 64 acc)
    (hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 22))
    (hs6_pl : CodePlaced a.preset e.base s6.mem)
    (hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5)
    (hb6 : ScalarBoard m6) (hag6 : StateAgrees e.canRead m6 s6)
    (hnz6 : s6.reg 6#5 ≠ s6.reg 0#5) :
    ∃ (m9 : SailMachine) (s9 : CPU) (evs : List Event),
      evs = [⟨s6.pc, e.cpu.reg 2#5, [], none⟩,
             ⟨e.base + BitVec.ofNat 64 (loopOff a.preset + 26), e.cpu.reg 2#5, [], none⟩,
             ⟨e.base + BitVec.ofNat 64 (loopOff a.preset + 28), e.cpu.reg 2#5, [], none⟩] ∧
      (∀ mf sf evs_rest, SailWalk e.canRead m9 s9 mf sf evs_rest →
        SailWalk e.canRead m6 s6 mf sf (evs ++ evs_rest)) ∧
      ScalarBoard m9 ∧ StateAgrees e.canRead m9 s9 ∧
      CodePlaced a.preset e.base s9.mem ∧
      (∀ p, s9.mem p = s6.mem p) ∧
      s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      s9.reg 30#5 = BitVec.ofNat 64 (acc + 1) ∧
      (∀ r : Reg, r ≠ 0#5 → r ≠ 30#5 → s9.reg r = s5.reg r) := by
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_beq a.preset m6 s6 e.base (loopOff a.preset + 22) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0xfe0305e3#32 (cw_lp_16 a.preset) (by cases a.preset <;> decide)
      0x1fea#13 6#5 (by decide) (dec_beqExLp m6 hb6) hb6 hag6 hs6_pl him hs6_pc
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iBeqExLp := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = cpuAdvance s6 4 := hs7.trans (cpuStep_beqExLp_nt s6 hnz6)
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 26) := by
    rw [hs7_cpu]; simp only [cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
  have hs7_pl : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hs6_pl
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_cpu]; exact hs6_sp
  obtain ⟨m8, hstep8, hb8, hag8⟩ :=
    step_c_addi a.preset m7 s7 e.base (loopOff a.preset + 26) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (fun h => by revert h; cases a.preset <;> decide)
      0x0f05#16 (ch_lp_1a a.preset) (by decide) 1#6 30#5 (dec_caddi30 m7 hb7) hb7 hag7 hs7_pl him hs7_pc
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iCaddi 1#6 30#5) := ⟨_, rfl⟩
  rw [← hs8] at hag8
  have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 30#5 (s7.reg 30#5 + (1#6 : BitVec 6).signExtend 64) :=
    hs8.trans (cpuStep_caddi s7 1#6 30#5)
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 28) := by
    rw [hs8_cpu]; simp only [cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
  have hs8_pl : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hs7_pl
  have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]
  obtain ⟨m9, hstep9, hb9, hag9⟩ :=
    step_cj a.preset m8 s8 e.base (loopOff a.preset + 28) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (fun h => by revert h; cases a.preset <;> decide)
      (ch_lp_1c a.preset) hb8 hag8 hs8_pl him hs8_pc
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCjLp := ⟨_, rfl⟩
  rw [← hs9] at hag9
  have hs9_cpu : s9 = { s8 with pc := s8.pc + (-28#64 : Addr) } :=
    hs9.trans (cpuStep_cj s8)
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs9_cpu]; simp only [hs8_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by cases a.preset <;> decide)
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]
  have hs9_pl : CodePlaced a.preset e.base s9.mem := hs9_mem ▸ hs8_pl
  have hreg_kept : ∀ r : Reg, r ≠ 0#5 → r ≠ 30#5 → s9.reg r = s5.reg r := by
    intro r h0 h30
    have h98 : s9.reg r = s8.reg r := by
      change (if r = 0 then 0 else s9.regs r) = (if r = 0 then 0 else s8.regs r)
      rw [hs9_cpu]
    have h75 : s7.reg r = s5.reg r := by
      change (if r = 0 then 0 else s7.regs r) = (if r = 0 then 0 else s5.regs r)
      rw [hs7_cpu, hs6_cpu]; rfl
    rw [h98, hs8_cpu, cpuPut_reg_ne _ h0 h30, cpuAdvance_reg, h75]
  have hs9_t5 : s9.reg 30#5 = BitVec.ofNat 64 (acc + 1) := by
    have h98 : s9.reg 30#5 = s8.reg 30#5 := by
      change (if 30#5 = 0 then 0 else s9.regs 30#5) = (if 30#5 = 0 then 0 else s8.regs 30#5)
      rw [hs9_cpu]
    have h75 : s7.reg 30#5 = s5.reg 30#5 := by
      change (if 30#5 = 0 then 0 else s7.regs 30#5) = (if 30#5 = 0 then 0 else s5.regs 30#5)
      rw [hs7_cpu, hs6_cpu]; rfl
    rw [h98, hs8_cpu, cpuPut_reg_eq _ (by decide), h75, hs5_t5,
      show (1#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]
  refine ⟨m9, s9, _, rfl, ?_, hb9, hag9, hs9_pl, fun p => by rw [hs9_mem, hs8_mem, hs7_mem],
    hs9_pc, hs9_t5, hreg_kept⟩
  intro mf sf evs_rest hrest
  have hacc6 : dataAccessesAt s6 iBeqExLp = [] := rfl
  have hacc7 : dataAccessesAt s7 (iCaddi 1#6 30#5) = [] := rfl
  have hacc8 : dataAccessesAt s8 iCjLp = [] := rfl
  have hwalk0 := sailWalk_cons_nc rfl hstep7 hs7 hag7
    (sailWalk_cons_nc rfl hstep8 hs8 hag8
      (sailWalk_cons_nc rfl hstep9 hs9 hag9 hrest))
  simp only [hs6_sp, hs7_sp, hs7_pc, hs8_sp, hs8_pc, hacc6, hacc7, hacc8,
    List.cons_append, List.nil_append] at hwalk0 ⊢
  exact hwalk0

set_option maxRecDepth 1000000 in
private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.canRead p 1 = true)
    (hwin_mcnt : RAMWindow (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8)
    (hcan_mcnt : canReadSpan e.canRead (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 = true)
    (hwin_out : RAMWindow (addr a.out) 8)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q) :
    ∀ (rem idx acc : Nat) (mS : SailMachine) (sS : CPU),
      idx + rem = validatorsCount m a →
      acc + rem < 2 ^ 64 →
      acc + rem ≤ validatorsCount m a →
      ScalarBoard mS →
      StateAgrees e.canRead mS sS →
      CodePlaced a.preset e.base sS.mem →
      (∀ p, sS.mem p = m p) →
      sS.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sS.reg 1#5 = e.cpu.reg 1#5 →
      sS.reg 11#5 = addr a.config →
      sS.reg 12#5 = addr a.out →
      sS.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) →
      sS.reg 29#5 = BitVec.ofNat 64 rem →
      sS.reg 30#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
        SailWalk e.canRead mS sS mf sf evs ∧
        (evs.flatMap Event.accesses) = loopAccesses m a idx rem ++
          [{ write := false, address := addr (a.config + configMinGenesisActiveValidatorCountOffset), bytes := 8 },
           { write := true, address := addr a.out, bytes := 8 }] ∧
        evs.length = loopSteps m a idx rem ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        sf.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (sf.reg 10#5).toNat = Status.OK ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out)
          (if decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx rem acc) then 1#64 else 0#64) p) := by
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  have hcfg_al : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  intro rem
  induction rem with
  | zero =>
    intro idx acc mS sS hsum hbound hbound_cnt hbS hagS hplS hmemS hpcS hs_ra hs_a1 hs_a2 hs_t3 hs_t4 hs_t5 hs_pres
    exact loop_eval_zero e m a hEnt hra_mod him hwin_mcnt hcan_mcnt hwin_out hApart
      idx acc mS sS hsum hbound hbound_cnt hbS hagS hplS hmemS hpcS hs_ra hs_a1 hs_a2 hs_t3 hs_t4 hs_t5 hs_pres
  | succ rem ih =>
    intro idx acc mS sS hsum hbound hbound_cnt hbS hagS hplS hmemS hpcS hs_ra hs_a1 hs_a2 hs_t3 hs_t4 hs_t5 hs_pres
    obtain ⟨m5, s5, evs5, hevs5, hpref5, hb5, hag5, hs5_pl, hs5_mem, hs5_pc, hs5_ra, hs5_sp,
      hs5_a1, hs5_a2, hs5_t0, hs5_t1, hs5_t3, hs5_t4, hs5_t5, hs5_pres⟩ :=
      loop_eval_prefix e m a hEnt him hram hcanR_part rem idx acc mS sS hsum hbound hbound_cnt
        hbS hagS hplS hmemS hpcS hs_ra hs_a1 hs_a2 hs_t3 hs_t4 hs_t5 hs_pres
    have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
    have hact_zero_iff : (s5.reg 5#5 = s5.reg 0#5) ↔ validatorActivationEpoch m a idx = 0 := by
      rw [hs5_t0]; simp only [CPU.reg]
      constructor
      · intro h; have := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hact_lt] using this
      · intro h; rw [h]; rfl
    by_cases hact : validatorActivationEpoch m a idx = 0
    · obtain ⟨m6, hstep6, hb6, hag6⟩ :=
        step_bne a.preset m5 s5 e.base (loopOff a.preset + 18) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide) 0xfe0297e3#32 (cw_lp_12 a.preset) (by cases a.preset <;> decide)
          0x1fee#13 5#5 (by decide) (dec_bnezLp m5 hb5) hb5 hag5 hs5_pl him hs5_pc
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iBnezLp := ⟨_, rfl⟩
      rw [← hs6] at hag6
      have hzero5 : s5.reg 5#5 = s5.reg 0#5 := hact_zero_iff.mpr hact
      have hs6_cpu : s6 = cpuAdvance s5 4 := hs6.trans (cpuStep_bnezLp_t s5 hzero5)
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 22) := by
        rw [hs6_cpu]; simp only [cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
      have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
      have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_cpu]; exact hs5_sp
      have hex_lt : validatorExitEpoch m a idx < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
      have hex_zero_iff : (s6.reg 6#5 = s6.reg 0#5) ↔ validatorExitEpoch m a idx = 0 := by
        rw [hs6_cpu, cpuAdvance_reg, hs5_t1]; simp only [CPU.reg]
        constructor
        · intro h; have := congrArg BitVec.toNat h
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt] using this
        · intro h; rw [h]; rfl
      by_cases hex : validatorExitEpoch m a idx = 0
      · obtain ⟨m7, s7, ev6, hev6, hpref_ex, hb7, hag7, hs7_pl, hs7_mem, hs7_pc, hs7_regs⟩ :=
          loop_step_exited e a him m6 s5 s6 hs6_cpu hs6_pc hs6_pl hs6_sp hb6 hag6 (hex_zero_iff.mpr hex)
        obtain ⟨mf, sf, evs_rest, hwalk_rest, hacc_rest, hlen_rest, hcalls_rest, hsp_rest,
          hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
          ih (idx + 1) acc m7 s7 (by omega) (by omega) (by omega) hb7 hag7 hs7_pl
            (fun p => by rw [hs7_mem p, hs6_mem]; exact hs5_mem p) hs7_pc
            ((hs7_regs 1#5).trans hs5_ra) ((hs7_regs 11#5).trans hs5_a1) ((hs7_regs 12#5).trans hs5_a2)
            ((hs7_regs 28#5).trans hs5_t3) ((hs7_regs 29#5).trans hs5_t4) ((hs7_regs 30#5).trans hs5_t5)
            (fun r hr => (hs7_regs (BitVec.ofNat 5 r)).trans (hs5_pres r hr))
        have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem acc := by
          simp [countActiveRem, hact, hex]
        have hwalk : SailWalk e.canRead mS sS mf sf
            (evs5 ++ ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iBnezLp, none⟩ :: (ev6 :: evs_rest)) :=
          hpref5 mf sf _ (sailWalk_cons_nc rfl hstep6 hs6 hag6 (hpref_ex mf sf evs_rest hwalk_rest))
        refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, ?_⟩
        · rw [hevs5, hev6]; simp only [flatMap_accesses_cons, dataAccessesAt_bnezLp,
            hacc_rest, loopAccesses, loopIterAccesses, List.nil_append, List.cons_append]
        · rw [List.length_append, List.length_cons, List.length_cons, hevs5]
          simp [List.length_cons, List.length_nil, loopSteps, hact, hex, hlen_rest]; omega
        · rw [hevs5, hev6]; simp only [Contract.calls, List.filterMap_append, List.filterMap_cons, Option.map_none]
          simpa [Contract.calls] using hcalls_rest
        · intro ev hev
          rw [hevs5, hev6] at hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | hev
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hs5_sp
          · rfl
          · exact hsp_rest ev hev
        · rw [hcnt_eq]; exact hsf_mem
      · have hnz6 : s6.reg 6#5 ≠ s6.reg 0#5 := fun h => hex (hex_zero_iff.mp h)
        obtain ⟨m9, s9, evs_act, hevs_act, hpref_act, hb9, hag9, hs9_pl, hs9_mem,
          hs9_pc, hs9_t5, hreg8_kept⟩ :=
          loop_step_active e a him acc m6 s5 s6 hs6_cpu hs5_t5 hs6_pc hs6_pl hs6_sp hb6 hag6 hnz6
        obtain ⟨mf, sf, evs_rest, hwalk_rest, hacc_rest, hlen_rest, hcalls_rest, hsp_rest,
          hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
          ih (idx + 1) (acc + 1) m9 s9 (by omega) (by omega) (by omega) hb9 hag9 hs9_pl
            (fun p => by rw [hs9_mem p, hs6_mem]; exact hs5_mem p) hs9_pc
            ((hreg8_kept 1#5 (by decide) (by decide)).trans hs5_ra)
            ((hreg8_kept 11#5 (by decide) (by decide)).trans hs5_a1)
            ((hreg8_kept 12#5 (by decide) (by decide)).trans hs5_a2)
            ((hreg8_kept 28#5 (by decide) (by decide)).trans hs5_t3)
            ((hreg8_kept 29#5 (by decide) (by decide)).trans hs5_t4)
            hs9_t5
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              exact (hreg8_kept _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2).trans (hs5_pres r hr))
        have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem (acc + 1) := by
          simp [countActiveRem, hact, hex]
        have hwalk : SailWalk e.canRead mS sS mf sf
            (evs5 ++ ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iBnezLp, none⟩ :: (evs_act ++ evs_rest)) :=
          hpref5 mf sf _ (sailWalk_cons_nc rfl hstep6 hs6 hag6 (hpref_act mf sf evs_rest hwalk_rest))
        refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, ?_⟩
        · rw [hevs5, hevs_act]; simp only [dataAccessesAt_bnezLp, List.flatMap_cons, List.nil_append,
            hacc_rest, loopAccesses, loopIterAccesses, List.cons_append]
        · rw [List.length_append, List.length_cons, List.length_append, hevs5, hevs_act]
          simp [List.length_cons, List.length_nil, loopSteps, hact, hex, hlen_rest]; omega
        · rw [hevs5, hevs_act]; simp only [Contract.calls, List.filterMap_append, List.filterMap_cons, Option.map_none]
          simpa [Contract.calls] using hcalls_rest
        · intro ev hev
          rw [hevs5, hevs_act] at hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl) | rfl | (rfl | rfl | rfl) | hev
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hs5_sp
          · rfl
          · rfl
          · rfl
          · exact hsp_rest ev hev
        · rw [hcnt_eq]; exact hsf_mem
    · have hnz5 : s5.reg 5#5 ≠ s5.reg 0#5 := fun h => hact (hact_zero_iff.mp h)
      obtain ⟨m6, s6, ev5, hev5, hpref_in, hb6, hag6, hs6_pl, hs6_mem, hs6_pc, hs6_regs⟩ :=
        loop_step_inactive e a him m5 s5 hs5_pc hs5_pl hs5_sp hb5 hag5 hnz5
      obtain ⟨mf, sf, evs_rest, hwalk_rest, hacc_rest, hlen_rest, hcalls_rest, hsp_rest,
        hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
        ih (idx + 1) acc m6 s6 (by omega) (by omega) (by omega) hb6 hag6 hs6_pl
          (fun p => by rw [hs6_mem p]; exact hs5_mem p) hs6_pc
          ((hs6_regs 1#5).trans hs5_ra) ((hs6_regs 11#5).trans hs5_a1) ((hs6_regs 12#5).trans hs5_a2)
          ((hs6_regs 28#5).trans hs5_t3) ((hs6_regs 29#5).trans hs5_t4) ((hs6_regs 30#5).trans hs5_t5)
          (fun r hr => (hs6_regs (BitVec.ofNat 5 r)).trans (hs5_pres r hr))
      have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem acc := by
        simp [countActiveRem, hact]
      have hwalk : SailWalk e.canRead mS sS mf sf (evs5 ++ ev5 :: evs_rest) :=
        hpref5 mf sf _ (hpref_in mf sf evs_rest hwalk_rest)
      refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, ?_⟩
      · rw [hevs5, hev5]; simp only [flatMap_accesses_cons, hacc_rest,
          loopAccesses, loopIterAccesses, List.nil_append, List.cons_append]
      · rw [List.length_append, List.length_cons, hevs5]
        simp [List.length_cons, List.length_nil, loopSteps, hact, hlen_rest]; omega
      · rw [hevs5, hev5]; simp only [Contract.calls, List.filterMap_append, List.filterMap_cons, Option.map_none]
        simpa [Contract.calls] using hcalls_rest
      · intro ev hev
        rw [hevs5, hev5] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl) | rfl | hev
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact hsp_rest ev hev
      · rw [hcnt_eq]; exact hsf_mem

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ (f : Contract.Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      (evs.flatMap Event.accesses) = fullAccesses m a ∧
      evs.length = fullSteps m a ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      f.cpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (f.cpu.reg 10#5).toNat = Status.OK ∧
      (∀ p, f.cpu.mem p = store64Mem m (addr a.out) (if isValidGenesisBool m a then 1#64 else 0#64) p) := by
  obtain ⟨⟨⟨v0, hv0, hImg0⟩, hAdm⟩, ⟨v, hv, hpv, hImg⟩⟩ := hAdm
  obtain ⟨htb, hentry, hag0Eq, hboardEq, hplEq, himEq, hexecEq⟩ := hImg
  have hag0 : StateAgrees e.canRead e.sail e.cpu := hag0Eq ▸ hAdm.view
  have ⟨hb0, hram⟩ : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hboardEq ▸ hAdm.board
  have hpl0 : CodePlaced a.preset e.base e.cpu.mem := hpv ▸ (hplEq ▸ hAdm.placed)
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hpv ▸ (himEq ▸ hAdm.imageRead)
  rw [hpv] at htb
  have hmem0 : ∀ p, e.cpu.mem p = m p := hAdm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hAdm.pc, hentry, BitVec.add_zero]
  have hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0 := hAdm.raEven
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    have h0 := hAdm.argRegs 0 (by simp [argsList, IsValidGenesisState.argsList])
    simpa [argsList, IsValidGenesisState.argsList, lp64dArgRegs] using h0
  have ha1 : e.cpu.reg 11#5 = addr a.config := by
    have h1 := hAdm.argRegs 1 (by simp [argsList, IsValidGenesisState.argsList])
    simpa [argsList, IsValidGenesisState.argsList, lp64dArgRegs] using h1
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    have h2 := hAdm.argRegs 2 (by simp [argsList, IsValidGenesisState.argsList])
    simpa [argsList, IsValidGenesisState.argsList, lp64dArgRegs] using h2
  have hst_al : a.state % 8 = 0 := hEnt.1
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  have hcfg_al : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  have hout_al : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.1
  have hcanR_st : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.canRead p 1 = true :=
    fun p hp => hAdm.readPerm p (Or.inl hp)
  have hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.canRead p 1 = true :=
    fun p hp => hAdm.readPerm p (Or.inr (Or.inl hp))
  have hcanR_cfg : ∀ p, Within a.config configSize p → e.canRead p 1 = true :=
    fun p hp => hAdm.readPerm p (Or.inr (Or.inr hp))
  have hwin_out : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_out (fun j hj => (hAdm.writePerm _ (within_out a hfit_out j hj)).1)
  have hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := by
    intro q hq hw
    exact hAdm.dataApart q hw (by change Within e.base.toNat e.textBytes q; rwa [htb])
  have hfit_gt : Fits (a.state + genesisTimeOffset) 8 := by
    unfold Fits at hfit_st ⊢; have := genesis_time_fits a.preset; omega
  have hfit_mgt : Fits (a.config + configMinGenesisTimeOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := min_genesis_time_fits; omega
  have hfit_ptr : Fits (a.state + validatorsOffset a.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := validators_offset_fits a.preset; omega
  have hfit_cnt : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := validators_count_offset_fits a.preset; omega
  have hfit_mcnt : Fits (a.config + configMinGenesisActiveValidatorCountOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := min_genesis_active_cnt_fits; omega
  have hcan_gt : canReadSpan e.canRead (addr (a.state + genesisTimeOffset)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hcanR_st _ (within_state_field a hfit_st _ (genesis_time_fits a.preset) j hj))
  have hcan_mgt : canReadSpan e.canRead (addr (a.config + configMinGenesisTimeOffset)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hcanR_cfg _ (within_config_field a hfit_cfg _ min_genesis_time_fits j hj))
  have hcan_ptr : canReadSpan e.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hcanR_st _ (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj))
  have hcan_cnt : canReadSpan e.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hcanR_st _ (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj))
  have hcan_mcnt : canReadSpan e.canRead (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 = true :=
    canReadSpan_of_all _ 8 (fun j hj => hcanR_cfg _ (within_config_field a hfit_cfg _ min_genesis_active_cnt_fits j hj))
  have hwin_gt : RAMWindow (addr (a.state + genesisTimeOffset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_gt (fun j hj => hcanR_st _ (within_state_field a hfit_st _ (genesis_time_fits a.preset) j hj))
  have hwin_mgt : RAMWindow (addr (a.config + configMinGenesisTimeOffset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_mgt (fun j hj => hcanR_cfg _ (within_config_field a hfit_cfg _ min_genesis_time_fits j hj))
  have hwin_ptr : RAMWindow (addr (a.state + validatorsOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_ptr (fun j hj => hcanR_st _ (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj))
  have hwin_cnt : RAMWindow (addr (a.state + validatorsCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_cnt (fun j hj => hcanR_st _ (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj))
  have hwin_mcnt : RAMWindow (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_mcnt (fun j hj => hcanR_cfg _ (within_config_field a hfit_cfg _ min_genesis_active_cnt_fits j hj))
  -- 0x00: ld t0(5), 8(a0(10))
  have ha_gt : e.cpu.reg 10#5 + (8#12 : BitVec 12).signExtend 64 = addr (a.state + genesisTimeOffset) := by
    rw [ha0, show (8#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 genesisTimeOffset by decide]
    exact addr_add_nat _ _ (by unfold Fits at hfit_gt; omega)
  have ha_gt_al : (e.cpu.reg 10#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_gt]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_gt; omega : a.state + genesisTimeOffset < 2 ^ 64)]
    unfold genesisTimeOffset; omega
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_i_ld_off a.preset e.sail e.cpu e.base 0x00 (by cases a.preset <;> decide)
      (by decide) 0x00853283#32 (cw_00 a.preset) (by cases a.preset <;> decide)
      8#12 10#5 5#5 (dec_ldGt e.sail hb0) hb0 hag0 hpl0 him hpc0
      (ha_gt ▸ hwin_gt) ha_gt_al (ha_gt ▸ hcan_gt)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu (iLd5 8#12 10#5 5#5) := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 4) 5#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5 + (8#12 : BitVec 12).signExtend 64)) := by
    rw [hs1]; exact cpuStep_ld e.cpu 8#12 10#5 5#5
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl0
  have hmem0_eq : e.cpu.mem = m := funext hmem0
  have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (genesisTime m a) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), ha_gt, hmem0_eq, read64Mem_eq_ofNat_u64At m _ hfit_gt]; rfl
  have hs1_a1 : s1.reg 11#5 = addr a.config := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha1]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  -- 0x04: ld t1(6), 0x3a0(a1(11))
  have ha_mgt : s1.reg 11#5 + (0x3a0#12 : BitVec 12).signExtend 64 = addr (a.config + configMinGenesisTimeOffset) := by
    rw [hs1_a1, show (0x3a0#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 configMinGenesisTimeOffset by decide]
    exact addr_add_nat _ _ (by unfold Fits at hfit_mgt; omega)
  have ha_mgt_al : (s1.reg 11#5 + (0x3a0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_mgt]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_mgt; omega : a.config + configMinGenesisTimeOffset < 2 ^ 64)]
    unfold configMinGenesisTimeOffset; omega
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_i_ld_off a.preset m1 s1 e.base 0x04 (by cases a.preset <;> decide)
      (by decide) 0x3a05b303#32 (cw_04 a.preset) (by cases a.preset <;> decide)
      0x3a0#12 11#5 6#5 (dec_ldMgt m1 hb1) hb1 hag1 hs1_pl him hs1_pc
      (ha_mgt ▸ hwin_mgt) ha_mgt_al (ha_mgt ▸ hcan_mgt)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iLd5 0x3a0#12 11#5 6#5) := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem (s1.reg 11#5 + (0x3a0#12 : BitVec 12).signExtend 64)) := by
    rw [hs2]; exact cpuStep_ld s1 0x3a0#12 11#5 6#5
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_t1 : s2.reg 6#5 = BitVec.ofNat 64 (minGenesisTime m a) := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), ha_mgt, hs1_mem, hmem0_eq, read64Mem_eq_ofNat_u64At m _ hfit_mgt]
    rfl
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  -- 0x08: c.li t2(7), 0
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_c_li a.preset m2 s2 e.base 0x08 (by cases a.preset <;> decide)
      (by decide) (fun _ => by cases a.preset <;> decide)
      0x4381#16 (ch_08 a.preset) (by decide) 0#6 7#5 (dec_cli7 m2 hb2) hb2 hag2 hs2_pl him hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iCli 0#6 7#5) := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 7#5 0#64 := by
    rw [hs3]; exact cpuStep_cli s2 0#6 7#5
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
    rw [hs3_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
  have hreg3_kept : ∀ r : Reg, r ≠ 0#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s3.reg r = e.cpu.reg r := by
    intro r h0 h5 h6 h7
    rw [hs3_cpu, cpuPut_reg_ne _ h0 h7, cpuAdvance_reg,
      hs2_cpu, cpuPut_reg_ne _ h0 h6, cpuAdvance_reg,
      hs1_cpu, cpuPut_reg_ne _ h0 h5, cpuAdvance_reg]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := hreg3_kept 1#5 (by decide) (by decide) (by decide) (by decide)
  have hs3_a0 : s3.reg 10#5 = addr a.state := (hreg3_kept 10#5 (by decide) (by decide) (by decide) (by decide)).trans ha0
  have hs3_a1 : s3.reg 11#5 = addr a.config := (hreg3_kept 11#5 (by decide) (by decide) (by decide) (by decide)).trans ha1
  have hs3_a2 : s3.reg 12#5 = addr a.out := (hreg3_kept 12#5 (by decide) (by decide) (by decide) (by decide)).trans ha2
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (genesisTime m a) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
      hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_t0]
  have hs3_t1 : s3.reg 6#5 = BitVec.ofNat 64 (minGenesisTime m a) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_t1]
  have hs3_t2 : s3.reg 7#5 = 0#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 :=
    (hreg3_kept 2#5 (by decide) (by decide) (by decide) (by decide))
  have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    exact hreg3_kept _ hne.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
  have hs3_mem : ∀ p, s3.mem p = m p := fun p => by rw [hs3_mem, hs2_mem, hs1_mem]; exact hmem0 p
  have hgt_lt : genesisTime m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hmgt_lt : minGenesisTime m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hlt_iff : ((s3.reg 5#5).toNat < (s3.reg 6#5).toNat) ↔ genesisTime m a < minGenesisTime m a := by
    rw [hs3_t0, hs3_t1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hgt_lt, Nat.mod_eq_of_lt hmgt_lt]
  -- 0x0a: bltu t0, t1, fail (preset-dependent branch imm)
  have hpre : ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      (evs.flatMap Event.accesses) = fullAccesses m a ∧
      evs.length = fullSteps m a ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (sf.reg 10#5).toNat = Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out) (if isValidGenesisBool m a then 1#64 else 0#64) p) := by
    cases hp : a.preset
    · -- Mainnet
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_bltu .mainnet m3 s3 e.base 0x0a (by decide) (by decide)
          0x0462e763#32 mw_0a (by decide) 0x004e#13 (by decide) (dec_bltuMain m3 hb3)
          hb3 hag3 (hp ▸ hs3_pl) (hp ▸ him) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iBltu 0x004e#13) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      by_cases hlt_gt : genesisTime m a < minGenesisTime m a
      · have hlt_t : (s3.reg 5#5).toNat < (s3.reg 6#5).toNat := hlt_iff.mpr hlt_gt
        have hs4_cpu : s4 = { s3 with pc := s3.pc + (0x004e#13 : BitVec 13).signExtend 64 } := by
          rw [hs4]; simp [cpuStep, hlt_t]
        have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
          rw [hs4_cpu, hs3_pc, hp, show (0x004e#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 0x4e by decide,
            BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
        have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]
        have hres_f : isValidGenesisBool m a = false := by
          rw [isValidGenesisBool_eq]; exact decide_eq_false (fun h => by omega)
        obtain ⟨mf, sf, evs_tl, hwalk_tl, hacc_tl, hlen_tl, hcalls_tl, hsp_tl, hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
          eval_tail e m a hEnt hra_mod him hwin_out hApart m4 s4 false
            hb4 hag4 (hs4_mem ▸ hs3_pl) hs4_pc
            (by rw [hs4_cpu]; exact hs3_ra) (by rw [hs4_cpu]; exact hs3_t2) (by rw [hs4_cpu]; exact hs3_a2)
            (fun r hr => by rw [hs4_cpu]; exact hs3_pres r hr)
        have hwalk : SailWalk e.canRead e.sail e.cpu mf sf
            (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iLd5 8#12 10#5 5#5), none⟩ ::
             ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd5 0x3a0#12 11#5 6#5), none⟩ ::
             ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCli 0#6 7#5), none⟩ ::
             ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iBltu 0x004e#13), none⟩ :: evs_tl) :=
          sailWalk_cons_nc rfl hstep1 hs1 hag1
            (sailWalk_cons_nc rfl hstep2 hs2 hag2
              (sailWalk_cons_nc rfl hstep3 hs3 hag3
                (sailWalk_cons_nc rfl hstep4 hs4 hag4 hwalk_tl)))
        refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, fun p => ?_⟩
        · simp only [flatMap_accesses_cons, dataAccessesAt_ld, dataAccessesAt_cli, dataAccessesAt_bltu,
            ha_gt, ha_mgt, hacc_tl, fullAccesses, hlt_gt, ite_true, List.nil_append, List.cons_append]
        · simp only [List.length_cons, fullSteps, hlt_gt, ite_true, hlen_tl]
        · simp only [calls_cons_none, hcalls_tl]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev
          · rfl
          · exact hs1_sp
          · exact hs2_sp
          · exact hs3_sp
          · exact hsp_tl ev hev
        · rw [hsf_mem p, hs4_mem, hres_f, funext hs3_mem]
      · have hlt_f : ¬((s3.reg 5#5).toNat < (s3.reg 6#5).toNat) := fun h => hlt_gt (hlt_iff.mp h)
        have hs4_cpu : s4 = cpuAdvance s3 4 := by
          rw [hs4]; simp [cpuStep, hlt_f, cpuAdvance]
        have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
          rw [hs4_cpu]; simp only [cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
        have hs4_pl : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ (hp ▸ hs3_pl)
        have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_cpu]; exact hs3_sp
        -- 0x0e: lui a7(17), 0x80
        obtain ⟨m5, hstep5, hb5, hag5⟩ :=
          step_lui .mainnet m4 s4 e.base 0x0e (by decide) (by decide)
            0x000808b7#32 mw_0e (by decide) 0x00080#20 17#5 (dec_lui80 m4 hb4)
            hb4 hag4 hs4_pl (hp ▸ him) hs4_pc
        obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLui80 := ⟨_, rfl⟩
        rw [← hs5] at hag5
        have hs5_cpu : s5 = cpuPut (cpuAdvance s4 4) 17#5 0x80000#64 := by rw [hs5]; exact cpuStep_lui80 s4
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by
          rw [hs5_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
        have hs5_pl : CodePlaced .mainnet e.base s5.mem := hs5_mem ▸ hs4_pl
        have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
        -- 0x12: addi a7(17), a7(17), 0x130
        obtain ⟨m6, hstep6, hb6, hag6⟩ :=
          step_i_addi .mainnet m5 s5 e.base 0x12 (by decide) (by decide)
            0x13088893#32 mw_12 (by decide) 0x130#12 17#5 17#5 (dec_addi130 m5 hb5)
            hb5 hag5 hs5_pl (hp ▸ him) hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iAddi 0x130#12 17#5 17#5) := ⟨_, rfl⟩
        rw [← hs6] at hag6
        have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 17#5 (s5.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by
          rw [hs6]; exact cpuStep_addi s5 0x130#12 17#5 17#5
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x16 := by
          rw [hs6_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
        have hs6_pl : CodePlaced .mainnet e.base s6.mem := hs6_mem ▸ hs5_pl
        have hs6_17 : s6.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
          rw [hs6_cpu, cpuPut_reg_eq _ (by decide), show s5.reg 17#5 = 0x80000#64 by rw [hs5_cpu, cpuPut_reg_eq _ (by decide)]]
          decide
        have hs6_10 : s6.reg 10#5 = addr a.state := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_cpu, cpuAdvance_reg, hs3_a0]
        have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_sp]
        -- 0x16: c.add a7(17), a0(10)
        obtain ⟨m7, hstep7, hb7, hag7⟩ :=
          step_c_add .mainnet m6 s6 e.base 0x16 (by decide) (by decide) (fun h => by simp at h)
            0x98aa#16 mh_16 (by decide) 17#5 10#5 (dec_cadd17 m6 hb6) hb6 hag6 hs6_pl (hp ▸ him) hs6_pc
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iCadd 17#5 10#5) := ⟨_, rfl⟩
        rw [← hs7] at hag7
        have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 17#5 (s6.reg 17#5 + s6.reg 10#5) := by
          rw [hs7]; exact cpuStep_cadd s6 17#5 10#5
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by
          rw [hs7_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
        have hs7_pl : CodePlaced .mainnet e.base s7.mem := hs7_mem ▸ hs6_pl
        have hs7_17 : s7.reg 17#5 = addr (a.state + validatorsCountOffset .mainnet) := by
          rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_17, hs6_10]; unfold addr; rw [← BitVec.ofNat_add, Nat.add_comm]
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_sp]
        -- 0x18: ld t4(29), 0(a7(17))
        have ha_cnt : s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset .mainnet) := by
          rw [hs7_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 by rfl, BitVec.add_zero]
        have ha_cnt_al : (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [ha_cnt]
          have hlt : a.state + validatorsCountOffset .mainnet < 2 ^ 64 := by
            unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega
          have hto : (addr (a.state + validatorsCountOffset .mainnet)).toNat = a.state + validatorsCountOffset .mainnet := by
            simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rw [hto, show validatorsCountOffset .mainnet = 0x80130 by decide]; omega
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_i_ld_off .mainnet m7 s7 e.base 0x18 (by decide) (by decide)
            0x0008be83#32 mw_18 (by decide) 0#12 17#5 29#5 (dec_ld29 m7 hb7) hb7 hag7 hs7_pl (hp ▸ him) hs7_pc
            (ha_cnt ▸ hp ▸ hwin_cnt) ha_cnt_al (ha_cnt ▸ hp ▸ hcan_cnt)
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iLd5 0#12 17#5 29#5) := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 29#5 (read64Mem s7.mem (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
          rw [hs8]; exact cpuStep_ld s7 0#12 17#5 29#5
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1c := by
          rw [hs8_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
        have hs8_pl : CodePlaced .mainnet e.base s8.mem := hs8_mem ▸ hs7_pl
        have hs8_29 : s8.reg 29#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          have hmem7_eq : s7.mem = m := funext (fun q => by rw [hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem q)
          have hfit_cnt' : Fits (a.state + validatorsCountOffset .mainnet) 8 := hp ▸ hfit_cnt
          rw [hs8_cpu, cpuPut_reg_eq _ (by decide), ha_cnt, hmem7_eq, read64Mem_eq_ofNat_u64At m _ hfit_cnt']
          unfold validatorsCount validatorsCountAt; rw [hp]
        have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]
        -- 0x1c: lui a7(17), 0x80
        obtain ⟨m9, hstep9, hb9, hag9⟩ :=
          step_lui .mainnet m8 s8 e.base 0x1c (by decide) (by decide)
            0x000808b7#32 mw_1c (by decide) 0x00080#20 17#5 (dec_lui80 m8 hb8)
            hb8 hag8 hs8_pl (hp ▸ him) hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLui80 := ⟨_, rfl⟩
        rw [← hs9] at hag9
        have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 17#5 0x80000#64 := by rw [hs9]; exact cpuStep_lui80 s8
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x20 := by
          rw [hs9_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
        have hs9_pl : CodePlaced .mainnet e.base s9.mem := hs9_mem ▸ hs8_pl
        have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_sp]
        -- 0x20: addi a7(17), a7(17), 0x128
        obtain ⟨m10, hstep10, hb10, hag10⟩ :=
          step_i_addi .mainnet m9 s9 e.base 0x20 (by decide) (by decide)
            0x12888893#32 mw_20 (by decide) 0x128#12 17#5 17#5 (dec_addi128 m9 hb9)
            hb9 hag9 hs9_pl (hp ▸ him) hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 (iAddi 0x128#12 17#5 17#5) := ⟨_, rfl⟩
        rw [← hs10] at hag10
        have hs10_cpu : s10 = cpuPut (cpuAdvance s9 4) 17#5 (s9.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by
          rw [hs10]; exact cpuStep_addi s9 0x128#12 17#5 17#5
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x24 := by
          rw [hs10_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
        have hs10_pl : CodePlaced .mainnet e.base s10.mem := hs10_mem ▸ hs9_pl
        have hs10_17 : s10.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
          rw [hs10_cpu, cpuPut_reg_eq _ (by decide), show s9.reg 17#5 = 0x80000#64 by rw [hs9_cpu, cpuPut_reg_eq _ (by decide)]]
          decide
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_10]
        have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_sp]
        -- 0x24: c.add a7(17), a0(10)
        obtain ⟨m11, hstep11, hb11, hag11⟩ :=
          step_c_add .mainnet m10 s10 e.base 0x24 (by decide) (by decide) (fun _ => by decide)
            0x98aa#16 mh_24 (by decide) 17#5 10#5 (dec_cadd17 m10 hb10) hb10 hag10 hs10_pl (hp ▸ him) hs10_pc
        obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 (iCadd 17#5 10#5) := ⟨_, rfl⟩
        rw [← hs11] at hag11
        have hs11_cpu : s11 = cpuPut (cpuAdvance s10 2) 17#5 (s10.reg 17#5 + s10.reg 10#5) := by
          rw [hs11]; exact cpuStep_cadd s10 17#5 10#5
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x26 := by
          rw [hs11_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu]; rfl
        have hs11_pl : CodePlaced .mainnet e.base s11.mem := hs11_mem ▸ hs10_pl
        have hs11_17 : s11.reg 17#5 = addr (a.state + validatorsOffset .mainnet) := by
          rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hs10_17, hs10_10]; unfold addr; rw [← BitVec.ofNat_add, Nat.add_comm]
        have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_sp]
        -- 0x26: ld t3(28), 0(a7(17))
        have ha_ptr : s11.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset .mainnet) := by
          rw [hs11_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 by rfl, BitVec.add_zero]
        have ha_ptr_al : (s11.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [ha_ptr]
          have hlt : a.state + validatorsOffset .mainnet < 2 ^ 64 := by
            unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega
          have hto : (addr (a.state + validatorsOffset .mainnet)).toNat = a.state + validatorsOffset .mainnet := by
            simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rw [hto, show validatorsOffset .mainnet = 0x80128 by decide]; omega
        obtain ⟨m12, hstep12, hb12, hag12⟩ :=
          step_i_ld_off .mainnet m11 s11 e.base 0x26 (by decide) (by decide)
            0x0008be03#32 mw_26 (by decide) 0#12 17#5 28#5 (dec_ld28 m11 hb11) hb11 hag11 hs11_pl (hp ▸ him) hs11_pc
            (ha_ptr ▸ hp ▸ hwin_ptr) ha_ptr_al (ha_ptr ▸ hp ▸ hcan_ptr)
        obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 (iLd5 0#12 17#5 28#5) := ⟨_, rfl⟩
        rw [← hs12] at hag12
        have hs12_cpu : s12 = cpuPut (cpuAdvance s11 4) 28#5 (read64Mem s11.mem (s11.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
          rw [hs12]; exact cpuStep_ld s11 0#12 17#5 28#5
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x2a := by
          rw [hs12_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu]; rfl
        have hs12_pl : CodePlaced .mainnet e.base s12.mem := hs12_mem ▸ hs11_pl
        have hs12_28 : s12.reg 28#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
          have hmem11_eq : s11.mem = m := funext (fun q => by
            rw [hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem q)
          have hfit_ptr' : Fits (a.state + validatorsOffset .mainnet) 8 := hp ▸ hfit_ptr
          rw [hs12_cpu, cpuPut_reg_eq _ (by decide), ha_ptr, hmem11_eq, read64Mem_eq_ofNat_u64At m _ hfit_ptr']
          unfold validatorsPartOffset validatorsPartOffsetAt; rw [hp]
        have hs12_10 : s12.reg 10#5 = addr a.state := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_10]
        have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_sp]
        -- 0x2a: c.add t3(28), a0(10)
        obtain ⟨m13, hstep13, hb13, hag13⟩ :=
          step_c_add .mainnet m12 s12 e.base 0x2a (by decide) (by decide) (fun h => by simp at h)
            0x9e2a#16 mh_2a (by decide) 28#5 10#5 (dec_cadd28 m12 hb12) hb12 hag12 hs12_pl (hp ▸ him) hs12_pc
        obtain ⟨s13, hs13⟩ : ∃ s13, s13 = cpuStep s12 (iCadd 28#5 10#5) := ⟨_, rfl⟩
        rw [← hs13] at hag13
        have hs13_cpu : s13 = cpuPut (cpuAdvance s12 2) 28#5 (s12.reg 28#5 + s12.reg 10#5) := by
          rw [hs13]; exact cpuStep_cadd s12 28#5 10#5
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x2c := by
          rw [hs13_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs13_mem : s13.mem = s12.mem := by rw [hs13_cpu]; rfl
        have hs13_pl : CodePlaced .mainnet e.base s13.mem := hs13_mem ▸ hs12_pl
        have hs13_28 : s13.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs13_cpu, cpuPut_reg_eq _ (by decide), hs12_28, hs12_10]
          unfold addr; rw [← BitVec.ofNat_add]; simp [Nat.add_comm]
        have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs13_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_sp]
        -- 0x2c: c.li t5(30), 0
        obtain ⟨m14, hstep14, hb14, hag14⟩ :=
          step_c_li .mainnet m13 s13 e.base 0x2c (by decide) (by decide) (fun _ => by decide)
            0x4f01#16 mh_2c (by decide) 0#6 30#5 (dec_cli30 m13 hb13) hb13 hag13 hs13_pl (hp ▸ him) hs13_pc
        obtain ⟨s14, hs14⟩ : ∃ s14, s14 = cpuStep s13 (iCli 0#6 30#5) := ⟨_, rfl⟩
        rw [← hs14] at hag14
        have hs14_cpu : s14 = cpuPut (cpuAdvance s13 2) 30#5 0#64 := by
          rw [hs14]; exact cpuStep_cli s13 0#6 30#5
        have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
          rw [hs14_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,
              hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hp, loopOff]
        have hs14_mem : s14.mem = s13.mem := by rw [hs14_cpu]; rfl
        have hs14_pl : CodePlaced a.preset e.base s14.mem := by rw [hp, hs14_mem]; exact hs13_pl
        have hreg14_kept : ∀ r : Reg, r ≠ 0#5 → r ≠ 17#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 →
            s14.reg r = s3.reg r := by
          intro r h0 h17 h28 h29 h30
          rw [hs14_cpu, cpuPut_reg_ne _ h0 h30, cpuAdvance_reg,
            hs13_cpu, cpuPut_reg_ne _ h0 h28, cpuAdvance_reg,
            hs12_cpu, cpuPut_reg_ne _ h0 h28, cpuAdvance_reg,
            hs11_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs10_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs9_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs8_cpu, cpuPut_reg_ne _ h0 h29, cpuAdvance_reg,
            hs7_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs6_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs5_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs4_cpu]
          rfl
        have hs14_mem : ∀ p, s14.mem p = m p := fun p => by
          rw [hs14_mem, hs13_mem, hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem,
            hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem p
        have hs14_29 : s14.reg 29#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs14_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs13_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_29]
        have hs14_28 : s14.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs14_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs13_28]
        have hs14_30 : s14.reg 30#5 = 0#64 := by rw [hs14_cpu, cpuPut_reg_eq _ (by decide)]
        have hvcnt_bound : 0 + validatorsCount m a < 2 ^ 64 := by
          unfold Fits at hfit_part; unfold validatorMemBytes at hfit_part; omega
        obtain ⟨mf, sf, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hsp_lp, hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
          loop_eval e m a hEnt hra_mod him hram hcanR_part hwin_mcnt hcan_mcnt hwin_out hApart
            (validatorsCount m a) 0 0 m14 s14 (Nat.zero_add _) hvcnt_bound (Nat.le_of_eq (Nat.zero_add _))
            hb14 hag14 hs14_pl hs14_mem hs14_pc
            ((hreg14_kept 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3_ra)
            ((hreg14_kept 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3_a1)
            ((hreg14_kept 12#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3_a2)
            hs14_28 hs14_29 hs14_30
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              exact (hreg14_kept _ hne.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.1
                hne.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2).trans (hs3_pres r hr))
        have hres_eq : decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a 0 (validatorsCount m a) 0) =
            isValidGenesisBool m a := by
          rw [isValidGenesisBool_eq]; have hge : minGenesisTime m a ≤ genesisTime m a := by omega
          simp [hge, countActive]
        have hwalk : SailWalk e.canRead e.sail e.cpu mf sf
            (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iLd5 8#12 10#5 5#5), none⟩ ::
             ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd5 0x3a0#12 11#5 6#5), none⟩ ::
             ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCli 0#6 7#5), none⟩ ::
             ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iBltu 0x004e#13), none⟩ ::
             ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLui80, none⟩ ::
             ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iAddi 0x130#12 17#5 17#5), none⟩ ::
             ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iCadd 17#5 10#5), none⟩ ::
             ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iLd5 0#12 17#5 29#5), none⟩ ::
             ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLui80, none⟩ ::
             ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iAddi 0x128#12 17#5 17#5), none⟩ ::
             ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iCadd 17#5 10#5), none⟩ ::
             ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLd5 0#12 17#5 28#5), none⟩ ::
             ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (iCadd 28#5 10#5), none⟩ ::
             ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 (iCli 0#6 30#5), none⟩ :: evs_lp) :=
          sailWalk_cons_nc rfl hstep1 hs1 hag1
            (sailWalk_cons_nc rfl hstep2 hs2 hag2
              (sailWalk_cons_nc rfl hstep3 hs3 hag3
                (sailWalk_cons_nc rfl hstep4 hs4 hag4
                  (sailWalk_cons_nc rfl hstep5 hs5 hag5
                    (sailWalk_cons_nc rfl hstep6 hs6 hag6
                      (sailWalk_cons_nc rfl hstep7 hs7 hag7
                        (sailWalk_cons_nc rfl hstep8 hs8 hag8
                          (sailWalk_cons_nc rfl hstep9 hs9 hag9
                            (sailWalk_cons_nc rfl hstep10 hs10 hag10
                              (sailWalk_cons_nc rfl hstep11 hs11 hag11
                                (sailWalk_cons_nc rfl hstep12 hs12 hag12
                                  (sailWalk_cons_nc rfl hstep13 hs13 hag13
                                    (sailWalk_cons_nc rfl hstep14 hs14 hag14 hwalk_lp)))))))))))))
        refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, ?_⟩
        · simp only [flatMap_accesses_cons, dataAccessesAt_ld, dataAccessesAt_cli, dataAccessesAt_bltu,
            dataAccessesAt_lui80, dataAccessesAt_addi, dataAccessesAt_cadd,
            ha_gt, ha_mgt, ha_cnt, ha_ptr, hacc_lp, fullAccesses, hlt_gt, hp, ite_false,
            List.nil_append, List.cons_append]
        · simp only [List.length_cons, fullSteps, hlt_gt, ite_false, hlen_lp]; omega
        · simp only [calls_cons_none, hcalls_lp]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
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
          · exact hs13_sp
          · exact hsp_lp ev hev
        · rw [← hres_eq]; exact hsf_mem
    · -- Minimal
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_bltu .minimal m3 s3 e.base 0x0a (by decide) (by decide)
          0x0462e563#32 nw_0a (by decide) 0x004a#13 (by decide) (dec_bltuMin m3 hb3)
          hb3 hag3 (hp ▸ hs3_pl) (hp ▸ him) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iBltu 0x004a#13) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      by_cases hlt_gt : genesisTime m a < minGenesisTime m a
      · have hlt_t : (s3.reg 5#5).toNat < (s3.reg 6#5).toNat := hlt_iff.mpr hlt_gt
        have hs4_cpu : s4 = { s3 with pc := s3.pc + (0x004a#13 : BitVec 13).signExtend 64 } := by
          rw [hs4]; simp [cpuStep, hlt_t]
        have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
          rw [hs4_cpu, hs3_pc, hp, show (0x004a#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 0x4a by decide,
            BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
        have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]
        have hres_f : isValidGenesisBool m a = false := by
          rw [isValidGenesisBool_eq]; exact decide_eq_false (fun h => by omega)
        obtain ⟨mf, sf, evs_tl, hwalk_tl, hacc_tl, hlen_tl, hcalls_tl, hsp_tl, hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
          eval_tail e m a hEnt hra_mod him hwin_out hApart m4 s4 false
            hb4 hag4 (hs4_mem ▸ hs3_pl) hs4_pc
            (by rw [hs4_cpu]; exact hs3_ra) (by rw [hs4_cpu]; exact hs3_t2) (by rw [hs4_cpu]; exact hs3_a2)
            (fun r hr => by rw [hs4_cpu]; exact hs3_pres r hr)
        have hwalk : SailWalk e.canRead e.sail e.cpu mf sf
            (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iLd5 8#12 10#5 5#5), none⟩ ::
             ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd5 0x3a0#12 11#5 6#5), none⟩ ::
             ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCli 0#6 7#5), none⟩ ::
             ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iBltu 0x004a#13), none⟩ :: evs_tl) :=
          sailWalk_cons_nc rfl hstep1 hs1 hag1
            (sailWalk_cons_nc rfl hstep2 hs2 hag2
              (sailWalk_cons_nc rfl hstep3 hs3 hag3
                (sailWalk_cons_nc rfl hstep4 hs4 hag4 hwalk_tl)))
        refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, fun p => ?_⟩
        · simp only [flatMap_accesses_cons, dataAccessesAt_ld, dataAccessesAt_cli, dataAccessesAt_bltu,
            ha_gt, ha_mgt, hacc_tl, fullAccesses, hlt_gt, ite_true, List.nil_append, List.cons_append]
        · simp only [List.length_cons, fullSteps, hlt_gt, ite_true, hlen_tl]
        · simp only [calls_cons_none, hcalls_tl]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev
          · rfl
          · exact hs1_sp
          · exact hs2_sp
          · exact hs3_sp
          · exact hsp_tl ev hev
        · rw [hsf_mem p, hs4_mem, hres_f, funext hs3_mem]
      · have hlt_f : ¬((s3.reg 5#5).toNat < (s3.reg 6#5).toNat) := fun h => hlt_gt (hlt_iff.mp h)
        have hs4_cpu : s4 = cpuAdvance s3 4 := by
          rw [hs4]; simp [cpuStep, hlt_f, cpuAdvance]
        have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
          rw [hs4_cpu]; simp only [cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
        have hs4_pl : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ (hp ▸ hs3_pl)
        have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_cpu]; exact hs3_sp
        -- 0x0e: c.lui a7(17), 1
        obtain ⟨m5, hstep5, hb5, hag5⟩ :=
          step_clui1 .minimal m4 s4 e.base 0x0e (by decide) (by decide) (fun h => by simp at h)
            nh_0e hb4 hag4 hs4_pl (hp ▸ him) hs4_pc
        obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iClui1 := ⟨_, rfl⟩
        rw [← hs5] at hag5
        have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 0x1000#64 := by rw [hs5]; exact cpuStep_clui1 s4
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
          rw [hs5_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
        have hs5_pl : CodePlaced .minimal e.base s5.mem := hs5_mem ▸ hs4_pl
        have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
        -- 0x10: addi a7(17), a7(17), 0x130
        obtain ⟨m6, hstep6, hb6, hag6⟩ :=
          step_i_addi .minimal m5 s5 e.base 0x10 (by decide) (by decide)
            0x13088893#32 nw_10 (by decide) 0x130#12 17#5 17#5 (dec_addi130 m5 hb5)
            hb5 hag5 hs5_pl (hp ▸ him) hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iAddi 0x130#12 17#5 17#5) := ⟨_, rfl⟩
        rw [← hs6] at hag6
        have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 17#5 (s5.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by
          rw [hs6]; exact cpuStep_addi s5 0x130#12 17#5 17#5
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by
          rw [hs6_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
        have hs6_pl : CodePlaced .minimal e.base s6.mem := hs6_mem ▸ hs5_pl
        have hs6_17 : s6.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .minimal) := by
          rw [hs6_cpu, cpuPut_reg_eq _ (by decide), show s5.reg 17#5 = 0x1000#64 by rw [hs5_cpu, cpuPut_reg_eq _ (by decide)]]
          decide
        have hs6_10 : s6.reg 10#5 = addr a.state := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_cpu, cpuAdvance_reg, hs3_a0]
        have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_sp]
        -- 0x14: c.add a7(17), a0(10)
        obtain ⟨m7, hstep7, hb7, hag7⟩ :=
          step_c_add .minimal m6 s6 e.base 0x14 (by decide) (by decide) (fun _ => by decide)
            0x98aa#16 nh_14 (by decide) 17#5 10#5 (dec_cadd17 m6 hb6) hb6 hag6 hs6_pl (hp ▸ him) hs6_pc
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iCadd 17#5 10#5) := ⟨_, rfl⟩
        rw [← hs7] at hag7
        have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 17#5 (s6.reg 17#5 + s6.reg 10#5) := by
          rw [hs7]; exact cpuStep_cadd s6 17#5 10#5
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x16 := by
          rw [hs7_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
        have hs7_pl : CodePlaced .minimal e.base s7.mem := hs7_mem ▸ hs6_pl
        have hs7_17 : s7.reg 17#5 = addr (a.state + validatorsCountOffset .minimal) := by
          rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_17, hs6_10]; unfold addr; rw [← BitVec.ofNat_add, Nat.add_comm]
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_sp]
        -- 0x16: ld t4(29), 0(a7(17))
        have ha_cnt : s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset .minimal) := by
          rw [hs7_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 by rfl, BitVec.add_zero]
        have ha_cnt_al : (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [ha_cnt]
          have hlt : a.state + validatorsCountOffset .minimal < 2 ^ 64 := by
            unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega
          have hto : (addr (a.state + validatorsCountOffset .minimal)).toNat = a.state + validatorsCountOffset .minimal := by
            simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rw [hto, show validatorsCountOffset .minimal = 0x1130 by decide]; omega
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_i_ld_off .minimal m7 s7 e.base 0x16 (by decide) (by decide)
            0x0008be83#32 nw_16 (by decide) 0#12 17#5 29#5 (dec_ld29 m7 hb7) hb7 hag7 hs7_pl (hp ▸ him) hs7_pc
            (ha_cnt ▸ hp ▸ hwin_cnt) ha_cnt_al (ha_cnt ▸ hp ▸ hcan_cnt)
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iLd5 0#12 17#5 29#5) := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 29#5 (read64Mem s7.mem (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
          rw [hs8]; exact cpuStep_ld s7 0#12 17#5 29#5
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
          rw [hs8_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
        have hs8_pl : CodePlaced .minimal e.base s8.mem := hs8_mem ▸ hs7_pl
        have hs8_29 : s8.reg 29#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          have hmem7_eq : s7.mem = m := funext (fun q => by rw [hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem q)
          have hfit_cnt' : Fits (a.state + validatorsCountOffset .minimal) 8 := hp ▸ hfit_cnt
          rw [hs8_cpu, cpuPut_reg_eq _ (by decide), ha_cnt, hmem7_eq, read64Mem_eq_ofNat_u64At m _ hfit_cnt']
          unfold validatorsCount validatorsCountAt; rw [hp]
        have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]
        -- 0x1a: c.lui a7(17), 1
        obtain ⟨m9, hstep9, hb9, hag9⟩ :=
          step_clui1 .minimal m8 s8 e.base 0x1a (by decide) (by decide) (fun h => by simp at h)
            nh_1a hb8 hag8 hs8_pl (hp ▸ him) hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iClui1 := ⟨_, rfl⟩
        rw [← hs9] at hag9
        have hs9_cpu : s9 = cpuPut (cpuAdvance s8 2) 17#5 0x1000#64 := by rw [hs9]; exact cpuStep_clui1 s8
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1c := by
          rw [hs9_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
        have hs9_pl : CodePlaced .minimal e.base s9.mem := hs9_mem ▸ hs8_pl
        have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_sp]
        -- 0x1c: addi a7(17), a7(17), 0x128
        obtain ⟨m10, hstep10, hb10, hag10⟩ :=
          step_i_addi .minimal m9 s9 e.base 0x1c (by decide) (by decide)
            0x12888893#32 nw_1c (by decide) 0x128#12 17#5 17#5 (dec_addi128 m9 hb9)
            hb9 hag9 hs9_pl (hp ▸ him) hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 (iAddi 0x128#12 17#5 17#5) := ⟨_, rfl⟩
        rw [← hs10] at hag10
        have hs10_cpu : s10 = cpuPut (cpuAdvance s9 4) 17#5 (s9.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by
          rw [hs10]; exact cpuStep_addi s9 0x128#12 17#5 17#5
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by
          rw [hs10_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
        have hs10_pl : CodePlaced .minimal e.base s10.mem := hs10_mem ▸ hs9_pl
        have hs10_17 : s10.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .minimal) := by
          rw [hs10_cpu, cpuPut_reg_eq _ (by decide), show s9.reg 17#5 = 0x1000#64 by rw [hs9_cpu, cpuPut_reg_eq _ (by decide)]]
          decide
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_10]
        have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_sp]
        -- 0x20: c.add a7(17), a0(10)
        obtain ⟨m11, hstep11, hb11, hag11⟩ :=
          step_c_add .minimal m10 s10 e.base 0x20 (by decide) (by decide) (fun _ => by decide)
            0x98aa#16 nh_20 (by decide) 17#5 10#5 (dec_cadd17 m10 hb10) hb10 hag10 hs10_pl (hp ▸ him) hs10_pc
        obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 (iCadd 17#5 10#5) := ⟨_, rfl⟩
        rw [← hs11] at hag11
        have hs11_cpu : s11 = cpuPut (cpuAdvance s10 2) 17#5 (s10.reg 17#5 + s10.reg 10#5) := by
          rw [hs11]; exact cpuStep_cadd s10 17#5 10#5
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x22 := by
          rw [hs11_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu]; rfl
        have hs11_pl : CodePlaced .minimal e.base s11.mem := hs11_mem ▸ hs10_pl
        have hs11_17 : s11.reg 17#5 = addr (a.state + validatorsOffset .minimal) := by
          rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hs10_17, hs10_10]; unfold addr; rw [← BitVec.ofNat_add, Nat.add_comm]
        have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_sp]
        -- 0x22: ld t3(28), 0(a7(17))
        have ha_ptr : s11.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset .minimal) := by
          rw [hs11_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 by rfl, BitVec.add_zero]
        have ha_ptr_al : (s11.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [ha_ptr]
          have hlt : a.state + validatorsOffset .minimal < 2 ^ 64 := by
            unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega
          have hto : (addr (a.state + validatorsOffset .minimal)).toNat = a.state + validatorsOffset .minimal := by
            simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rw [hto, show validatorsOffset .minimal = 0x1128 by decide]; omega
        obtain ⟨m12, hstep12, hb12, hag12⟩ :=
          step_i_ld_off .minimal m11 s11 e.base 0x22 (by decide) (by decide)
            0x0008be03#32 nw_22 (by decide) 0#12 17#5 28#5 (dec_ld28 m11 hb11) hb11 hag11 hs11_pl (hp ▸ him) hs11_pc
            (ha_ptr ▸ hp ▸ hwin_ptr) ha_ptr_al (ha_ptr ▸ hp ▸ hcan_ptr)
        obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 (iLd5 0#12 17#5 28#5) := ⟨_, rfl⟩
        rw [← hs12] at hag12
        have hs12_cpu : s12 = cpuPut (cpuAdvance s11 4) 28#5 (read64Mem s11.mem (s11.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
          rw [hs12]; exact cpuStep_ld s11 0#12 17#5 28#5
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x26 := by
          rw [hs12_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu]; rfl
        have hs12_pl : CodePlaced .minimal e.base s12.mem := hs12_mem ▸ hs11_pl
        have hs12_28 : s12.reg 28#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
          have hmem11_eq : s11.mem = m := funext (fun q => by
            rw [hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem q)
          have hfit_ptr' : Fits (a.state + validatorsOffset .minimal) 8 := hp ▸ hfit_ptr
          rw [hs12_cpu, cpuPut_reg_eq _ (by decide), ha_ptr, hmem11_eq, read64Mem_eq_ofNat_u64At m _ hfit_ptr']
          unfold validatorsPartOffset validatorsPartOffsetAt; rw [hp]
        have hs12_10 : s12.reg 10#5 = addr a.state := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_10]
        have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_sp]
        -- 0x26: c.add t3(28), a0(10)
        obtain ⟨m13, hstep13, hb13, hag13⟩ :=
          step_c_add .minimal m12 s12 e.base 0x26 (by decide) (by decide) (fun h => by simp at h)
            0x9e2a#16 nh_26 (by decide) 28#5 10#5 (dec_cadd28 m12 hb12) hb12 hag12 hs12_pl (hp ▸ him) hs12_pc
        obtain ⟨s13, hs13⟩ : ∃ s13, s13 = cpuStep s12 (iCadd 28#5 10#5) := ⟨_, rfl⟩
        rw [← hs13] at hag13
        have hs13_cpu : s13 = cpuPut (cpuAdvance s12 2) 28#5 (s12.reg 28#5 + s12.reg 10#5) := by
          rw [hs13]; exact cpuStep_cadd s12 28#5 10#5
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x28 := by
          rw [hs13_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,   hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs13_mem : s13.mem = s12.mem := by rw [hs13_cpu]; rfl
        have hs13_pl : CodePlaced .minimal e.base s13.mem := hs13_mem ▸ hs12_pl
        have hs13_28 : s13.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs13_cpu, cpuPut_reg_eq _ (by decide), hs12_28, hs12_10]
          unfold addr; rw [← BitVec.ofNat_add]; simp [Nat.add_comm]
        have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs13_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_sp]
        -- 0x28: c.li t5(30), 0
        obtain ⟨m14, hstep14, hb14, hag14⟩ :=
          step_c_li .minimal m13 s13 e.base 0x28 (by decide) (by decide) (fun _ => by decide)
            0x4f01#16 nh_28 (by decide) 0#6 30#5 (dec_cli30 m13 hb13) hb13 hag13 hs13_pl (hp ▸ him) hs13_pc
        obtain ⟨s14, hs14⟩ : ∃ s14, s14 = cpuStep s13 (iCli 0#6 30#5) := ⟨_, rfl⟩
        rw [← hs14] at hag14
        have hs14_cpu : s14 = cpuPut (cpuAdvance s13 2) 30#5 0#64 := by
          rw [hs14]; exact cpuStep_cli s13 0#6 30#5
        have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
          rw [hs14_cpu]; simp only [cpuPut_pc, cpuAdvance_pc,
              hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hp, loopOff]
        have hs14_mem : s14.mem = s13.mem := by rw [hs14_cpu]; rfl
        have hs14_pl : CodePlaced a.preset e.base s14.mem := by rw [hp, hs14_mem]; exact hs13_pl
        have hreg14_kept : ∀ r : Reg, r ≠ 0#5 → r ≠ 17#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 →
            s14.reg r = s3.reg r := by
          intro r h0 h17 h28 h29 h30
          rw [hs14_cpu, cpuPut_reg_ne _ h0 h30, cpuAdvance_reg,
            hs13_cpu, cpuPut_reg_ne _ h0 h28, cpuAdvance_reg,
            hs12_cpu, cpuPut_reg_ne _ h0 h28, cpuAdvance_reg,
            hs11_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs10_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs9_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs8_cpu, cpuPut_reg_ne _ h0 h29, cpuAdvance_reg,
            hs7_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs6_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs5_cpu, cpuPut_reg_ne _ h0 h17, cpuAdvance_reg,
            hs4_cpu]
          rfl
        have hs14_mem : ∀ p, s14.mem p = m p := fun p => by
          rw [hs14_mem, hs13_mem, hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem,
            hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem p
        have hs14_29 : s14.reg 29#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs14_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs13_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
            hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_29]
        have hs14_28 : s14.reg 28#5 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs14_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs13_28]
        have hs14_30 : s14.reg 30#5 = 0#64 := by rw [hs14_cpu, cpuPut_reg_eq _ (by decide)]
        have hvcnt_bound : 0 + validatorsCount m a < 2 ^ 64 := by
          unfold Fits at hfit_part; unfold validatorMemBytes at hfit_part; omega
        obtain ⟨mf, sf, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hsp_lp, hsf_pc, hsf_pres, hsf_10, hsf_mem⟩ :=
          loop_eval e m a hEnt hra_mod him hram hcanR_part hwin_mcnt hcan_mcnt hwin_out hApart
            (validatorsCount m a) 0 0 m14 s14 (Nat.zero_add _) hvcnt_bound (Nat.le_of_eq (Nat.zero_add _))
            hb14 hag14 hs14_pl hs14_mem hs14_pc
            ((hreg14_kept 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3_ra)
            ((hreg14_kept 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3_a1)
            ((hreg14_kept 12#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3_a2)
            hs14_28 hs14_29 hs14_30
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              exact (hreg14_kept _ hne.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.1
                hne.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2).trans (hs3_pres r hr))
        have hres_eq : decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a 0 (validatorsCount m a) 0) =
            isValidGenesisBool m a := by
          rw [isValidGenesisBool_eq]; have hge : minGenesisTime m a ≤ genesisTime m a := by omega
          simp [hge, countActive]
        have hwalk : SailWalk e.canRead e.sail e.cpu mf sf
            (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iLd5 8#12 10#5 5#5), none⟩ ::
             ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd5 0x3a0#12 11#5 6#5), none⟩ ::
             ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCli 0#6 7#5), none⟩ ::
             ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iBltu 0x004a#13), none⟩ ::
             ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iClui1, none⟩ ::
             ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iAddi 0x130#12 17#5 17#5), none⟩ ::
             ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iCadd 17#5 10#5), none⟩ ::
             ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iLd5 0#12 17#5 29#5), none⟩ ::
             ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iClui1, none⟩ ::
             ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iAddi 0x128#12 17#5 17#5), none⟩ ::
             ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iCadd 17#5 10#5), none⟩ ::
             ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLd5 0#12 17#5 28#5), none⟩ ::
             ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (iCadd 28#5 10#5), none⟩ ::
             ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 (iCli 0#6 30#5), none⟩ :: evs_lp) :=
          sailWalk_cons_nc rfl hstep1 hs1 hag1
            (sailWalk_cons_nc rfl hstep2 hs2 hag2
              (sailWalk_cons_nc rfl hstep3 hs3 hag3
                (sailWalk_cons_nc rfl hstep4 hs4 hag4
                  (sailWalk_cons_nc rfl hstep5 hs5 hag5
                    (sailWalk_cons_nc rfl hstep6 hs6 hag6
                      (sailWalk_cons_nc rfl hstep7 hs7 hag7
                        (sailWalk_cons_nc rfl hstep8 hs8 hag8
                          (sailWalk_cons_nc rfl hstep9 hs9 hag9
                            (sailWalk_cons_nc rfl hstep10 hs10 hag10
                              (sailWalk_cons_nc rfl hstep11 hs11 hag11
                                (sailWalk_cons_nc rfl hstep12 hs12 hag12
                                  (sailWalk_cons_nc rfl hstep13 hs13 hag13
                                    (sailWalk_cons_nc rfl hstep14 hs14 hag14 hwalk_lp)))))))))))))
        refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, hsf_10, ?_⟩
        · simp only [flatMap_accesses_cons, dataAccessesAt_ld, dataAccessesAt_cli, dataAccessesAt_bltu,
            dataAccessesAt_addi, dataAccessesAt_cadd, dataAccessesAt_clui1,
            ha_gt, ha_mgt, ha_cnt, ha_ptr, hacc_lp, fullAccesses, hlt_gt, hp, ite_false,
            List.nil_append, List.cons_append]
        · simp only [List.length_cons, fullSteps, hlt_gt, ite_false, hlen_lp]; omega
        · simp only [calls_cons_none, hcalls_lp]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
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
          · exact hs13_sp
          · exact hsp_lp ev hev
        · rw [← hres_eq]; exact hsf_mem
  obtain ⟨mf, sf, evs, hwalk, hacc_full, hlen_full, hcalls, hsp_evs, hf_pc, hf_pres, hf_10, hf_mem⟩ := hpre
  exact ⟨⟨mf, sf⟩, evs, hexecEq ▸ hwalk, hacc_full, hlen_full, hcalls, hsp_evs, hf_pc, hf_pres, hf_10, hf_mem⟩

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hAdm
  obtain ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hsp_evs, hf_pc, hf_pres, hf_10, hf_mem⟩ :=
    eval_fn e m a hEnt hAdm
  obtain ⟨_, _, _, hImg⟩ := hAdm.2
  have hexecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.1
  have hst : (project e f.cpu evs).status = Status.OK := hf_10
  have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e f.cpu evs) :=
    { result := by
        refine ⟨hst, ?_, ?_⟩
        · cases isValidGenesisBool m a <;> decide
        · change u64At f.cpu.mem a.out = if isValidGenesisBool m a then 1 else 0
          have hmem_eq : f.cpu.mem = store64Mem m (addr a.out) (if isValidGenesisBool m a then 1#64 else 0#64) :=
            funext hf_mem
          rw [hmem_eq, u64At_store64Mem m a.out _ hfit_out]
          cases isValidGenesisBool m a <;> decide
      writes := by
        intro p hp
        dsimp only [project, dataBytes] at hp
        rw [hacc_full] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
        simp only [beq_iff_eq] at hacc_in
        rcases hacc_in with ⟨hacc_full_in, hacc_w⟩
        unfold fullAccesses at hacc_full_in
        by_cases hlt : genesisTime m a < minGenesisTime m a
        · simp only [hlt, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
          rcases hacc_full_in with rfl | rfl | rfl
          · simp at hacc_w
          · simp at hacc_w
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (within_out a hfit_out j hj)
        · simp only [hlt, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
          rcases hacc_full_in with ((rfl | rfl | rfl | rfl) | hlp) | (rfl | rfl)
          · simp at hacc_w
          · simp at hacc_w
          · simp at hacc_w
          · simp at hacc_w
          · exact absurd (loopAccesses_writes_empty m a (validatorsCount m a) 0 acc hlp) (by simp [hacc_w])
          · simp at hacc_w
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (within_out a hfit_out j hj)
      reads := by
        intro p hp
        dsimp only [project, dataBytes] at hp
        rw [hacc_full] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
        simp only [beq_iff_eq] at hacc_in
        rcases hacc_in with ⟨hacc_full_in, hacc_r⟩
        unfold fullAccesses at hacc_full_in
        by_cases hlt : genesisTime m a < minGenesisTime m a
        · simp only [hlt, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
          rcases hacc_full_in with rfl | rfl | rfl
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_state_field a hfit_st _ (genesis_time_fits a.preset) j hj))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj)))
          · simp at hacc_r
        · simp only [hlt, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
          rcases hacc_full_in with ((rfl | rfl | rfl | rfl) | hlp) | (rfl | rfl)
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_state_field a hfit_st _ (genesis_time_fits a.preset) j hj))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj)))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj))
          · exact Or.inl (loopAccesses_reads_subset m a (validatorsCount m a) 0 acc
              (Nat.le_of_eq (Nat.zero_add _)) hfit_part hlp p hp_acc)
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_active_cnt_fits j hj)))
          · simp at hacc_r
      unchanged := by
        intro p hnw _ _
        change f.cpu.mem p = m p
        rw [hf_mem p, store64Mem_outside m a.out _ hfit_out p hnw]
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls]
      effects := rfl
      stack := by
        simp only [project, stackUse]
        have hfold : ∀ l : List Event, (∀ ev ∈ l, ev.sp = e.cpu.reg 2) →
            List.foldl max 0 (List.map (fun ev => (e.cpu.reg 2 - ev.sp).toNat) l) = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons ev rest ih =>
            have h0 := hl ev (by simp)
            simp only [List.map_cons, List.foldl_cons, h0, BitVec.sub_self, BitVec.toNat_zero, Nat.max_zero]
            exact ih (fun x hx => hl x (by simp [hx]))
        rw [hfold evs hsp_evs]
        exact Nat.zero_le _
      steps := by
        change evs.length ≤ stepBound m a
        rw [hlen_full]
        exact fullSteps_le m a }
  have hret : Returned e f := ⟨hf_pc, hf_pres⟩
  refine ⟨⟨f, project e f.cpu evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  rw [hexecEq] at hwalk hwalk'
  obtain ⟨hm_eq, hcpu_eq, hevs_eq⟩ := SailWalk.unique hwalk hwalk'
  have hf_eq : f' = f := by cases f'; cases hm_eq; cases hcpu_eq; rfl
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
  have hfit_cfg : Fits a.config configSize := hent1.2.2.2.2.2.2.1
  have hgt_eq : genesisTime m₁ a = genesisTime m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (genesis_time_fits a.preset) j hj)) id
  have hmgt_eq : minGenesisTime m₁ a = minGenesisTime m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj))) id
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj)) id
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj)) id
  have hv_act_eq : ∀ k < validatorsCount m₁ a, validatorActivationEpoch m₁ a k = validatorActivationEpoch m₂ a k := by
    intro k hk
    unfold validatorActivationEpoch validatorActivationEpochAt validatorAddrAt
    rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq]
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_validator_field m₁ a hfit_part hk validatorActivationEpochOffset
      (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj
    unfold validatorAddr validatorAddrAt at hw
    rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq] at hw
    exact hmem_agree _ (Or.inr (Or.inl hw)) id
  have hv_ex_eq : ∀ k < validatorsCount m₁ a, validatorExitEpoch m₁ a k = validatorExitEpoch m₂ a k := by
    intro k hk
    unfold validatorExitEpoch validatorExitEpochAt validatorAddrAt
    rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq]
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_validator_field m₁ a hfit_part hk validatorExitEpochOffset
      (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj
    unfold validatorAddr validatorAddrAt at hw
    rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq] at hw
    exact hmem_agree _ (Or.inr (Or.inl hw)) id
  have hloop_acc_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses]
    | succ rem ih =>
      intro idx hsum
      have hva : validatorAddr m₁ a idx = validatorAddr m₂ a idx := by
        unfold validatorAddr validatorAddrAt
        rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq]
      dsimp only [loopAccesses, loopIterAccesses]
      rw [hva, ih (idx + 1) (by omega)]
  have hloop_stp_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopSteps]
    | succ rem ih =>
      intro idx hsum
      have hi : idx < validatorsCount m₁ a := by omega
      have hact := hv_act_eq idx hi
      have hex := hv_ex_eq idx hi
      dsimp only [loopSteps]
      rw [hact, hex, ih (idx + 1) (by omega)]
  have hfull_acc_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    by_cases hlt : genesisTime m₁ a < minGenesisTime m₁ a
    · have hlt2 : genesisTime m₂ a < minGenesisTime m₂ a := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_true]
    · have hlt2 : ¬(genesisTime m₂ a < minGenesisTime m₂ a) := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_false, ← hvc_eq, hloop_acc_eq (validatorsCount m₁ a) 0 (by omega)]
  have hfull_stp_eq : fullSteps m₁ a = fullSteps m₂ a := by
    unfold fullSteps
    by_cases hlt : genesisTime m₁ a < minGenesisTime m₁ a
    · have hlt2 : genesisTime m₂ a < minGenesisTime m₂ a := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_true]
    · have hlt2 : ¬(genesisTime m₂ a < minGenesisTime m₂ a) := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_false, ← hvc_eq, hloop_stp_eq (validatorsCount m₁ a) 0 (by omega)]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_acc_eq]
  have hreads : (project e₁ f₁'.cpu evs1).reads = (project e₂ f₂'.cpu evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁'.cpu evs1).writes = (project e₂ f₂'.cpu evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁'.cpu evs1).calls = (project e₂ f₂'.cpu evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁'.cpu evs1).steps = (project e₂ f₂'.cpu evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hfull_stp_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

section Witness

private def wBase : Addr := 0x80001000#64
private def wRa : Addr := 0x80002000#64
private def wSp : Addr := 0x80010000#64
private def wArgs : Args := ⟨.minimal, 0x80020000, 0x80030000, 0x80040000⟩

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + validatorsOffset .minimal then 0xe8#8
  else if p.toNat = wArgs.state + validatorsOffset .minimal + 1 then 0x1b#8
  else 0#8

private def wRegFn : Reg → Addr
  | 1#5 => wRa
  | 2#5 => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.config
  | 12#5 => addr wArgs.out
  | _ => 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead : Addr → Nat → Bool := fun q n =>
  n == 1 &&
    (decide (0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000 + fetchTextBytes .minimal) ||
     decide (0x80020000 ≤ q.toNat ∧ q.toNat < 0x80020000 + beaconStateMinBytes .minimal) ||
     decide (0x80030000 ≤ q.toNat ∧ q.toNat < 0x80030000 + configSize) ||
     decide (0x80040000 ≤ q.toNat ∧ q.toNat < 0x80040000 + 8))

private def wCanWrite : Addr → Nat → Bool := fun q n =>
  n == 1 && decide (0x80040000 ≤ q.toNat ∧ q.toNat < 0x80040000 + 8)

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | k + 1 => (insertCode m base k).insert (base + k) (linkedByte .minimal k)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | k + 1 => (insertZeros m base k).insert (base + k) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (linkedByte .minimal (k - base)) else m[k]?
  | 0, k => by simp only [insertCode]; split <;> first | omega | rfl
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
  | 0, k => by simp only [insertZeros]; split <;> first | omega | rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  ((((insertCode ∅ 0x80001000 (presetTextBytes .minimal)
    |> fun m => insertZeros m 0x80020000 (beaconStateMinBytes .minimal))
    |> fun m => insertZeros m 0x80030000 configSize)
    |> fun m => insertZeros m 0x80040000 8)
    |> fun m => m.insert (wArgs.state + validatorsOffset .minimal) 0xe8#8)
    |> fun m => m.insert (wArgs.state + validatorsOffset .minimal + 1) 0x1b#8

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  simp only [wInitMem, Std.ExtHashMap.getElem?_insert]
  have hsz : presetTextBytes .minimal = 92 := by decide
  have hfsz : fetchTextBytes .minimal = 92 := by decide
  have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
  have hcsz : configSize = 1928 := by decide
  by_cases hb1 : p.toNat = wArgs.state + validatorsOffset .minimal + 1
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      simp only [wArgs, validatorsOffset] at hb1; rw [hsz]; omega
    have hne0 : p.toNat ≠ wArgs.state + validatorsOffset .minimal := by omega
    dsimp only [wRefMem]
    rw [ite_eq_right hnotCode, ite_eq_right hne0, ite_eq_left hb1]
    simp [hb1]
  · have hb1f : (wArgs.state + validatorsOffset .minimal + 1 == p.toNat) = false := beq_false_of_ne (Ne.symm hb1)
    rw [hb1f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : p.toNat = wArgs.state + validatorsOffset .minimal
    · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        simp only [wArgs, validatorsOffset] at hb0; rw [hsz]; omega
      dsimp only [wRefMem]
      rw [ite_eq_right hnotCode, ite_eq_left hb0]
      simp [hb0]
    · have hb0f : (wArgs.state + validatorsOffset .minimal == p.toNat) = false := beq_false_of_ne (Ne.symm hb0)
      rw [hb0f]
      simp only [Bool.false_eq_true, ↓reduceIte, insertZeros_get, insertCode_get]
      dsimp only [wRefMem]
      rw [ite_eq_right hb0, ite_eq_right hb1]
      simp only [hsz, hfsz, hbsz, hcsz] at hp ⊢
      rcases hp with ((hp | hp) | hp) | hp
      · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 1928) := by omega
        have h3 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x1be8) := by omega
        simp [h1, h2, h3, hp]
      · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have h2 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 1928) := by omega
        have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 92) := by omega
        simp [h1, h2, hp, h5]
      · have h1 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 92) := by omega
        simp [h1, hp, h5]
      · have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 92) := by omega
        simp [hp, h5]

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
  have hvpart : validatorsPartOffset wRefMem wArgs = beaconStateMinBytes .minimal := by decide
  have hvcnt : validatorsCount wRefMem wArgs = 0 := by decide
  have hEnt : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by unfold Fits wArgs beaconStateMinBytes; decide, ?_, ?_, ?_,
      by decide, by unfold Fits wArgs configSize; decide, by decide, by unfold Fits wArgs; decide,
      by unfold Apart wArgs beaconStateMinBytes; decide, ?_, by unfold Apart wArgs configSize; decide⟩
    · rw [hvpart]; decide
    · rw [hvpart]; decide
    · rw [hvpart, hvcnt]; unfold Fits wArgs; decide
    · rw [hvpart, hvcnt]; unfold Apart wArgs; decide
  have hBoardW : wEnv.board := by
    refine ⟨wSail_board, fun q hq => ?_⟩
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hfsz : fetchTextBytes .minimal = 92 := by decide
    have hbsz : beaconStateMinBytes .minimal = 0x1be8 := by decide
    have hcsz : configSize = 1928 := by decide
    rw [hfsz, hbsz, hcsz] at hq
    rcases hq with ((hq | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : CodePlaced .minimal wEnv.base wEnv.cpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : presetTextBytes .minimal = 92 := by decide
    have hi' : i < 92 := hsz ▸ hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 92 := by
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
    by simp [wEnv, wCPU, CPU.reg, wRegFn, wSp], rfl,
    ⟨by simp [wEnv, wCPU, CPU.reg, wRegFn, wSp, spec, IsValidGenesisState.spec], by simp [wEnv, wCPU, CPU.reg, wRegFn, wSp]⟩,
    by simp [wEnv, wCPU, CPU.reg, wRegFn, wRa], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, Lantern.Reference.IsValidGenesisState.argsList, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs, Lantern.Reference.IsValidGenesisState.argsList, addr, Lantern.Reference.addr]
    | 1, _ => simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs, Lantern.Reference.IsValidGenesisState.argsList, addr, Lantern.Reference.addr]
    | 2, _ => simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs, Lantern.Reference.IsValidGenesisState.argsList, addr, Lantern.Reference.addr]
    | _ + 3, hi => exfalso; omega
  · intro x hx
    simp only [Lantern.Reference.IsValidGenesisState.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h <;> rw [h] <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg] at hp
    omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : fetchTextBytes .minimal = 92 := by decide
    simp only [wEnv] at hImg; rw [hwb, hsz] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes .minimal) p ∨
      Within (wArgs.state + validatorsPartOffset wRefMem wArgs) (validatorMemBytes * validatorsCount wRefMem wArgs) p ∨
      Within wArgs.config configSize p at hp
    rw [hvpart, hvcnt] at hp
    rcases hp with hp | hp | hp
    · exact Or.inl (Or.inl (Or.inr hp))
    · exfalso; unfold Within at hp; omega
    · exact Or.inl (Or.inr hp)
  · intro p hp
    simp only [wEnv, wCanRead, wCanWrite, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨Or.inr hp, hp⟩

end Witness

end Lantern.RISCV64.lantern_is_valid_genesis_state
