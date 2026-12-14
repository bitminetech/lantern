import LanternReference.GetIndexForNewBuilder
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_index_for_new_builderImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_get_index_for_new_builder`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetIndexForNewBuilder.spec` (backed by
`EthLib.Consensus.getIndexForNewBuilder`) for both `.mainnet` and `.minimal`
`gloas` presets across the Linux and macOS RISC-V targets.
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_index_for_new_builder

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_index_for_new_builder
open Lantern.Reference
open Lantern.Reference.GetIndexForNewBuilder
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetIndexForNewBuilder.spec
abbrev argsList := Lantern.Reference.GetIndexForNewBuilder.argsList

/-! ## Image Relocation & Word/Halfword Verification -/

def presetTextBytes : Preset → Nat
  | .mainnet => bytes0.size
  | .minimal => bytes1.size

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  simp [fetchTextBytes]

private def loopOff : Preset → Nat
  | .mainnet => 0x28
  | .minimal => 0x24

private def tailOff (p : Preset) : Nat := loopOff p + 0x1c

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    match p with
    | .mainnet => bytes0[i]?.getD 0
    | .minimal => bytes1[i]?.getD 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x28 then 0x63
      else if i = 0x29 then 0x7e
      else if i = 0x30 then 0x63
      else if i = 0x31 then 0xe6
      else if i = 0x38 then 0x63
      else if i = 0x39 then 0x06
      else if i = 0x42 then 0xdd
      else if i = 0x43 then 0xb7
      else raw
    | .minimal =>
      if i = 0x24 then 0x63
      else if i = 0x25 then 0x7e
      else if i = 0x2c then 0x63
      else if i = 0x2d then 0xe6
      else if i = 0x34 then 0x63
      else if i = 0x35 then 0x06
      else if i = 0x3e then 0xdd
      else if i = 0x3f then 0xb7
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private theorem relocs_check :
    relocations0 = [
      ⟨0x28, ".local+0x44", "R_RISCV_BRANCH"⟩,
      ⟨0x30, ".local+0x3c", "R_RISCV_BRANCH"⟩,
      ⟨0x38, ".local+0x44", "R_RISCV_BRANCH"⟩,
      ⟨0x42, ".local+0x28", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0x24, ".local+0x40", "R_RISCV_BRANCH"⟩,
      ⟨0x2c, ".local+0x38", "R_RISCV_BRANCH"⟩,
      ⟨0x34, ".local+0x40", "R_RISCV_BRANCH"⟩,
      ⟨0x3e, ".local+0x24", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    bytes0.size = 74 ∧ bytes1.size = 70 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem presetTextBytes_eq :
    presetTextBytes .mainnet = 74 ∧ presetTextBytes .minimal = 70 ∧
    fetchTextBytes .mainnet = 76 ∧ fetchTextBytes .minimal = 72 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

-- Mainnet words/halves
private theorem mw_00 : lWord .mainnet 0x00 = 0x03053283#32 := by decide
private theorem mw_04 : lWord .mainnet 0x04 = 0x0052d293#32 := by decide
private theorem mw_08 : lWord .mainnet 0x08 = 0x0029c8b7#32 := by decide
private theorem mw_0c : lWord .mainnet 0x0c = 0x50088893#32 := by decide
private theorem mh_10 : lHalf .mainnet 0x10 = 0x98aa#16     := by decide
private theorem mw_12 : lWord .mainnet 0x12 = 0x0008b683#32 := by decide
private theorem mw_16 : lWord .mainnet 0x16 = 0x0029c8b7#32 := by decide
private theorem mw_1a : lWord .mainnet 0x1a = 0x4f888893#32 := by decide
private theorem mh_1e : lHalf .mainnet 0x1e = 0x98aa#16     := by decide
private theorem mw_20 : lWord .mainnet 0x20 = 0x0008b603#32 := by decide
private theorem mh_24 : lHalf .mainnet 0x24 = 0x962a#16     := by decide
private theorem mh_26 : lHalf .mainnet 0x26 = 0x4701#16     := by decide
private theorem mw_28 : lWord .mainnet 0x28 = 0x00d77e63#32 := by decide
private theorem mw_2c : lWord .mainnet 0x2c = 0x05863303#32 := by decide
private theorem mw_30 : lWord .mainnet 0x30 = 0x0062e663#32 := by decide
private theorem mw_34 : lWord .mainnet 0x34 = 0x04863303#32 := by decide
private theorem mw_38 : lWord .mainnet 0x38 = 0x00030663#32 := by decide
private theorem mw_3c : lWord .mainnet 0x3c = 0x06060613#32 := by decide
private theorem mh_40 : lHalf .mainnet 0x40 = 0x0705#16     := by decide
private theorem mh_42 : lHalf .mainnet 0x42 = 0xb7dd#16     := by decide
private theorem mh_44 : lHalf .mainnet 0x44 = 0xe198#16     := by decide
private theorem mh_46 : lHalf .mainnet 0x46 = 0x4501#16     := by decide
private theorem mh_48 : lHalf .mainnet 0x48 = 0x8082#16     := by decide

-- Minimal words/halves
private theorem nw_00 : lWord .minimal 0x00 = 0x03053283#32 := by decide
private theorem nw_04 : lWord .minimal 0x04 = 0x0032d293#32 := by decide
private theorem nh_08 : lHalf .minimal 0x08 = 0x688d#16     := by decide
private theorem nw_0a : lWord .minimal 0x0a = 0x98088893#32 := by decide
private theorem nh_0e : lHalf .minimal 0x0e = 0x98aa#16     := by decide
private theorem nw_10 : lWord .minimal 0x10 = 0x0008b683#32 := by decide
private theorem nh_14 : lHalf .minimal 0x14 = 0x688d#16     := by decide
private theorem nw_16 : lWord .minimal 0x16 = 0x97888893#32 := by decide
private theorem nh_1a : lHalf .minimal 0x1a = 0x98aa#16     := by decide
private theorem nw_1c : lWord .minimal 0x1c = 0x0008b603#32 := by decide
private theorem nh_20 : lHalf .minimal 0x20 = 0x962a#16     := by decide
private theorem nh_22 : lHalf .minimal 0x22 = 0x4701#16     := by decide
private theorem nw_24 : lWord .minimal 0x24 = 0x00d77e63#32 := by decide
private theorem nw_28 : lWord .minimal 0x28 = 0x05863303#32 := by decide
private theorem nw_2c : lWord .minimal 0x2c = 0x0062e663#32 := by decide
private theorem nw_30 : lWord .minimal 0x30 = 0x04863303#32 := by decide
private theorem nw_34 : lWord .minimal 0x34 = 0x00030663#32 := by decide
private theorem nw_38 : lWord .minimal 0x38 = 0x06060613#32 := by decide
private theorem nh_3c : lHalf .minimal 0x3c = 0x0705#16     := by decide
private theorem nh_3e : lHalf .minimal 0x3e = 0xb7dd#16     := by decide
private theorem nh_40 : lHalf .minimal 0x40 = 0xe198#16     := by decide
private theorem nh_42 : lHalf .minimal 0x42 = 0x4501#16     := by decide
private theorem nh_44 : lHalf .minimal 0x44 = 0x8082#16     := by decide

/-! ## Decoded Instructions -/

private abbrev iLdSlot  : instruction := .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 5#5, false, 8))
private abbrev iSrli    (sh : BitVec 6) : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx 5#5, .Regidx 5#5, .SRLI))
private abbrev iLuiM    : instruction := .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI))
private abbrev iCluiN   : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iAddi17  (imm12 : BitVec 12) : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd13    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))
private abbrev iLd12    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 12#5, false, 8))
private abbrev iCadd12  : instruction := .Make_instruction_C (.C_ADD (.Regidx 12#5, .Regidx 10#5))
private abbrev iCli14   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 14#5))
private abbrev iBgeu    : instruction := .Make_instruction_B (.BTYPE (28#13, .Regidx 13#5, .Regidx 14#5, .BGEU))
private abbrev iLdEpoch : instruction := .Make_instruction_L (.LOAD (0x058#12, .Regidx 12#5, .Regidx 6#5, false, 8))
private abbrev iBltu    : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 6#5, .Regidx 5#5, .BLTU))
private abbrev iLdBal   : instruction := .Make_instruction_L (.LOAD (0x048#12, .Regidx 12#5, .Regidx 6#5, false, 8))
private abbrev iBeq     : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 0#5, .Regidx 6#5, .BEQ))
private abbrev iAddi12  : instruction := .Make_instruction_I (.ITYPE (0x060#12, .Regidx 12#5, .Regidx 12#5, .ADDI))
private abbrev iCaddi14 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 14#5))
private abbrev iCj      : instruction := .Make_instruction_C (.C_J (0x7f3#11))
private abbrev iCsd     : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev iLi0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet     : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldSlot (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03053283#32).run m = .ok iLdSlot m := by
  unfold ext_decode encdec_backwards iLdSlot
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0052d293#32).run m = .ok (iSrli 5#6) m := by
  unfold ext_decode encdec_backwards iSrli
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0032d293#32).run m = .ok (iSrli 3#6) m := by
  unfold ext_decode encdec_backwards iSrli
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_luiM (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok iLuiM m := by
  unfold ext_decode encdec_backwards iLuiM
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cluiN (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok iCluiN m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCluiN
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_500 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x50088893#32).run m = .ok (iAddi17 0x500#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_4f8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x4f888893#32).run m = .ok (iAddi17 0x4f8#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_980 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x98088893#32).run m = .ok (iAddi17 0x980#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_978 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x97888893#32).run m = .ok (iAddi17 0x978#12) m := by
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
private theorem dec_ld13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b683#32).run m = .ok iLd13 m := by
  unfold ext_decode encdec_backwards iLd13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b603#32).run m = .ok iLd12 m := by
  unfold ext_decode encdec_backwards iLd12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x962a#16).run m = .ok iCadd12 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4701#16).run m = .ok iCli14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d77e63#32).run m = .ok iBgeu m := by
  unfold ext_decode encdec_backwards iBgeu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldEpoch (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05863303#32).run m = .ok iLdEpoch m := by
  unfold ext_decode encdec_backwards iLdEpoch
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062e663#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldBal (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04863303#32).run m = .ok iLdBal m := by
  unfold ext_decode encdec_backwards iLdBal
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beq (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00030663#32).run m = .ok iBeq m := by
  unfold ext_decode encdec_backwards iBeq
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06060613#32).run m = .ok iAddi12 m := by
  unfold ext_decode encdec_backwards iAddi12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0705#16).run m = .ok iCaddi14 m := by
  have hne : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7dd#16).run m = .ok iCj m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCj
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe198#16).run m = .ok iCsd m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsd
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iLi0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi0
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
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      [{ write := true, address := s.reg 11#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x29c000#64
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      { s with pc := if s.reg rs1 = s.reg rs2
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J imm11) =>
      { s with pc := s.pc + (imm11 +++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 14#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_ld (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) := rfl

private theorem cpuStep_srli (sh : BitVec 6) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> sh.toNat) := rfl

private theorem cpuStep_luiM (s : CPU) :
    cpuStep s iLuiM = cpuPut (cpuAdvance s 4) 17#5 0x29c000#64 := rfl

private theorem cpuStep_cluiN (s : CPU) :
    cpuStep s iCluiN = cpuPut (cpuAdvance s 2) 17#5 0x3000#64 := rfl

private theorem cpuStep_addi (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64) := rfl

private theorem cpuStep_cadd (rsd rs2 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2) := rfl

private theorem cpuStep_cli (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_LI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64) := rfl

private theorem cpuStep_bgeu (s : CPU) :
    cpuStep s iBgeu =
      { s with pc := if (s.reg 13#5).toNat ≤ (s.reg 14#5).toNat
          then s.pc + 28#64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_bltu (s : CPU) :
    cpuStep s iBltu =
      { s with pc := if (s.reg 5#5).toNat < (s.reg 6#5).toNat
          then s.pc + 12#64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_beq (s : CPU) :
    cpuStep s iBeq =
      { s with pc := if s.reg 6#5 = s.reg 0#5
          then s.pc + 12#64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_caddi14 (s : CPU) :
    cpuStep s iCaddi14 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 1#64) := rfl

private theorem cpuStep_cj (s : CPU) :
    cpuStep s iCj = { s with pc := s.pc + ((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 64 } := rfl

private theorem cpuStep_csd (s : CPU) :
    cpuStep s iCsd = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 14#5) } := rfl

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
  16 + 8 * buildersCount m a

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
    BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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
  rw [had, h0, h1]; rfl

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
  rw [ha1, ha2, ha3, h0, h1, h2, h3]; rfl

private theorem code_canReadSpan {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes p) :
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

private theorem pc_mod2_zero {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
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
  have hle := presetText_le_fetchText p
  have hno := hpl.1.noWrap
  have hwin : Within e.base.toNat (fetchTextBytes p) (e.base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
    omega
  rw [store64Mem_outside m dst v hfit _ (hApart _ hwin)]
  exact hpl.2.2 i hi

private theorem slot_offset_fits (p : Preset) :
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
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

private theorem within_builder_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {idx : Nat} (hidx : idx < buildersCount m a)
    (off : Nat) (hoff : off + 8 ≤ builderMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a idx + off) + BitVec.ofNat 64 j) := by
  have hmul : builderMemBytes * idx + off + 8 ≤ builderMemBytes * buildersCount m a := by
    have : builderMemBytes * (idx + 1) ≤ builderMemBytes * buildersCount m a :=
      Nat.mul_le_mul_left builderMemBytes hidx
    rw [Nat.mul_succ] at this
    omega
  unfold Fits at hfit
  unfold builderAddr
  rw [show a.state + buildersPartOffset m a + builderMemBytes * idx + off =
      (a.state + buildersPartOffset m a) + (builderMemBytes * idx + off) from by omega]
  exact addr_within_sub
    (base := a.state + buildersPartOffset m a) (off := builderMemBytes * idx + off)
    (j := j) (len := builderMemBytes * buildersCount m a) hfit hmul hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  simpa using addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr a + BitVec.ofNat 64 j) = m₂ (addr a + BitVec.ofNat 64 j)) :
    u64At m₁ a = u64At m₂ a := by
  change readLE m₁ a 8 = readLE m₂ a 8
  have hgen : ∀ w ≤ 8, ∀ off,
      (∀ j < w, m₁ (addr (a + off) + BitVec.ofNat 64 j) = m₂ (addr (a + off) + BitVec.ofNat 64 j)) →
      readLE m₁ (a + off) w = readLE m₂ (a + off) w := by
    intro w; induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [BitVec.add_zero] at h0
      have hb : byteAt m₁ (a + off) = byteAt m₂ (a + off) := by
        unfold byteAt; rw [h0]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hk := hsub (j + 1) (by omega)
        have ha1 : addr (a + off) + BitVec.ofNat 64 (j + 1) =
            addr (a + (off + 1)) + BitVec.ofNat 64 j := by
          simp only [addr, Lantern.Reference.addr]
          rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
          bv_omega
        rwa [← ha1])
      have hrest' : readLE m₁ (a + off + 1) w = readLE m₂ (a + off + 1) w := by
        simpa [Nat.add_assoc] using hrest
      simp [readLE, hb, hrest']
  have h0 : ∀ j < 8, m₁ (addr (a + 0) + BitVec.ofNat 64 j) = m₂ (addr (a + 0) + BitVec.ofNat 64 j) := by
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
  have hleF := presetText_le_fetchText p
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
    (eaNat : Nat) (hea : s.reg rs1 + imm12.signExtend 64 = addr eaNat)
    (hfit : Fits eaNat 8) (hal : eaNat % 8 = 0)
    (hwin : RAMWindow (addr eaNat) 8) (hspan : canReadSpan canRead (addr eaNat) 8 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have hal_a : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : eaNat < 2 ^ 64), hal]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) := by
    have he := execute_LOAD8_RAM next s rs1 rd imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin) hal_a (hea ▸ hspan)
    simpa [ins] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 ins rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_srli {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (sh : BitVec 6) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI))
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
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 >>> sh.toNat)) := by
    simpa [ins] using exec_SHIFTIOP next s (hagree.regs.next pc') sh rs1 rd .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd (s.reg rs1 >>> sh.toNat) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem retire_C_SD_off {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (uimm : BitVec 5) (crs1 crs2 : BitVec 3) (rs1 rs2 : Reg) (imm12 : BitVec 12)
    (h1 : creg2reg_idx (.Cregidx crs1) = .Regidx rs1)
    (h2 : creg2reg_idx (.Cregidx crs2) = .Regidx rs2)
    (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hoff : imm12.signExtend 64 = uimm.setWidth 64 <<< 3)
    (win : RAMWindow (s.reg rs1 + (uimm.setWidth 64 <<< 3)) 8)
    (aligned : (s.reg rs1 + (uimm.setWidth 64 <<< 3)).toNat % 8 = 0) :
    let a := s.reg rs1 + (uimm.setWidth 64 <<< 3)
    let v := s.reg rs2
    ∃ m', (retireScalar 2 (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have win' : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8 := by rw [hoff]; exact win
  have aligned' : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0 := by rw [hoff]; exact aligned
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s rs2 rs1 imm12 boardNext regsNext ramNext win' aligned'
  have hexp : (executeSupported (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2)))).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm12, .Regidx rs2, .Regidx rs1, 8)))) next := by
    dsimp only [executeSupported, executeScalar]
    simp [h1, h2, himm]
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    rw [hexp]
    simp only [run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · rw [hoff] at hram'; exact hram'.of_mem_eq rfl

private theorem step_luiM {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0029c8b7#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iLuiM) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLuiM) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0029c8b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iLuiM).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x29c000#64) := by
    simpa [iLuiM, show ((0x0029c#20 +++ 0#12 : BitVec 32).signExtend 64) = 0x29c000#64 from rfl] using
      exec_UTYPE_LUI next 0x0029c#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iLuiM 17#5 0x29c000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0029c8b7#32 hread4 hnrvc' iLuiM (dec_luiM m hboard) hret, hb', hag'⟩

private theorem step_cluiN {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x688d#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCluiN) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCluiN) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x688d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_U (.UTYPE ((3#6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCluiN).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x3000#64) := by
    simpa [exp, show (((3#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x3000#64 from rfl] using
      exec_UTYPE_LUI next ((3#6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCluiN exp 17#5 0x3000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x688d#16 hread2 (by decide) iCluiN (dec_cluiN m hboard) hret, hb', hag'⟩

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
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx 0#5, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) 0#5 rd .ADDI
    have hzero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, hzero, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_addi14 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x0705#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCaddi14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCaddi14) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x0705#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE ((1#6 : BitVec 6).signExtend 12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCaddi14).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 1#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') ((1#6 : BitVec 6).signExtend 12) 14#5 14#5 .ADDI
    have himm : ((1#6 : BitVec 6).signExtend 12).signExtend 64 = 1#64 := by decide
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCaddi14 exp 14#5 (s.reg 14#5 + 1#64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x0705#16 hread2 (by decide) iCaddi14 (dec_caddi14 m hboard) hret, hb', hag'⟩

private theorem step_bgeu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00d77e63#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBgeu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00d77e63#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (28#13 : BitVec 13).signExtend 64 = 28#64 := by decide
  have himm2 : ((28#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_BTYPE_BGEU next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 13#5 28#13 himm2 hm2
  rw [himm] at hexec0
  have hexec : (executeSupported iBgeu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 13#5).toNat ≤ (s.reg 14#5).toNat) = true then
          setNextPC next (s.pc + 28#64)
        else next) := by
    simpa [iBgeu, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBgeu (decide ((s.reg 13#5).toNat ≤ (s.reg 14#5).toNat))
      (s.pc + 28#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 13#5).toNat ≤ (s.reg 14#5).toNat) = true
        then s.pc + 28#64 else pc' } = cpuStep s iBgeu := by
    rw [cpuStep_bgeu]
    by_cases hcmp : (s.reg 13#5).toNat ≤ (s.reg 14#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00d77e63#32 hread4 hnrvc' iBgeu (dec_bgeu m hboard) hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hoff12 : off + 12 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0062e663#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0062e663#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (12#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [himm, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hno := hpl.1.noWrap
    have hsz := presetTextBytes_eq
    have hft : off + 12 < 2 ^ 64 := by cases p <;> omega
    have hsum : base.toNat + (off + 12) < 2 ^ 64 := by cases p <;> omega
    have hnat : (base + BitVec.ofNat 64 (off + 12)).toNat = base.toNat + (off + 12) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hft, Nat.mod_eq_of_lt hsum]
    have hev0 : (base + BitVec.ofNat 64 (off + 12))[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
      have h4 := hpl.2.1
      exact decide_eq_false (by omega)
    simp [Sail.BitVec.access, hev0]
  have hexec : (executeSupported iBltu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat) = true then
          setNextPC next (s.pc + 12#64)
        else next) := by
    have he := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 12#13 6#5 5#5 haligned
    rw [himm] at he
    by_cases hlt : (s.reg 5#5).toNat < (s.reg 6#5).toNat
    · simp only [hlt, decide_true, ↓reduceIte] at he ⊢; exact he
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at he ⊢; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltu (decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat))
      (s.pc + 12#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat) = true
        then s.pc + 12#64 else pc' } = cpuStep s iBltu := by
    rw [cpuStep_bltu]
    by_cases hlt : (s.reg 5#5).toNat < (s.reg 6#5).toNat <;> simp [hlt, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0062e663#32 hread4 hnrvc' iBltu (dec_bltu m hboard) hret, hb', hag'⟩

private theorem step_beq {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00030663#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBeq) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBeq) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00030663#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
  have himm2 : ((12#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_BTYPE_BEQ next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 6#5 0#5 12#13 himm2 hm2
  rw [himm] at hexec0
  have hexec : (executeSupported iBeq).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 6#5 = s.reg 0#5) = true then
          setNextPC next (s.pc + 12#64)
        else next) := by
    simpa [iBeq, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBeq (decide (s.reg 6#5 = s.reg 0#5))
      (s.pc + 12#64) hexec
  have hcpu : { s with pc := if decide (s.reg 6#5 = s.reg 0#5) = true
        then s.pc + 12#64 else pc' } = cpuStep s iBeq := by
    rw [cpuStep_beq]
    by_cases heq : s.reg 6#5 = s.reg 0#5 <;> simp [heq, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00030663#32 hread4 hnrvc' iBeq (dec_beq m hboard) hret, hb', hag'⟩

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
  have himm : imm21.signExtend 64 = ((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) ((0x7f3#11 : BitVec 11) +++ 0#1)
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by
    rw [himm]; exact append0_signExtend_even (0x7f3#11 : BitVec 11)
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCj exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7dd#16 hread2 (by decide) iCj (dec_cj m hboard) hret, hb', hag'⟩

private theorem step_csd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xe198#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_d : RAMWindow (s.reg 11#5) 8) (hal_d : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iCsd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCsd) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xe198#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  have h1 : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := rfl
  have h2 : creg2reg_idx (.Cregidx 6#3) = .Regidx 14#5 := rfl
  let imm12 : BitVec 12 := zero_extend (m := 12) ((0#5 : BitVec 5) +++ 0b000#3)
  have himm0 : imm12.signExtend 64 = (0#5 : BitVec 5).setWidth 64 <<< 3 := by decide
  have hwin' : RAMWindow (s.reg 11#5 + ((0#5 : BitVec 5).setWidth 64 <<< 3)) 8 := by
    simpa [show ((0#5 : BitVec 5).setWidth 64 <<< 3) = 0#64 from by decide] using hwin_d
  have hal' : (s.reg 11#5 + ((0#5 : BitVec 5).setWidth 64 <<< 3)).toNat % 8 = 0 := by
    simpa [show ((0#5 : BitVec 5).setWidth 64 <<< 3) = 0#64 from by decide] using hal_d
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_C_SD_off m s hagree hboard 0#5 3#3 6#3 11#5 14#5 imm12 h1 h2 rfl himm0 hwin' hal'
  have hag'' : StateAgrees canRead m' (cpuStep s iCsd) := by
    simpa [cpuStep_csd, cpuAdvance, show ((0#5 : BitVec 5).setWidth 64 <<< 3) = 0#64 from by decide] using hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xe198#16 hread2 (by decide) iCsd (dec_csd m hboard) hret, hb', hag''⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, zreg, zeros, zero_extend, Sail.BitVec.zeroExtend]
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag'⟩

/-! ## Loop Specification & Tail/Loop/Prologue Verification -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    let accWe : DataAccess := { write := false, address := addr (builderAddr m a idx + builderWithdrawableEpochOffset), bytes := 8 }
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a then
      let accBal : DataAccess := { write := false, address := addr (builderAddr m a idx + builderBalanceOffset), bytes := 8 }
      if builderBalance m a idx = 0 then
        [accWe, accBal]
      else
        [accWe, accBal] ++ loopAccesses m a (idx + 1) rem
    else
      [accWe] ++ loopAccesses m a (idx + 1) rem

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat
  | _, 0 => 4
  | idx, rem + 1 =>
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a then
      if builderBalance m a idx = 0 then
        8
      else
        8 + loopSteps m a (idx + 1) rem
    else
      6 + loopSteps m a (idx + 1) rem

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 8 * rem + 4
  | 0, _ => by simp [loopSteps]
  | rem + 1, idx => by
    have ih := loopSteps_le m a rem (idx + 1)
    dsimp only [loopSteps]
    split
    · split
      · omega
      · omega
    · omega

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, h => by simp [loopAccesses] at h
  | rem + 1, idx, acc, h => by
    dsimp only [loopAccesses] at h
    split at h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | hr
        · rfl
        · rfl
        · exact loopAccesses_writes_empty m a rem (idx + 1) acc hr
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hr
      · rfl
      · exact loopAccesses_writes_empty m a rem (idx + 1) acc hr

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, idx + rem = buildersCount m a →
      Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ acc.addresses,
        Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p
  | 0, _, _, _, _, h, _, _ => by simp [loopAccesses] at h
  | rem + 1, idx, acc, hsum, hfit, h, p, hp => by
    have hi : idx < buildersCount m a := by omega
    dsimp only [loopAccesses] at h
    split at h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_builder_field m a hfit hi builderWithdrawableEpochOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_builder_field m a hfit hi builderBalanceOffset (by decide) j hj
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | hr
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_builder_field m a hfit hi builderWithdrawableEpochOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_builder_field m a hfit hi builderBalanceOffset (by decide) j hj
        · exact loopAccesses_reads_subset m a rem (idx + 1) acc (by omega) hfit hr p hp
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_builder_field m a hfit hi builderWithdrawableEpochOffset (by decide) j hj
      · exact loopAccesses_reads_subset m a rem (idx + 1) acc (by omega) hfit hr p hp

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [ { write := false, address := addr (a.state + beaconStateSlotOffset), bytes := 8 },
    { write := false, address := addr (a.state + buildersCountOffset a.preset), bytes := 8 },
    { write := false, address := addr (a.state + buildersOffset a.preset), bytes := 8 } ] ++
  loopAccesses m a 0 (buildersCount m a) ++
  [ { write := true, address := addr a.out, bytes := 8 } ]

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (mT : SailMachine) (sT : CPU) (idx : Nat)
    (_hIdx : idx ≤ buildersCount m a)
    (hBoard : ScalarBoard mT) (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hAgree : StateAgrees e.canRead mT sT)
    (hPl : CodePlaced a.preset e.base sT.mem)
    (hMem0 : ∀ p, sT.mem p = m p)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hPc : sT.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hA1 : sT.reg 11#5 = addr a.out)
    (hA14 : sT.reg 14#5 = BitVec.ofNat 64 idx)
    (hRa : sT.reg 1#5 = e.cpu.reg 1#5)
    (hRaEven : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hPres : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hFitOut : Fits a.out 8) (hAlOut : a.out % 8 = 0)
    (hOutRd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q) :
    ∃ mf sf evs,
      SailWalk e.canRead mT sT mf sf evs ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = 0#64 ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 idx) p) ∧
      (evs.flatMap Event.accesses) = [{ write := true, address := addr a.out, bytes := 8 }] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = 3 := by
  have hWinOut : RAMWindow (sT.reg 11#5) 8 :=
    hA1 ▸ ramWindow_8_of_pointwise hRamAll a.out hFitOut hOutRd
  have hAlOutS : (sT.reg 11#5).toNat % 8 = 0 := by
    rw [hA1]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hFitOut; omega : a.out < 2 ^ 64), hAlOut]
  have hPre_sd : tailOff a.preset % 2 = 0 ∧ tailOff a.preset + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW_sd : lHalf a.preset (tailOff a.preset) = 0xe198#16 := by
    cases a.preset <;> simp [tailOff, loopOff] <;> first | exact mh_44 | exact nh_40
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_csd a.preset mT sT e.base (tailOff a.preset) hPre_sd.2 hPre_sd.1 hW_sd
      hBoard hAgree hPl hHim hPc hWinOut hAlOutS
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sT iCsd := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = { cpuAdvance sT 2 with mem := store64Mem sT.mem (sT.reg 11#5) (sT.reg 14#5) } := by
    rw [hs1]; exact cpuStep_csd sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 2) := by
    rw [hs1_cpu, cpuAdvance, hPc]; exact pc_step e.base (tailOff a.preset) 2
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuAdvance]; exact hRa
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_cpu, cpuAdvance]; exact hPres r hr
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_mem : s1.mem = store64Mem sT.mem (addr a.out) (BitVec.ofNat 64 idx) := by
    rw [hs1_cpu, hA1, hA14]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by
    rw [hs1_mem]; exact codePlaced_store64 hPl a.out (BitVec.ofNat 64 idx) hApart hFitOut
  -- Step 2: c.li a0, 0
  have hPre_li : (tailOff a.preset + 2) % 2 = 0 ∧ (tailOff a.preset + 2) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW_li : lHalf a.preset (tailOff a.preset + 2) = 0x4501#16 := by
    cases a.preset <;> simp [tailOff, loopOff] <;> first | exact mh_46 | exact nh_42
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_c_li a.preset m1 s1 e.base (tailOff a.preset + 2) hPre_li.2 hPre_li.1 0x4501#16 hW_li (by decide)
      0#6 10#5 (dec_li0 m1 hb1) hb1 hag1 hs1_pl hHim hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLi0 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 10#5 0#64 := by
    rw [hs2]; exact cpuStep_cli 0#6 10#5 s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base (tailOff a.preset + 2) 2
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
  have hs2_ra_even : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_ra]; exact hRaEven
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance]
    exact hs1_pres r hr
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
  have hs2_a0 : s2.reg 10#5 = 0#64 := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide)]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  -- Step 3: c.jr ra
  have hPre_ret : (tailOff a.preset + 4) % 2 = 0 ∧ (tailOff a.preset + 4) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW_ret : lHalf a.preset (tailOff a.preset + 4) = 0x8082#16 := by
    cases a.preset <;> simp [tailOff, loopOff] <;> first | exact mh_48 | exact nh_44
  obtain ⟨m3, hstep3, _, hag3⟩ :=
    step_ret a.preset m2 s2 e.base (tailOff a.preset + 4) hPre_ret.2 hPre_ret.1 hW_ret
      hb2 hag2 hs2_pl hHim hs2_pc hs2_ra_even
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iRet := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = { s2 with pc := s2.reg 1#5 &&& ~~~(1 : Addr) } := by
    rw [hs3]; exact cpuStep_ret s2
  have hs3_pc : s3.pc = e.cpu.reg 1#5 := by
    rw [hs3_cpu, hs2_ra]; exact mask1_eq_of_even _ hRaEven
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_cpu]; exact hs2_pres r hr
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
  have hs3_a0 : s3.reg 10#5 = 0#64 := by rw [hs3_cpu]; exact hs2_a0
  have hs3_mem : ∀ p, s3.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 idx) p := by
    intro p
    have hst_eq : sT.mem = m := funext hMem0
    rw [hs3_cpu, hs2_mem, hs1_mem, hst_eq]
  have hwalk : SailWalk e.canRead mT sT m3 s3
      [⟨sT.pc, sT.reg 2#5, dataAccessesAt sT iCsd, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLi0, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iRet, none⟩] :=
    .step rfl hstep1 hs1 hag1
      (.step rfl hstep2 hs2 hag2
        (.last rfl hstep3 hs3 hag3))
  refine ⟨m3, s3, _, hwalk, hs3_pc, hs3_sp, hs3_pres, hs3_a0, hs3_mem, ?_, ?_, ?_, rfl⟩
  · have hsp1 : sT.reg 11#5 = addr a.out := hA1
    simp [dataAccessesAt, hsp1]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hPres 2 (by simp [lp64dPreservedRegs])
    · exact hs1_sp
    · exact hs2_sp
  · simp [Contract.calls]

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (_hBoard0 : ScalarBoard e.sail) (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q) :
    ∀ rem idx mL sL, idx + rem = buildersCount m a →
      ScalarBoard mL →
      StateAgrees e.canRead mL sL →
      CodePlaced a.preset e.base sL.mem →
      (∀ p, sL.mem p = m p) →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      sL.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) →
      sL.reg 11#5 = addr a.out →
      sL.reg 12#5 = addr (builderAddr m a idx) →
      sL.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) →
      sL.reg 14#5 = BitVec.ofNat 64 idx →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead mL sL mf sf evs ∧
        sf.pc = e.cpu.reg 1#5 ∧
        sf.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (findRem m a idx rem)) p) ∧
        (evs.flatMap Event.accesses) =
          loopAccesses m a idx rem ++ [{ write := true, address := addr a.out, bytes := 8 }] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.calls e evs = [] ∧
        evs.length = loopSteps m a idx rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx mL sL hsum hbL hagL hplL hmemL hpcL hraL h5L h11L h12L h13L h14L hpresL
    have hidx_eq : idx = buildersCount m a := by omega
    have hcnt_lt : buildersCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hidx_lt : idx < 2 ^ 64 := by omega
    have hPre0 : loopOff a.preset % 2 = 0 ∧ loopOff a.preset + 4 ≤ presetTextBytes a.preset := by
      cases a.preset <;> decide
    have hW0 : lWord a.preset (loopOff a.preset) = 0x00d77e63#32 := by
      cases a.preset <;> simp [loopOff] <;> first | exact mw_28 | exact nw_24
    have hNR0 : isRVC (lHalf a.preset (loopOff a.preset)) = false := by
      cases a.preset <;> decide
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_bgeu a.preset mL sL e.base (loopOff a.preset) hPre0.2 hPre0.1 hW0 hNR0
        hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iBgeu := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hcond : (sL.reg 13#5).toNat ≤ (sL.reg 14#5).toNat := by
      rw [h13L, h14L, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt hidx_lt]
      omega
    have hs1_cpu : s1 = { sL with pc := sL.pc + 28#64 } := by
      rw [hs1, cpuStep_bgeu]; simp only [hcond, ↓reduceIte]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs1_cpu, hpcL, show (28#64 : Addr) = BitVec.ofNat 64 0x1c from rfl]
      exact pc_step e.base (loopOff a.preset) 0x1c
    have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.1
    have hal_out : a.out % 8 = 0 := hEnt.2.2.2.2.2.1
    have hOutRd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
      (hAdm.1.2.writePerm _ (within_out a hfit_out j hj)).1
    obtain ⟨mf, sf, evs_t, hwalk_t, hsf_pc, hsf_sp, hsf_pres, hsf_a0, hsf_mem, hacc_t, hsp_t, hcalls_t, hlen_t⟩ :=
      tail_eval e m a m1 s1 idx (by omega) hb1 hRamAll hag1
        (by rw [hs1_cpu]; exact hplL) (by intro p; rw [hs1_cpu]; exact hmemL p)
        hHim hs1_pc (by rw [hs1_cpu]; exact h11L) (by rw [hs1_cpu]; exact h14L)
        (by rw [hs1_cpu]; exact hraL) hAdm.1.2.raEven
        (fun r hr => by rw [hs1_cpu]; exact hpresL r hr) hfit_out hal_out hOutRd hApart
    refine ⟨mf, sf, ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBgeu, none⟩ :: evs_t,
      .step rfl hstep1 hs1 hag1 hwalk_t, hsf_pc, hsf_sp, hsf_pres, hsf_a0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [findRem] using hsf_mem
    · simp [loopAccesses, dataAccessesAt, hacc_t]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact hpresL 2 (by simp [lp64dPreservedRegs])
      · exact hsp_t ev hev'
    · simpa [Contract.calls] using hcalls_t
    · simp [loopSteps, hlen_t]
  | succ rem ih =>
    intro idx mL sL hsum hbL hagL hplL hmemL hpcL hraL h5L h11L h12L h13L h14L hpresL
    have hi : idx < buildersCount m a := by omega
    have hcnt_lt : buildersCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hidx_lt : idx < 2 ^ 64 := by omega
    have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
      hEnt.2.2.2.2.1
    have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
    have hst_al : a.state % 8 = 0 := hEnt.1
    have hpart_al : buildersPartOffset m a % 8 = 0 := hEnt.2.2.1
    have hepoch_lt : currentEpoch m a < 2 ^ 64 := by
      unfold currentEpoch
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (SailData.Mem.u64At_lt m _)
    have hwe_lt : builderWithdrawableEpoch m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hbal_lt : builderBalance m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    -- Step 1: bgeu a4, a3, +28 (not taken since idx < buildersCount)
    have hPre0 : loopOff a.preset % 2 = 0 ∧ loopOff a.preset + 4 ≤ presetTextBytes a.preset := by
      cases a.preset <;> decide
    have hW0 : lWord a.preset (loopOff a.preset) = 0x00d77e63#32 := by
      cases a.preset <;> simp [loopOff] <;> first | exact mw_28 | exact nw_24
    have hNR0 : isRVC (lHalf a.preset (loopOff a.preset)) = false := by
      cases a.preset <;> decide
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_bgeu a.preset mL sL e.base (loopOff a.preset) hPre0.2 hPre0.1 hW0 hNR0
        hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iBgeu := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hnot_ge : ¬((sL.reg 13#5).toNat ≤ (sL.reg 14#5).toNat) := by
      rw [h13L, h14L, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt hidx_lt]
      omega
    have hs1_cpu : s1 = cpuAdvance sL 4 := by
      rw [hs1, cpuStep_bgeu]; simp only [hnot_ge, ↓reduceIte]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 4) := by
      rw [hs1_cpu, cpuAdvance, hpcL]; exact pc_step e.base (loopOff a.preset) 4
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]; rfl
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs1_cpu]; exact hpresL r hr
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu]; exact hraL
    have hs1_5 : s1.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs1_cpu]; exact h5L
    have hs1_11 : s1.reg 11#5 = addr a.out := by rw [hs1_cpu]; exact h11L
    have hs1_12 : s1.reg 12#5 = addr (builderAddr m a idx) := by rw [hs1_cpu]; exact h12L
    have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs1_cpu]; exact h13L
    have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 idx := by rw [hs1_cpu]; exact h14L
    -- Step 2: ld t1, 0x58(a2)
    have hea_we_nat : builderAddr m a idx + builderWithdrawableEpochOffset < 2 ^ 64 := by
      have : builderMemBytes * (idx + 1) ≤ builderMemBytes * buildersCount m a :=
        Nat.mul_le_mul_left builderMemBytes hi
      rw [Nat.mul_succ] at this
      unfold Fits at hfit_part
      unfold builderAddr builderWithdrawableEpochOffset builderMemBytes at *
      omega
    have hea_we : s1.reg 12#5 + (0x058#12 : BitVec 12).signExtend 64 =
        addr (builderAddr m a idx + builderWithdrawableEpochOffset) := by
      rw [hs1_12, show ((0x058#12 : BitVec 12).signExtend 64) =
          BitVec.ofNat 64 builderWithdrawableEpochOffset from rfl]
      exact addr_add_nat _ _ hea_we_nat
    have hfit_we : Fits (builderAddr m a idx + builderWithdrawableEpochOffset) 8 := by
      have : builderMemBytes * (idx + 1) ≤ builderMemBytes * buildersCount m a :=
        Nat.mul_le_mul_left builderMemBytes hi
      rw [Nat.mul_succ] at this
      unfold Fits at hfit_part ⊢
      unfold builderAddr builderWithdrawableEpochOffset builderMemBytes at *
      omega
    have hal_we : (builderAddr m a idx + builderWithdrawableEpochOffset) % 8 = 0 := by
      unfold builderAddr builderWithdrawableEpochOffset builderMemBytes
      omega
    have hwe_rd : ∀ j < 8,
        e.canRead (addr (builderAddr m a idx + builderWithdrawableEpochOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hAdm.1.2.readPerm _
        (Or.inr (within_builder_field m a hfit_part hi builderWithdrawableEpochOffset (by decide) j hj))
    have hwe_win : RAMWindow (addr (builderAddr m a idx + builderWithdrawableEpochOffset)) 8 :=
      ramWindow_8_of_pointwise hRamAll _ hfit_we hwe_rd
    have hwe_span : canReadSpan e.canRead (addr (builderAddr m a idx + builderWithdrawableEpochOffset)) 8 = true :=
      canReadSpan_of_all _ 8 hwe_rd
    have hPre1 : (loopOff a.preset + 4) % 2 = 0 ∧ (loopOff a.preset + 4) + 4 ≤ presetTextBytes a.preset := by
      cases a.preset <;> decide
    have hW1 : lWord a.preset (loopOff a.preset + 4) = 0x05863303#32 := by
      cases a.preset <;> simp [loopOff] <;> first | exact mw_2c | exact nw_28
    have hNR1 : isRVC (lHalf a.preset (loopOff a.preset + 4)) = false := by
      cases a.preset <;> decide
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_i_ld_off a.preset m1 s1 e.base (loopOff a.preset + 4) hPre1.2 hPre1.1 0x05863303#32 hW1 hNR1
        0x058#12 12#5 6#5 (dec_ldEpoch m1 hb1) hb1 hag1 hs1_pl hHim hs1_pc
        (builderAddr m a idx + builderWithdrawableEpochOffset) hea_we hfit_we hal_we hwe_win hwe_span
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLdEpoch := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5
        (read64Mem s1.mem (s1.reg 12#5 + (0x058#12 : BitVec 12).signExtend 64)) := by
      rw [hs2]; exact cpuStep_ld 0x058#12 12#5 6#5 s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 8) := by
      rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base (loopOff a.preset + 4) 4
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance]
      exact hs1_pres r hr
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
    have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_5
    have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (builderWithdrawableEpoch m a idx) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hea_we]
      have hmem1 : s1.mem = m := funext (fun p => by rw [hs1_mem]; exact hmemL p)
      rw [hmem1]
      exact read64Mem_eq_ofNat_u64At m _ hfit_we
    have hs2_11 : s2.reg 11#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr (builderAddr m a idx) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_12
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_13
    have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 idx := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_14
    -- Step 3: bltu t0, t1, +12 (skip if currentEpoch < builderWithdrawableEpoch)
    have hPre2 : (loopOff a.preset + 8) % 2 = 0 ∧ (loopOff a.preset + 8) + 4 ≤ presetTextBytes a.preset := by
      cases a.preset <;> decide
    have hW2 : lWord a.preset (loopOff a.preset + 8) = 0x0062e663#32 := by
      cases a.preset <;> simp [loopOff] <;> first | exact mw_30 | exact nw_2c
    have hNR2 : isRVC (lHalf a.preset (loopOff a.preset + 8)) = false := by
      cases a.preset <;> decide
    obtain ⟨m3, hstep3, hb3, hag3⟩ :=
      step_bltu a.preset m2 s2 e.base (loopOff a.preset + 8) hPre2.2 (by cases a.preset <;> decide) hPre2.1 hW2 hNR2
        hb2 hag2 hs2_pl hHim hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iBltu := ⟨_, rfl⟩
    rw [← hs3] at hag3
    by_cases hwe_le : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · -- Not taken: currentEpoch >= withdrawableEpoch -> fall through to +0x0c
      have hnot_lt : ¬((s2.reg 5#5).toNat < (s2.reg 6#5).toNat) := by
        rw [hs2_5, hs2_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hepoch_lt, Nat.mod_eq_of_lt hwe_lt]
        omega
      have hs3_cpu : s3 = cpuAdvance s2 4 := by rw [hs3, cpuStep_bltu]; simp only [hnot_lt, ↓reduceIte]; rfl
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 12) := by
        rw [hs3_cpu, cpuAdvance, hs2_pc]; exact pc_step e.base (loopOff a.preset + 8) 4
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
      have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs3_cpu]; exact hs2_pres r hr
      have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_cpu]; exact hs2_ra
      have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs3_cpu]; exact hs2_5
      have hs3_11 : s3.reg 11#5 = addr a.out := by rw [hs3_cpu]; exact hs2_11
      have hs3_12 : s3.reg 12#5 = addr (builderAddr m a idx) := by rw [hs3_cpu]; exact hs2_12
      have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs3_cpu]; exact hs2_13
      have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 idx := by rw [hs3_cpu]; exact hs2_14
      -- Step 4: ld t1, 0x48(a2)
      have hea_bal_nat : builderAddr m a idx + builderBalanceOffset < 2 ^ 64 := by
        have : builderMemBytes * (idx + 1) ≤ builderMemBytes * buildersCount m a :=
          Nat.mul_le_mul_left builderMemBytes hi
        rw [Nat.mul_succ] at this
        unfold Fits at hfit_part
        unfold builderAddr builderBalanceOffset builderMemBytes at *
        omega
      have hea_bal : s3.reg 12#5 + (0x048#12 : BitVec 12).signExtend 64 =
          addr (builderAddr m a idx + builderBalanceOffset) := by
        rw [hs3_12, show ((0x048#12 : BitVec 12).signExtend 64) =
            BitVec.ofNat 64 builderBalanceOffset from rfl]
        exact addr_add_nat _ _ hea_bal_nat
      have hfit_bal : Fits (builderAddr m a idx + builderBalanceOffset) 8 := by
        have : builderMemBytes * (idx + 1) ≤ builderMemBytes * buildersCount m a :=
          Nat.mul_le_mul_left builderMemBytes hi
        rw [Nat.mul_succ] at this
        unfold Fits at hfit_part ⊢
        unfold builderAddr builderBalanceOffset builderMemBytes at *
        omega
      have hal_bal : (builderAddr m a idx + builderBalanceOffset) % 8 = 0 := by
        unfold builderAddr builderBalanceOffset builderMemBytes
        omega
      have hbal_rd : ∀ j < 8,
          e.canRead (addr (builderAddr m a idx + builderBalanceOffset) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hAdm.1.2.readPerm _
          (Or.inr (within_builder_field m a hfit_part hi builderBalanceOffset (by decide) j hj))
      have hbal_win : RAMWindow (addr (builderAddr m a idx + builderBalanceOffset)) 8 :=
        ramWindow_8_of_pointwise hRamAll _ hfit_bal hbal_rd
      have hbal_span : canReadSpan e.canRead (addr (builderAddr m a idx + builderBalanceOffset)) 8 = true :=
        canReadSpan_of_all _ 8 hbal_rd
      have hPre3 : (loopOff a.preset + 12) % 2 = 0 ∧ (loopOff a.preset + 12) + 4 ≤ presetTextBytes a.preset := by
        cases a.preset <;> decide
      have hW3 : lWord a.preset (loopOff a.preset + 12) = 0x04863303#32 := by
        cases a.preset <;> simp [loopOff] <;> first | exact mw_34 | exact nw_30
      have hNR3 : isRVC (lHalf a.preset (loopOff a.preset + 12)) = false := by
        cases a.preset <;> decide
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_i_ld_off a.preset m3 s3 e.base (loopOff a.preset + 12) hPre3.2 hPre3.1 0x04863303#32 hW3 hNR3
          0x048#12 12#5 6#5 (dec_ldBal m3 hb3) hb3 hag3 hs3_pl hHim hs3_pc
          (builderAddr m a idx + builderBalanceOffset) hea_bal hfit_bal hal_bal hbal_win hbal_span
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLdBal := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 6#5
          (read64Mem s3.mem (s3.reg 12#5 + (0x048#12 : BitVec 12).signExtend 64)) := by
        rw [hs4]; exact cpuStep_ld 0x048#12 12#5 6#5 s3
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 16) := by
        rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base (loopOff a.preset + 12) 4
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
      have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance]
        exact hs3_pres r hr
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
      have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_5
      have hs4_6 : s4.reg 6#5 = BitVec.ofNat 64 (builderBalance m a idx) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hea_bal]
        have hmem3 : s3.mem = m := funext (fun p => by rw [hs3_mem, hs2_mem, hs1_mem]; exact hmemL p)
        rw [hmem3]
        exact read64Mem_eq_ofNat_u64At m _ hfit_bal
      have hs4_11 : s4.reg 11#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_11
      have hs4_12 : s4.reg 12#5 = addr (builderAddr m a idx) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_12
      have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_13
      have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 idx := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_14
      -- Step 5: beq t1, zero, +12
      have hPre4 : (loopOff a.preset + 16) % 2 = 0 ∧ (loopOff a.preset + 16) + 4 ≤ presetTextBytes a.preset := by
        cases a.preset <;> decide
      have hW4 : lWord a.preset (loopOff a.preset + 16) = 0x00030663#32 := by
        cases a.preset <;> simp [loopOff] <;> first | exact mw_38 | exact nw_34
      have hNR4 : isRVC (lHalf a.preset (loopOff a.preset + 16)) = false := by
        cases a.preset <;> decide
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_beq a.preset m4 s4 e.base (loopOff a.preset + 16) hPre4.2 hPre4.1 hW4 hNR4
          hb4 hag4 hs4_pl hHim hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iBeq := ⟨_, rfl⟩
      rw [← hs5] at hag5
      by_cases hbal0 : builderBalance m a idx = 0
      · -- Match! Jump to tailOff
        have heq0 : s4.reg 6#5 = s4.reg 0#5 := by
          have hz : s4.reg 0#5 = 0#64 := by simp [CPU.reg]
          rw [hs4_6, hbal0, hz]
        have hs5_cpu : s5 = { s4 with pc := s4.pc + 12#64 } := by
          rw [hs5, cpuStep_beq]; simp only [heq0, ↓reduceIte]
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
          rw [hs5_cpu, hs4_pc, show (12#64 : Addr) = BitVec.ofNat 64 12 from rfl]
          rw [pc_step, show loopOff a.preset + 16 + 12 = tailOff a.preset from rfl]
        have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.1
        have hal_out : a.out % 8 = 0 := hEnt.2.2.2.2.2.1
        have hOutRd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
          (hAdm.1.2.writePerm _ (within_out a hfit_out j hj)).1
        obtain ⟨mf, sf, evs_t, hwalk_t, hsf_pc, hsf_sp, hsf_pres, hsf_a0, hsf_mem, hacc_t, hsp_t, hcalls_t, hlen_t⟩ :=
          tail_eval e m a m5 s5 idx (by omega) hb5 hRamAll hag5
            (by rw [hs5_cpu]; exact hs4_pl)
            (by intro p; rw [hs5_cpu, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmemL p)
            hHim hs5_pc (by rw [hs5_cpu]; exact hs4_11) (by rw [hs5_cpu]; exact hs4_14)
            (by rw [hs5_cpu]; exact hs4_ra) hAdm.1.2.raEven
            (fun r hr => by rw [hs5_cpu]; exact hs4_pres r hr) hfit_out hal_out hOutRd hApart
        refine ⟨mf, sf,
          ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBgeu, none⟩ ::
          ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdEpoch, none⟩ ::
          ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBltu, none⟩ ::
          ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLdBal, none⟩ ::
          ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iBeq, none⟩ :: evs_t,
          .step rfl hstep1 hs1 hag1
            (.step rfl hstep2 hs2 hag2
              (.step rfl hstep3 hs3 hag3
                (.step rfl hstep4 hs4 hag4
                  (.step rfl hstep5 hs5 hag5 hwalk_t)))),
          hsf_pc, hsf_sp, hsf_pres, hsf_a0, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [findRem, hwe_le, hbal0] using hsf_mem
        · simp [loopAccesses, hwe_le, hbal0, dataAccessesAt, hacc_t]
          exact ⟨by simpa using hea_we, by simpa using hea_bal⟩
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
          · exact hpresL 2 (by simp [lp64dPreservedRegs])
          · exact hs1_sp
          · exact hs2_sp
          · exact hs3_sp
          · exact hs4_sp
          · exact hsp_t ev hev'
        · simpa [Contract.calls] using hcalls_t
        · simp [loopSteps, hwe_le, hbal0, hlen_t]
      · -- Fall through to +0x14 (addi a2, a2, 0x60; c.addi a4, 1; c.j -26)
        have hne0 : s4.reg 6#5 ≠ s4.reg 0#5 := by
          have hz : s4.reg 0#5 = 0#64 := by simp [CPU.reg]
          rw [hs4_6, hz]
          intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt] at ht
          exact hbal0 (by simpa using ht)
        have hs5_cpu : s5 = cpuAdvance s4 4 := by rw [hs5, cpuStep_beq]; simp only [hne0, ↓reduceIte]; rfl
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
          rw [hs5_cpu, cpuAdvance, hs4_pc]; exact pc_step e.base (loopOff a.preset + 16) 4
        have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
        have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
        have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; rw [hs5_cpu]; exact hs4_pres r hr
        have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
        have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_cpu]; exact hs4_ra
        have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs5_cpu]; exact hs4_5
        have hs5_11 : s5.reg 11#5 = addr a.out := by rw [hs5_cpu]; exact hs4_11
        have hs5_12 : s5.reg 12#5 = addr (builderAddr m a idx) := by rw [hs5_cpu]; exact hs4_12
        have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs5_cpu]; exact hs4_13
        have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 idx := by rw [hs5_cpu]; exact hs4_14
        -- Step 6: addi a2, a2, 0x60
        have hPre5 : (loopOff a.preset + 20) % 2 = 0 ∧ (loopOff a.preset + 20) + 4 ≤ presetTextBytes a.preset := by
          cases a.preset <;> decide
        have hW5 : lWord a.preset (loopOff a.preset + 20) = 0x06060613#32 := by
          cases a.preset <;> simp [loopOff] <;> first | exact mw_3c | exact nw_38
        have hNR5 : isRVC (lHalf a.preset (loopOff a.preset + 20)) = false := by
          cases a.preset <;> decide
        obtain ⟨m6, hstep6, hb6, hag6⟩ :=
          step_i_addi a.preset m5 s5 e.base (loopOff a.preset + 20) hPre5.2 hPre5.1 0x06060613#32 hW5 hNR5
            0x060#12 12#5 12#5 (dec_addi12 m5 hb5) hb5 hag5 hs5_pl hHim hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iAddi12 := ⟨_, rfl⟩
        rw [← hs6] at hag6
        have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 12#5 (s5.reg 12#5 + 0x60#64) := by
          rw [hs6]; exact cpuStep_addi 0x060#12 12#5 12#5 s5
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 24) := by
          rw [hs6_cpu, cpuPut_pc, cpuAdvance, hs5_pc]; exact pc_step e.base (loopOff a.preset + 20) 4
        have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu, cpuPut_mem]; rfl
        have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
        have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          have hne := lp64d_preserved_ne hr
          rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]
          exact hs5_pres r hr
        have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := hs6_pres 2 (by simp [lp64dPreservedRegs])
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_ra
        have hs6_5 : s6.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_5
        have hs6_11 : s6.reg 11#5 = addr a.out := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_11
        have hs6_12 : s6.reg 12#5 = addr (builderAddr m a (idx + 1)) := by
          rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hs5_12]
          unfold builderAddr builderMemBytes
          simp only [addr, Lantern.Reference.addr]
          rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl]
          rw [← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_13
        have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 idx := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_14
        -- Step 7: c.addi a4, 1
        have hPre6 : (loopOff a.preset + 24) % 2 = 0 ∧ (loopOff a.preset + 24) + 2 ≤ presetTextBytes a.preset := by
          cases a.preset <;> decide
        have hW6 : lHalf a.preset (loopOff a.preset + 24) = 0x0705#16 := by
          cases a.preset <;> simp [loopOff] <;> first | exact mh_40 | exact nh_3c
        obtain ⟨m7, hstep7, hb7, hag7⟩ :=
          step_c_addi14 a.preset m6 s6 e.base (loopOff a.preset + 24) hPre6.2 hPre6.1 hW6
            hb6 hag6 hs6_pl hHim hs6_pc
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCaddi14 := ⟨_, rfl⟩
        rw [← hs7] at hag7
        have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 14#5 (s6.reg 14#5 + 1#64) := by
          rw [hs7]; exact cpuStep_caddi14 s6
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 26) := by
          rw [hs7_cpu, cpuPut_pc, cpuAdvance, hs6_pc]; exact pc_step e.base (loopOff a.preset + 24) 2
        have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu, cpuPut_mem]; rfl
        have hs7_pl : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hs6_pl
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          have hne := lp64d_preserved_ne hr
          rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]
          exact hs6_pres r hr
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := hs7_pres 2 (by simp [lp64dPreservedRegs])
        have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_ra
        have hs7_5 : s7.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_5
        have hs7_11 : s7.reg 11#5 = addr a.out := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_11
        have hs7_12 : s7.reg 12#5 = addr (builderAddr m a (idx + 1)) := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_12
        have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
          rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_13
        have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (idx + 1) := by
          rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_14, ← BitVec.ofNat_add]
        -- Step 8: c.j -26
        have hPre7 : (loopOff a.preset + 26) % 2 = 0 ∧ (loopOff a.preset + 26) + 2 ≤ presetTextBytes a.preset := by
          cases a.preset <;> decide
        have hW7 : lHalf a.preset (loopOff a.preset + 26) = 0xb7dd#16 := by
          cases a.preset <;> simp [loopOff] <;> first | exact mh_42 | exact nh_3e
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_cj a.preset m7 s7 e.base (loopOff a.preset + 26) hPre7.2 hPre7.1 hW7
            hb7 hag7 hs7_pl hHim hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCj := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = { s7 with pc := s7.pc + ((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 64 } := by
          rw [hs8]; exact cpuStep_cj s7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
          have hoff : BitVec.ofNat 64 (loopOff a.preset + 26) + (-26#64 : Addr) =
              BitVec.ofNat 64 (loopOff a.preset) := by cases a.preset <;> decide
          rw [hs8_cpu, hs7_pc, show (((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 64 : Addr) = (-26#64 : Addr) from by decide,
            BitVec.add_assoc, hoff]
        have hs8_regs : s8.regs = s7.regs := by rw [hs8_cpu]
        have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by simp only [CPU.reg, hs8_regs]
        obtain ⟨mf, sf, evs_r, hwalk_r, hsf_pc, hsf_sp, hsf_pres, hsf_a0, hsf_mem, hacc_r, hsp_r, hcalls_r, hlen_r⟩ :=
          ih (idx + 1) m8 s8 (by omega) hb8 hag8
            (by rw [hs8_cpu]; exact hs7_pl)
            (by intro p; rw [hs8_cpu, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmemL p)
            hs8_pc (by rw [hs8_reg, hs7_ra]) (by rw [hs8_reg, hs7_5])
            (by rw [hs8_reg, hs7_11]) (by rw [hs8_reg, hs7_12])
            (by rw [hs8_reg, hs7_13]) (by rw [hs8_reg, hs7_14])
            (fun r hr => by rw [hs8_reg]; exact hs7_pres r hr)
        refine ⟨mf, sf,
          ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBgeu, none⟩ ::
          ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdEpoch, none⟩ ::
          ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBltu, none⟩ ::
          ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLdBal, none⟩ ::
          ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iBeq, none⟩ ::
          ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iAddi12, none⟩ ::
          ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCaddi14, none⟩ ::
          ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCj, none⟩ :: evs_r,
          .step rfl hstep1 hs1 hag1
            (.step rfl hstep2 hs2 hag2
              (.step rfl hstep3 hs3 hag3
                (.step rfl hstep4 hs4 hag4
                  (.step rfl hstep5 hs5 hag5
                    (.step rfl hstep6 hs6 hag6
                      (.step rfl hstep7 hs7 hag7
                        (.step rfl hstep8 hs8 hag8 hwalk_r))))))),
          hsf_pc, hsf_sp, hsf_pres, hsf_a0, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [findRem, hwe_le, hbal0] using hsf_mem
        · simp [loopAccesses, hwe_le, hbal0, dataAccessesAt, hacc_r]
          exact ⟨by simpa using hea_we, by simpa using hea_bal⟩
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
          · exact hpresL 2 (by simp [lp64dPreservedRegs])
          · exact hs1_sp
          · exact hs2_sp
          · exact hs3_sp
          · exact hs4_sp
          · exact hs5_sp
          · exact hs6_sp
          · exact hs7_sp
          · exact hsp_r ev hev'
        · simpa [Contract.calls] using hcalls_r
        · simp [loopSteps, hwe_le, hbal0, hlen_r]; omega
    · -- Taken bltu: currentEpoch < withdrawableEpoch -> jump to +0x14
      have hlt : (s2.reg 5#5).toNat < (s2.reg 6#5).toNat := by
        rw [hs2_5, hs2_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hepoch_lt, Nat.mod_eq_of_lt hwe_lt]
        omega
      have hs3_cpu : s3 = { s2 with pc := s2.pc + 12#64 } := by rw [hs3, cpuStep_bltu]; simp only [hlt, ↓reduceIte]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
        rw [hs3_cpu, hs2_pc, show (12#64 : Addr) = BitVec.ofNat 64 12 from rfl, pc_step]
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]
      have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs3_cpu]; exact hs2_pres r hr
      have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_cpu]; exact hs2_ra
      have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs3_cpu]; exact hs2_5
      have hs3_11 : s3.reg 11#5 = addr a.out := by rw [hs3_cpu]; exact hs2_11
      have hs3_12 : s3.reg 12#5 = addr (builderAddr m a idx) := by rw [hs3_cpu]; exact hs2_12
      have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs3_cpu]; exact hs2_13
      have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 idx := by rw [hs3_cpu]; exact hs2_14
      -- Step 4: addi a2, a2, 0x60
      have hPre3 : (loopOff a.preset + 20) % 2 = 0 ∧ (loopOff a.preset + 20) + 4 ≤ presetTextBytes a.preset := by
        cases a.preset <;> decide
      have hW3 : lWord a.preset (loopOff a.preset + 20) = 0x06060613#32 := by
        cases a.preset <;> simp [loopOff] <;> first | exact mw_3c | exact nw_38
      have hNR3 : isRVC (lHalf a.preset (loopOff a.preset + 20)) = false := by
        cases a.preset <;> decide
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_i_addi a.preset m3 s3 e.base (loopOff a.preset + 20) hPre3.2 hPre3.1 0x06060613#32 hW3 hNR3
          0x060#12 12#5 12#5 (dec_addi12 m3 hb3) hb3 hag3 hs3_pl hHim hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iAddi12 := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 12#5 (s3.reg 12#5 + 0x60#64) := by
        rw [hs4]; exact cpuStep_addi 0x060#12 12#5 12#5 s3
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 24) := by
        rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base (loopOff a.preset + 20) 4
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
      have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]
        exact hs3_pres r hr
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
      have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_5
      have hs4_11 : s4.reg 11#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_11
      have hs4_12 : s4.reg 12#5 = addr (builderAddr m a (idx + 1)) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_12]
        unfold builderAddr builderMemBytes
        simp only [addr, Lantern.Reference.addr]
        rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl]
        rw [← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_13
      have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 idx := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_14
      -- Step 5: c.addi a4, 1
      have hPre4 : (loopOff a.preset + 24) % 2 = 0 ∧ (loopOff a.preset + 24) + 2 ≤ presetTextBytes a.preset := by
        cases a.preset <;> decide
      have hW4 : lHalf a.preset (loopOff a.preset + 24) = 0x0705#16 := by
        cases a.preset <;> simp [loopOff] <;> first | exact mh_40 | exact nh_3c
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_addi14 a.preset m4 s4 e.base (loopOff a.preset + 24) hPre4.2 hPre4.1 hW4
          hb4 hag4 hs4_pl hHim hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCaddi14 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 14#5 (s4.reg 14#5 + 1#64) := by
        rw [hs5]; exact cpuStep_caddi14 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 26) := by
        rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base (loopOff a.preset + 24) 2
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
      have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]
        exact hs4_pres r hr
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
      have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_5
      have hs5_11 : s5.reg 11#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_11
      have hs5_12 : s5.reg 12#5 = addr (builderAddr m a (idx + 1)) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_12
      have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_13
      have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (idx + 1) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_14, ← BitVec.ofNat_add]
      -- Step 6: c.j -26
      have hPre5 : (loopOff a.preset + 26) % 2 = 0 ∧ (loopOff a.preset + 26) + 2 ≤ presetTextBytes a.preset := by
        cases a.preset <;> decide
      have hW5 : lHalf a.preset (loopOff a.preset + 26) = 0xb7dd#16 := by
        cases a.preset <;> simp [loopOff] <;> first | exact mh_42 | exact nh_3e
      obtain ⟨m6, hstep6, hb6, hag6⟩ :=
        step_cj a.preset m5 s5 e.base (loopOff a.preset + 26) hPre5.2 hPre5.1 hW5
          hb5 hag5 hs5_pl hHim hs5_pc
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCj := ⟨_, rfl⟩
      rw [← hs6] at hag6
      have hs6_cpu : s6 = { s5 with pc := s5.pc + ((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 64 } := by
        rw [hs6]; exact cpuStep_cj s5
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
        have hoff : BitVec.ofNat 64 (loopOff a.preset + 26) + (-26#64 : Addr) =
            BitVec.ofNat 64 (loopOff a.preset) := by cases a.preset <;> decide
        rw [hs6_cpu, hs5_pc, show (((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 64 : Addr) = (-26#64 : Addr) from by decide,
          BitVec.add_assoc, hoff]
      have hs6_regs : s6.regs = s5.regs := by rw [hs6_cpu]
      have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by simp only [CPU.reg, hs6_regs]
      obtain ⟨mf, sf, evs_r, hwalk_r, hsf_pc, hsf_sp, hsf_pres, hsf_a0, hsf_mem, hacc_r, hsp_r, hcalls_r, hlen_r⟩ :=
        ih (idx + 1) m6 s6 (by omega) hb6 hag6
          (by rw [hs6_cpu]; exact hs5_pl)
          (by intro p; rw [hs6_cpu, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmemL p)
          hs6_pc (by rw [hs6_reg, hs5_ra]) (by rw [hs6_reg, hs5_5])
          (by rw [hs6_reg, hs5_11]) (by rw [hs6_reg, hs5_12])
          (by rw [hs6_reg, hs5_13]) (by rw [hs6_reg, hs5_14])
          (fun r hr => by rw [hs6_reg]; exact hs5_pres r hr)
      refine ⟨mf, sf,
        ⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBgeu, none⟩ ::
        ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdEpoch, none⟩ ::
        ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBltu, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iAddi12, none⟩ ::
        ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCaddi14, none⟩ ::
        ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iCj, none⟩ :: evs_r,
        .step rfl hstep1 hs1 hag1
          (.step rfl hstep2 hs2 hag2
            (.step rfl hstep3 hs3 hag3
              (.step rfl hstep4 hs4 hag4
                (.step rfl hstep5 hs5 hag5
                  (.step rfl hstep6 hs6 hag6 hwalk_r))))),
        hsf_pc, hsf_sp, hsf_pres, hsf_a0, ?_, ?_, ?_, ?_, ?_⟩
      · have hcondF : ¬(builderWithdrawableEpoch m a idx ≤ currentEpoch m a ∧ builderBalance m a idx = 0) :=
          fun h => hwe_le h.1
        simpa [findRem, hcondF] using hsf_mem
      · simp [loopAccesses, hwe_le, dataAccessesAt, hacc_r]
        simpa using hea_we
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact hpresL 2 (by simp [lp64dPreservedRegs])
        · exact hs1_sp
        · exact hs2_sp
        · exact hs3_sp
        · exact hs4_sp
        · exact hs5_sp
        · exact hsp_r ev hev'
      · simpa [Contract.calls] using hcalls_r
      · simp [loopSteps, hwe_le, hlen_r]; omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      (evs.flatMap Event.accesses) = fullAccesses m a ∧
      evs.length = 12 + loopSteps m a 0 (buildersCount m a) ∧
      Contract.calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.cpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (f.cpu.reg 10#5).toNat = Status.OK ∧
      (∀ p, f.cpu.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a)) p) := by
  obtain ⟨⟨_, hAd⟩, v, hvMem, hvp, hImg⟩ := hAdm
  have hbd : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    hImg.2.2.2.1 ▸ hAd.board
  have hboard0 := hbd.1
  have hram0 := hbd.2
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := hImg.2.2.1 ▸ hAd.view
  have hpl0 : CodePlaced a.preset e.base e.cpu.mem := by rw [← hvp]; exact hImg.2.2.2.2.1 ▸ hAd.placed
  have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hvp]; exact hImg.2.2.2.2.2.1 ▸ hAd.imageRead
  have hexecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAd.pc, hImg.2.1]
  have ha10 : e.cpu.reg 10#5 = addr a.state :=
    hAd.argRegs 0 (by simp [argsList, Lantern.Reference.GetIndexForNewBuilder.argsList])
  have ha11 : e.cpu.reg 11#5 = addr a.out :=
    hAd.argRegs 1 (by simp [argsList, Lantern.Reference.GetIndexForNewBuilder.argsList])
  have hst_al : a.state % 8 = 0 := hEnt.1
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hpart_al : buildersPartOffset m a % 8 = 0 := hEnt.2.2.1
  have hpart_ge : beaconStateMinBytes a.preset ≤ buildersPartOffset m a := hEnt.2.2.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hEnt.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.1
  have hApart_img : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := by
    intro q hq hw
    have himg : Contract.image e q := by
      change Within e.base.toNat e.textBytes q
      rw [hImg.1, hvp]; exact hq
    exact hAd.dataApart q hw himg
  have hslot_lt : stateSlot m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hepoch_lt : currentEpoch m a < 2 ^ 64 := by
    unfold currentEpoch; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot_lt
  have hpart_lt : buildersPartOffset m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hcnt_lt : buildersCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  -- Prologue step 0: ld t0, 0x30(a0) (shared offset 0x00 in both presets)
  have hea_slot : e.cpu.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64 =
      addr (a.state + beaconStateSlotOffset) := by
    rw [ha10, show ((0x030#12 : BitVec 12).signExtend 64) = BitVec.ofNat 64 beaconStateSlotOffset from rfl]
    exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := slot_offset_fits a.preset; omega)
  have hfit_slot : Fits (a.state + beaconStateSlotOffset) 8 := by
    unfold Fits at hfit_st ⊢; have := slot_offset_fits a.preset; omega
  have hal_slot : (a.state + beaconStateSlotOffset) % 8 = 0 := by
    unfold beaconStateSlotOffset; omega
  have hslot_rd : ∀ j < 8, e.canRead (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAd.readPerm _ (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (slot_offset_fits a.preset) j hj))
  have hslot_win : RAMWindow (addr (a.state + beaconStateSlotOffset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_slot hslot_rd
  have hslot_span : canReadSpan e.canRead (addr (a.state + beaconStateSlotOffset)) 8 = true :=
    canReadSpan_of_all _ 8 hslot_rd
  have hW_00 : lWord a.preset 0x00 = 0x03053283#32 := by
    cases a.preset <;> first | exact mw_00 | exact nw_00
  have hNR_00 : isRVC (lHalf a.preset 0x00) = false := by
    cases a.preset <;> decide
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_i_ld_off a.preset e.sail e.cpu e.base 0 (by cases a.preset <;> decide) (by decide)
      0x03053283#32 hW_00 hNR_00 0x030#12 10#5 5#5 (dec_ldSlot e.sail hboard0) hboard0 hagree0 hpl0 him0 hpc0
      (a.state + beaconStateSlotOffset) hea_slot hfit_slot hal_slot hslot_win hslot_span
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iLdSlot := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 4) 5#5
      (read64Mem e.cpu.mem (e.cpu.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64)) := by
    rw [hs1]; exact cpuStep_ld 0x030#12 10#5 5#5 e.cpu
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_cpu, cpuPut_pc, cpuAdvance, hpc0]; exact pc_step e.base 0 4
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu, cpuPut_mem]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl0
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; rfl
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance]; rfl
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact ha10
  have hs1_11 : s1.reg 11#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact ha11
  have hs1_5 : s1.reg 5#5 = BitVec.ofNat 64 (stateSlot m a) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), hea_slot]
    have hm : e.cpu.mem = m := funext hAd.memory
    rw [hm]
    exact read64Mem_eq_ofNat_u64At m _ hfit_slot
  -- Prologue step 1..11 branch by preset (mainnet vs minimal)
  have hpro : ∃ mL sL pfxEvs,
      (∀ mf sf restEvs,
        SailWalk e.canRead mL sL mf sf restEvs →
        SailWalk e.canRead e.sail e.cpu mf sf (pfxEvs ++ restEvs)) ∧
      ScalarBoard mL ∧ StateAgrees e.canRead mL sL ∧ CodePlaced a.preset e.base sL.mem ∧
      (∀ p, sL.mem p = m p) ∧
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sL.reg 1#5 = e.cpu.reg 1#5 ∧
      sL.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
      sL.reg 11#5 = addr a.out ∧
      sL.reg 12#5 = addr (builderAddr m a 0) ∧
      sL.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) ∧
      sL.reg 14#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (pfxEvs.flatMap Event.accesses) =
        [ { write := false, address := addr (a.state + beaconStateSlotOffset), bytes := 8 },
          { write := false, address := addr (a.state + buildersCountOffset a.preset), bytes := 8 },
          { write := false, address := addr (a.state + buildersOffset a.preset), bytes := 8 } ] ∧
      (∀ ev ∈ pfxEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e pfxEvs = [] ∧
      pfxEvs.length = 12 := by
    cases hp : a.preset
    · -- Mainnet prologue (steps 1..11)
      have hfit_cnt : Fits (a.state + buildersCountOffset .mainnet) 8 := by
        simpa [hp] using fits_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset)
      have hal_cnt : (a.state + buildersCountOffset .mainnet) % 8 = 0 := by
        dsimp only [buildersCountOffset, buildersOffset]; omega
      have hcnt_rd : ∀ j < 8, e.canRead (addr (a.state + buildersCountOffset .mainnet) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hAd.readPerm _ (Or.inl (by
          have hw := within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj
          simpa [hp] using hw))
      have hcnt_win : RAMWindow (addr (a.state + buildersCountOffset .mainnet)) 8 :=
        ramWindow_8_of_pointwise hram0 _ hfit_cnt hcnt_rd
      have hcnt_span : canReadSpan e.canRead (addr (a.state + buildersCountOffset .mainnet)) 8 = true :=
        canReadSpan_of_all _ 8 hcnt_rd
      have hfit_ptr : Fits (a.state + buildersOffset .mainnet) 8 := by
        simpa [hp] using fits_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset)
      have hal_ptr : (a.state + buildersOffset .mainnet) % 8 = 0 := by
        dsimp only [buildersOffset]; omega
      have hptr_rd : ∀ j < 8, e.canRead (addr (a.state + buildersOffset .mainnet) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hAd.readPerm _ (Or.inl (by
          have hw := within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj
          simpa [hp] using hw))
      have hptr_win : RAMWindow (addr (a.state + buildersOffset .mainnet)) 8 :=
        ramWindow_8_of_pointwise hram0 _ hfit_ptr hptr_rd
      have hptr_span : canReadSpan e.canRead (addr (a.state + buildersOffset .mainnet)) 8 = true :=
        canReadSpan_of_all _ 8 hptr_rd
      -- 1: srli t0, t0, 5
      obtain ⟨m2, hstep2, hb2, hag2⟩ :=
        step_i_srli .mainnet m1 s1 e.base 4 (by decide) (by decide) 0x0052d293#32 mw_04 (by decide)
          5#6 5#5 5#5 (dec_srli5 m1 hb1) hb1 hag1 (hp ▸ hs1_pl) (hp ▸ him0) hs1_pc
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iSrli 5#6) := ⟨_, rfl⟩
      rw [← hs2] at hag2
      have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 5#5 (s1.reg 5#5 >>> 5) := by
        rw [hs2]; exact cpuStep_srli 5#6 5#5 5#5 s1
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
        rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base 4 4
      have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
      have hs2_pl : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ (hp ▸ hs1_pl)
      have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
      have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance]; exact hs1_pres r hr
      have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
      have hs2_10 : s2.reg 10#5 = addr a.state := by
        rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_10
      have hs2_11 : s2.reg 11#5 = addr a.out := by
        rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_11
      have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hepoch_lt, currentEpoch_eq_shift, hp]
        rfl
      -- 2: lui a7, 0x29c
      obtain ⟨m3, hstep3, hb3, hag3⟩ :=
        step_luiM .mainnet m2 s2 e.base 8 (by decide) (by decide) mw_08 (by decide)
          hb2 hag2 hs2_pl (hp ▸ him0) hs2_pc
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLuiM := ⟨_, rfl⟩
      rw [← hs3] at hag3
      have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 17#5 0x29c000#64 := by rw [hs3]; exact cpuStep_luiM s2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0c := by
        rw [hs3_cpu, cpuPut_pc, cpuAdvance, hs2_pc]; exact pc_step e.base 8 4
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu, cpuPut_mem]; rfl
      have hs3_pl : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ hs2_pl
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_ra
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs2_pres r hr
      have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
      have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_5
      have hs3_10 : s3.reg 10#5 = addr a.state := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_10
      have hs3_11 : s3.reg 11#5 = addr a.out := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_11
      have hs3_17 : s3.reg 17#5 = 0x29c000#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
      -- 3: addi a7, a7, 0x500
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_i_addi .mainnet m3 s3 e.base 0x0c (by decide) (by decide) 0x50088893#32 mw_0c (by decide)
          0x500#12 17#5 17#5 (dec_addi_500 m3 hb3) hb3 hag3 hs3_pl (hp ▸ him0) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi17 0x500#12) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 17#5 (s3.reg 17#5 + (0x500#12 : BitVec 12).signExtend 64) := by
        rw [hs4]; exact cpuStep_addi 0x500#12 17#5 17#5 s3
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x10 := by
        rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base 0x0c 4
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
      have hs4_pl : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs3_pres r hr
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
      have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_5
      have hs4_10 : s4.reg 10#5 = addr a.state := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_10
      have hs4_11 : s4.reg 11#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_11
      have hs4_17 : s4.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_17]; decide
      -- 4: c.add a7, a0
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_add .mainnet m4 s4 e.base 0x10 (by decide) (by decide) 0x98aa#16 mh_10 (by decide)
          17#5 10#5 (dec_cadd17 m4 hb4) hb4 hag4 hs4_pl (hp ▸ him0) hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd17 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 (s4.reg 17#5 + s4.reg 10#5) := by
        rw [hs5]; exact cpuStep_cadd 17#5 10#5 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by
        rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base 0x10 2
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
      have hs5_pl : CodePlaced .mainnet e.base s5.mem := hs5_mem ▸ hs4_pl
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs4_pres r hr
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
      have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_5
      have hs5_10 : s5.reg 10#5 = addr a.state := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_10
      have hs5_11 : s5.reg 11#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_11
      have hs5_17 : s5.reg 17#5 = addr (a.state + buildersCountOffset .mainnet) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10]
        simp only [addr, Lantern.Reference.addr]
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      have hea_cnt : s5.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersCountOffset .mainnet) := by
        rw [hs5_17, show ((0#12 : BitVec 12).signExtend 64) = 0#64 from rfl, BitVec.add_zero]
      -- 5: ld a3, 0(a7)
      obtain ⟨m6, hstep6, hb6, hag6⟩ :=
        step_i_ld_off .mainnet m5 s5 e.base 0x12 (by decide) (by decide) 0x0008b683#32 mw_12 (by decide)
          0#12 17#5 13#5 (dec_ld13 m5 hb5) hb5 hag5 hs5_pl (hp ▸ him0) hs5_pc
          (a.state + buildersCountOffset .mainnet) hea_cnt hfit_cnt hal_cnt hcnt_win hcnt_span
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLd13 := ⟨_, rfl⟩
      rw [← hs6] at hag6
      have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 13#5
          (read64Mem s5.mem (s5.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
        rw [hs6]; exact cpuStep_ld 0#12 17#5 13#5 s5
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x16 := by
        rw [hs6_cpu, cpuPut_pc, cpuAdvance, hs5_pc]; exact pc_step e.base 0x12 4
      have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu, cpuPut_mem]; rfl
      have hs6_pl : CodePlaced .mainnet e.base s6.mem := hs6_mem ▸ hs5_pl
      have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_ra
      have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs5_pres r hr
      have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := hs6_pres 2 (by simp [lp64dPreservedRegs])
      have hs6_5 : s6.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_5
      have hs6_10 : s6.reg 10#5 = addr a.state := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_10
      have hs6_11 : s6.reg 11#5 = addr a.out := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_11
      have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hea_cnt]
        have hm5 : s5.mem = m := funext (fun p => by
          rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hAd.memory p)
        rw [hm5, ← hp]
        exact read64Mem_eq_ofNat_u64At m _ (by rw [hp]; exact hfit_cnt)
      -- 6: lui a7, 0x29c
      obtain ⟨m7, hstep7, hb7, hag7⟩ :=
        step_luiM .mainnet m6 s6 e.base 0x16 (by decide) (by decide) mw_16 (by decide)
          hb6 hag6 hs6_pl (hp ▸ him0) hs6_pc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iLuiM := ⟨_, rfl⟩
      rw [← hs7] at hag7
      have hs7_cpu : s7 = cpuPut (cpuAdvance s6 4) 17#5 0x29c000#64 := by rw [hs7]; exact cpuStep_luiM s6
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x1a := by
        rw [hs7_cpu, cpuPut_pc, cpuAdvance, hs6_pc]; exact pc_step e.base 0x16 4
      have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu, cpuPut_mem]; rfl
      have hs7_pl : CodePlaced .mainnet e.base s7.mem := hs7_mem ▸ hs6_pl
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_ra
      have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs6_pres r hr
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := hs7_pres 2 (by simp [lp64dPreservedRegs])
      have hs7_5 : s7.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_5
      have hs7_10 : s7.reg 10#5 = addr a.state := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_10
      have hs7_11 : s7.reg 11#5 = addr a.out := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_11
      have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_13
      have hs7_17 : s7.reg 17#5 = 0x29c000#64 := by rw [hs7_cpu, cpuPut_reg_eq _ (by decide)]
      -- 7: addi a7, a7, 0x4f8
      obtain ⟨m8, hstep8, hb8, hag8⟩ :=
        step_i_addi .mainnet m7 s7 e.base 0x1a (by decide) (by decide) 0x4f888893#32 mw_1a (by decide)
          0x4f8#12 17#5 17#5 (dec_addi_4f8 m7 hb7) hb7 hag7 hs7_pl (hp ▸ him0) hs7_pc
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iAddi17 0x4f8#12) := ⟨_, rfl⟩
      rw [← hs8] at hag8
      have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 17#5 (s7.reg 17#5 + (0x4f8#12 : BitVec 12).signExtend 64) := by
        rw [hs8]; exact cpuStep_addi 0x4f8#12 17#5 17#5 s7
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1e := by
        rw [hs8_cpu, cpuPut_pc, cpuAdvance, hs7_pc]; exact pc_step e.base 0x1a 4
      have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu, cpuPut_mem]; rfl
      have hs8_pl : CodePlaced .mainnet e.base s8.mem := hs8_mem ▸ hs7_pl
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_ra
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs7_pres r hr
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := hs8_pres 2 (by simp [lp64dPreservedRegs])
      have hs8_5 : s8.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_5
      have hs8_10 : s8.reg 10#5 = addr a.state := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_10
      have hs8_11 : s8.reg 11#5 = addr a.out := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_11
      have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_13
      have hs8_17 : s8.reg 17#5 = BitVec.ofNat 64 (buildersOffset .mainnet) := by
        rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hs7_17]; decide
      -- 8: c.add a7, a0
      obtain ⟨m9, hstep9, hb9, hag9⟩ :=
        step_c_add .mainnet m8 s8 e.base 0x1e (by decide) (by decide) 0x98aa#16 mh_1e (by decide)
          17#5 10#5 (dec_cadd17 m8 hb8) hb8 hag8 hs8_pl (hp ▸ him0) hs8_pc
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCadd17 := ⟨_, rfl⟩
      rw [← hs9] at hag9
      have hs9_cpu : s9 = cpuPut (cpuAdvance s8 2) 17#5 (s8.reg 17#5 + s8.reg 10#5) := by
        rw [hs9]; exact cpuStep_cadd 17#5 10#5 s8
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x20 := by
        rw [hs9_cpu, cpuPut_pc, cpuAdvance, hs8_pc]; exact pc_step e.base 0x1e 2
      have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu, cpuPut_mem]; rfl
      have hs9_pl : CodePlaced .mainnet e.base s9.mem := hs9_mem ▸ hs8_pl
      have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_ra
      have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs8_pres r hr
      have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := hs9_pres 2 (by simp [lp64dPreservedRegs])
      have hs9_5 : s9.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_5
      have hs9_10 : s9.reg 10#5 = addr a.state := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_10
      have hs9_11 : s9.reg 11#5 = addr a.out := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_11
      have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_13
      have hs9_17 : s9.reg 17#5 = addr (a.state + buildersOffset .mainnet) := by
        rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_17, hs8_10]
        simp only [addr, Lantern.Reference.addr]
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      have hea_ptr : s9.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersOffset .mainnet) := by
        rw [hs9_17, show ((0#12 : BitVec 12).signExtend 64) = 0#64 from rfl, BitVec.add_zero]
      -- 9: ld a2, 0(a7)
      obtain ⟨m10, hstep10, hb10, hag10⟩ :=
        step_i_ld_off .mainnet m9 s9 e.base 0x20 (by decide) (by decide) 0x0008b603#32 mw_20 (by decide)
          0#12 17#5 12#5 (dec_ld12 m9 hb9) hb9 hag9 hs9_pl (hp ▸ him0) hs9_pc
          (a.state + buildersOffset .mainnet) hea_ptr hfit_ptr hal_ptr hptr_win hptr_span
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iLd12 := ⟨_, rfl⟩
      rw [← hs10] at hag10
      have hs10_cpu : s10 = cpuPut (cpuAdvance s9 4) 12#5
          (read64Mem s9.mem (s9.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
        rw [hs10]; exact cpuStep_ld 0#12 17#5 12#5 s9
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x24 := by
        rw [hs10_cpu, cpuPut_pc, cpuAdvance, hs9_pc]; exact pc_step e.base 0x20 4
      have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu, cpuPut_mem]; rfl
      have hs10_pl : CodePlaced .mainnet e.base s10.mem := hs10_mem ▸ hs9_pl
      have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_ra
      have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs9_pres r hr
      have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := hs10_pres 2 (by simp [lp64dPreservedRegs])
      have hs10_5 : s10.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_5
      have hs10_10 : s10.reg 10#5 = addr a.state := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_10
      have hs10_11 : s10.reg 11#5 = addr a.out := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_11
      have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_13
      have hs10_12 : s10.reg 12#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hea_ptr]
        have hm9 : s9.mem = m := funext (fun p => by
          rw [hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hAd.memory p)
        rw [hm9, ← hp]
        exact read64Mem_eq_ofNat_u64At m _ (by rw [hp]; exact hfit_ptr)
      -- 10: c.add a2, a0
      obtain ⟨m11, hstep11, hb11, hag11⟩ :=
        step_c_add .mainnet m10 s10 e.base 0x24 (by decide) (by decide) 0x962a#16 mh_24 (by decide)
          12#5 10#5 (dec_cadd12 m10 hb10) hb10 hag10 hs10_pl (hp ▸ him0) hs10_pc
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iCadd12 := ⟨_, rfl⟩
      rw [← hs11] at hag11
      have hs11_cpu : s11 = cpuPut (cpuAdvance s10 2) 12#5 (s10.reg 12#5 + s10.reg 10#5) := by
        rw [hs11]; exact cpuStep_cadd 12#5 10#5 s10
      have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x26 := by
        rw [hs11_cpu, cpuPut_pc, cpuAdvance, hs10_pc]; exact pc_step e.base 0x24 2
      have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu, cpuPut_mem]; rfl
      have hs11_pl : CodePlaced .mainnet e.base s11.mem := hs11_mem ▸ hs10_pl
      have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_ra
      have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs10_pres r hr
      have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := hs11_pres 2 (by simp [lp64dPreservedRegs])
      have hs11_5 : s11.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_5
      have hs11_11 : s11.reg 11#5 = addr a.out := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_11
      have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_13
      have hs11_12 : s11.reg 12#5 = addr (builderAddr m a 0) := by
        rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hs10_12, hs10_10]
        unfold builderAddr
        simp only [addr, Lantern.Reference.addr, Nat.mul_zero, Nat.add_zero]
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      -- 11: c.li a4, 0
      obtain ⟨m12, hstep12, hb12, hag12⟩ :=
        step_c_li .mainnet m11 s11 e.base 0x26 (by decide) (by decide) 0x4701#16 mh_26 (by decide)
          0#6 14#5 (dec_cli14 m11 hb11) hb11 hag11 hs11_pl (hp ▸ him0) hs11_pc
      obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 iCli14 := ⟨_, rfl⟩
      rw [← hs12] at hag12
      have hs12_cpu : s12 = cpuPut (cpuAdvance s11 2) 14#5 0#64 := by
        rw [hs12]; exact cpuStep_cli 0#6 14#5 s11
      have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (loopOff .mainnet) := by
        rw [hs12_cpu, cpuPut_pc, cpuAdvance, hs11_pc]; exact pc_step e.base 0x26 2
      have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu, cpuPut_mem]; rfl
      have hs12_pl : CodePlaced .mainnet e.base s12.mem := hs12_mem ▸ hs11_pl
      have hs12_memM : ∀ p, s12.mem p = m p := fun p => by
        rw [hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem,
          hs4_mem, hs3_mem, hs2_mem, hs1_mem]
        exact hAd.memory p
      have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_ra
      have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs12_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs11_pres r hr
      have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := hs12_pres 2 (by simp [lp64dPreservedRegs])
      have hs12_5 : s12.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_5
      have hs12_11 : s12.reg 11#5 = addr a.out := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_11
      have hs12_12 : s12.reg 12#5 = addr (builderAddr m a 0) := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_12
      have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_13
      have hs12_14 : s12.reg 14#5 = 0#64 := by rw [hs12_cpu, cpuPut_reg_eq _ (by decide)]
      refine ⟨m12, s12,
        [ ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iLdSlot, none⟩,
          ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iSrli 5#6), none⟩,
          ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLuiM, none⟩,
          ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iAddi17 0x500#12), none⟩,
          ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCadd17, none⟩,
          ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLd13, none⟩,
          ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iLuiM, none⟩,
          ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iAddi17 0x4f8#12), none⟩,
          ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCadd17, none⟩,
          ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iLd12, none⟩,
          ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iCadd12, none⟩,
          ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iCli14, none⟩ ],
        ?_, hb12, hag12, hs12_pl, hs12_memM, hs12_pc, hs12_ra, hs12_5, hs12_11, hs12_12, hs12_13, hs12_14,
        hs12_pres, ?_, ?_, ?_, rfl⟩
      · intro mf sf restEvs hrest
        exact .step rfl hstep1 hs1 hag1
          (.step rfl hstep2 hs2 hag2
            (.step rfl hstep3 hs3 hag3
              (.step rfl hstep4 hs4 hag4
                (.step rfl hstep5 hs5 hag5
                  (.step rfl hstep6 hs6 hag6
                    (.step rfl hstep7 hs7 hag7
                      (.step rfl hstep8 hs8 hag8
                        (.step rfl hstep9 hs9 hag9
                          (.step rfl hstep10 hs10 hag10
                            (.step rfl hstep11 hs11 hag11
                              (.step rfl hstep12 hs12 hag12 hrest)))))))))))
      · simp [dataAccessesAt]; exact ⟨by simpa using hea_slot, hs5_17, hs9_17⟩
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · simp [Contract.calls]
    · -- Minimal prologue (steps 1..11)
      have hfit_cnt : Fits (a.state + buildersCountOffset .minimal) 8 := by
        simpa [hp] using fits_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset)
      have hal_cnt : (a.state + buildersCountOffset .minimal) % 8 = 0 := by
        dsimp only [buildersCountOffset, buildersOffset]; omega
      have hcnt_rd : ∀ j < 8, e.canRead (addr (a.state + buildersCountOffset .minimal) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hAd.readPerm _ (Or.inl (by
          have hw := within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj
          simpa [hp] using hw))
      have hcnt_win : RAMWindow (addr (a.state + buildersCountOffset .minimal)) 8 :=
        ramWindow_8_of_pointwise hram0 _ hfit_cnt hcnt_rd
      have hcnt_span : canReadSpan e.canRead (addr (a.state + buildersCountOffset .minimal)) 8 = true :=
        canReadSpan_of_all _ 8 hcnt_rd
      have hfit_ptr : Fits (a.state + buildersOffset .minimal) 8 := by
        simpa [hp] using fits_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset)
      have hal_ptr : (a.state + buildersOffset .minimal) % 8 = 0 := by
        dsimp only [buildersOffset]; omega
      have hptr_rd : ∀ j < 8, e.canRead (addr (a.state + buildersOffset .minimal) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hAd.readPerm _ (Or.inl (by
          have hw := within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj
          simpa [hp] using hw))
      have hptr_win : RAMWindow (addr (a.state + buildersOffset .minimal)) 8 :=
        ramWindow_8_of_pointwise hram0 _ hfit_ptr hptr_rd
      have hptr_span : canReadSpan e.canRead (addr (a.state + buildersOffset .minimal)) 8 = true :=
        canReadSpan_of_all _ 8 hptr_rd
      -- 1: srli t0, t0, 3
      obtain ⟨m2, hstep2, hb2, hag2⟩ :=
        step_i_srli .minimal m1 s1 e.base 4 (by decide) (by decide) 0x0032d293#32 nw_04 (by decide)
          3#6 5#5 5#5 (dec_srli3 m1 hb1) hb1 hag1 (hp ▸ hs1_pl) (hp ▸ him0) hs1_pc
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iSrli 3#6) := ⟨_, rfl⟩
      rw [← hs2] at hag2
      have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 5#5 (s1.reg 5#5 >>> 3) := by
        rw [hs2]; exact cpuStep_srli 3#6 5#5 5#5 s1
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
        rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base 4 4
      have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
      have hs2_pl : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ (hp ▸ hs1_pl)
      have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
      have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance]; exact hs1_pres r hr
      have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
      have hs2_10 : s2.reg 10#5 = addr a.state := by
        rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_10
      have hs2_11 : s2.reg 11#5 = addr a.out := by
        rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_11
      have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hepoch_lt, currentEpoch_eq_shift, hp]
        rfl
      -- 2: c.lui a7, 3
      obtain ⟨m3, hstep3, hb3, hag3⟩ :=
        step_cluiN .minimal m2 s2 e.base 8 (by decide) (by decide) nh_08
          hb2 hag2 hs2_pl (hp ▸ him0) hs2_pc
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCluiN := ⟨_, rfl⟩
      rw [← hs3] at hag3
      have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 17#5 0x3000#64 := by rw [hs3]; exact cpuStep_cluiN s2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
        rw [hs3_cpu, cpuPut_pc, cpuAdvance, hs2_pc]; exact pc_step e.base 8 2
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu, cpuPut_mem]; rfl
      have hs3_pl : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ hs2_pl
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_ra
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs2_pres r hr
      have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
      have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_5
      have hs3_10 : s3.reg 10#5 = addr a.state := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_10
      have hs3_11 : s3.reg 11#5 = addr a.out := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_11
      have hs3_17 : s3.reg 17#5 = 0x3000#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
      -- 3: addi a7, a7, -0x680
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_i_addi .minimal m3 s3 e.base 0x0a (by decide) (by decide) 0x98088893#32 nw_0a (by decide)
          0x980#12 17#5 17#5 (dec_addi_980 m3 hb3) hb3 hag3 hs3_pl (hp ▸ him0) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi17 0x980#12) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 17#5 (s3.reg 17#5 + (0x980#12 : BitVec 12).signExtend 64) := by
        rw [hs4]; exact cpuStep_addi 0x980#12 17#5 17#5 s3
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
        rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base 0x0a 4
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
      have hs4_pl : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs3_pres r hr
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hs4_pres 2 (by simp [lp64dPreservedRegs])
      have hs4_5 : s4.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_5
      have hs4_10 : s4.reg 10#5 = addr a.state := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_10
      have hs4_11 : s4.reg 11#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_11
      have hs4_17 : s4.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .minimal) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_17]; decide
      -- 4: c.add a7, a0
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_add .minimal m4 s4 e.base 0x0e (by decide) (by decide) 0x98aa#16 nh_0e (by decide)
          17#5 10#5 (dec_cadd17 m4 hb4) hb4 hag4 hs4_pl (hp ▸ him0) hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd17 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 (s4.reg 17#5 + s4.reg 10#5) := by
        rw [hs5]; exact cpuStep_cadd 17#5 10#5 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
        rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base 0x0e 2
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
      have hs5_pl : CodePlaced .minimal e.base s5.mem := hs5_mem ▸ hs4_pl
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs4_pres r hr
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := hs5_pres 2 (by simp [lp64dPreservedRegs])
      have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_5
      have hs5_10 : s5.reg 10#5 = addr a.state := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_10
      have hs5_11 : s5.reg 11#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_11
      have hs5_17 : s5.reg 17#5 = addr (a.state + buildersCountOffset .minimal) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10]
        simp only [addr, Lantern.Reference.addr]
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      have hea_cnt : s5.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersCountOffset .minimal) := by
        rw [hs5_17, show ((0#12 : BitVec 12).signExtend 64) = 0#64 from rfl, BitVec.add_zero]
      -- 5: ld a3, 0(a7)
      obtain ⟨m6, hstep6, hb6, hag6⟩ :=
        step_i_ld_off .minimal m5 s5 e.base 0x10 (by decide) (by decide) 0x0008b683#32 nw_10 (by decide)
          0#12 17#5 13#5 (dec_ld13 m5 hb5) hb5 hag5 hs5_pl (hp ▸ him0) hs5_pc
          (a.state + buildersCountOffset .minimal) hea_cnt hfit_cnt hal_cnt hcnt_win hcnt_span
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLd13 := ⟨_, rfl⟩
      rw [← hs6] at hag6
      have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 13#5
          (read64Mem s5.mem (s5.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
        rw [hs6]; exact cpuStep_ld 0#12 17#5 13#5 s5
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by
        rw [hs6_cpu, cpuPut_pc, cpuAdvance, hs5_pc]; exact pc_step e.base 0x10 4
      have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu, cpuPut_mem]; rfl
      have hs6_pl : CodePlaced .minimal e.base s6.mem := hs6_mem ▸ hs5_pl
      have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_ra
      have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs5_pres r hr
      have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := hs6_pres 2 (by simp [lp64dPreservedRegs])
      have hs6_5 : s6.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_5
      have hs6_10 : s6.reg 10#5 = addr a.state := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_10
      have hs6_11 : s6.reg 11#5 = addr a.out := by
        rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_11
      have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hea_cnt]
        have hm5 : s5.mem = m := funext (fun p => by
          rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hAd.memory p)
        rw [hm5, ← hp]
        exact read64Mem_eq_ofNat_u64At m _ (by rw [hp]; exact hfit_cnt)
      -- 6: c.lui a7, 3
      obtain ⟨m7, hstep7, hb7, hag7⟩ :=
        step_cluiN .minimal m6 s6 e.base 0x14 (by decide) (by decide) nh_14
          hb6 hag6 hs6_pl (hp ▸ him0) hs6_pc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCluiN := ⟨_, rfl⟩
      rw [← hs7] at hag7
      have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 17#5 0x3000#64 := by rw [hs7]; exact cpuStep_cluiN s6
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x16 := by
        rw [hs7_cpu, cpuPut_pc, cpuAdvance, hs6_pc]; exact pc_step e.base 0x14 2
      have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu, cpuPut_mem]; rfl
      have hs7_pl : CodePlaced .minimal e.base s7.mem := hs7_mem ▸ hs6_pl
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_ra
      have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs6_pres r hr
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := hs7_pres 2 (by simp [lp64dPreservedRegs])
      have hs7_5 : s7.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_5
      have hs7_10 : s7.reg 10#5 = addr a.state := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_10
      have hs7_11 : s7.reg 11#5 = addr a.out := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_11
      have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_13
      have hs7_17 : s7.reg 17#5 = 0x3000#64 := by rw [hs7_cpu, cpuPut_reg_eq _ (by decide)]
      -- 7: addi a7, a7, -0x688
      obtain ⟨m8, hstep8, hb8, hag8⟩ :=
        step_i_addi .minimal m7 s7 e.base 0x16 (by decide) (by decide) 0x97888893#32 nw_16 (by decide)
          0x978#12 17#5 17#5 (dec_addi_978 m7 hb7) hb7 hag7 hs7_pl (hp ▸ him0) hs7_pc
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iAddi17 0x978#12) := ⟨_, rfl⟩
      rw [← hs8] at hag8
      have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 17#5 (s7.reg 17#5 + (0x978#12 : BitVec 12).signExtend 64) := by
        rw [hs8]; exact cpuStep_addi 0x978#12 17#5 17#5 s7
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
        rw [hs8_cpu, cpuPut_pc, cpuAdvance, hs7_pc]; exact pc_step e.base 0x16 4
      have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu, cpuPut_mem]; rfl
      have hs8_pl : CodePlaced .minimal e.base s8.mem := hs8_mem ▸ hs7_pl
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_ra
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs7_pres r hr
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := hs8_pres 2 (by simp [lp64dPreservedRegs])
      have hs8_5 : s8.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_5
      have hs8_10 : s8.reg 10#5 = addr a.state := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_10
      have hs8_11 : s8.reg 11#5 = addr a.out := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_11
      have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_13
      have hs8_17 : s8.reg 17#5 = BitVec.ofNat 64 (buildersOffset .minimal) := by
        rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hs7_17]; decide
      -- 8: c.add a7, a0
      obtain ⟨m9, hstep9, hb9, hag9⟩ :=
        step_c_add .minimal m8 s8 e.base 0x1a (by decide) (by decide) 0x98aa#16 nh_1a (by decide)
          17#5 10#5 (dec_cadd17 m8 hb8) hb8 hag8 hs8_pl (hp ▸ him0) hs8_pc
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCadd17 := ⟨_, rfl⟩
      rw [← hs9] at hag9
      have hs9_cpu : s9 = cpuPut (cpuAdvance s8 2) 17#5 (s8.reg 17#5 + s8.reg 10#5) := by
        rw [hs9]; exact cpuStep_cadd 17#5 10#5 s8
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1c := by
        rw [hs9_cpu, cpuPut_pc, cpuAdvance, hs8_pc]; exact pc_step e.base 0x1a 2
      have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu, cpuPut_mem]; rfl
      have hs9_pl : CodePlaced .minimal e.base s9.mem := hs9_mem ▸ hs8_pl
      have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_ra
      have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs8_pres r hr
      have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := hs9_pres 2 (by simp [lp64dPreservedRegs])
      have hs9_5 : s9.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_5
      have hs9_10 : s9.reg 10#5 = addr a.state := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_10
      have hs9_11 : s9.reg 11#5 = addr a.out := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_11
      have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_13
      have hs9_17 : s9.reg 17#5 = addr (a.state + buildersOffset .minimal) := by
        rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_17, hs8_10]
        simp only [addr, Lantern.Reference.addr]
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      have hea_ptr : s9.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersOffset .minimal) := by
        rw [hs9_17, show ((0#12 : BitVec 12).signExtend 64) = 0#64 from rfl, BitVec.add_zero]
      -- 9: ld a2, 0(a7)
      obtain ⟨m10, hstep10, hb10, hag10⟩ :=
        step_i_ld_off .minimal m9 s9 e.base 0x1c (by decide) (by decide) 0x0008b603#32 nw_1c (by decide)
          0#12 17#5 12#5 (dec_ld12 m9 hb9) hb9 hag9 hs9_pl (hp ▸ him0) hs9_pc
          (a.state + buildersOffset .minimal) hea_ptr hfit_ptr hal_ptr hptr_win hptr_span
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iLd12 := ⟨_, rfl⟩
      rw [← hs10] at hag10
      have hs10_cpu : s10 = cpuPut (cpuAdvance s9 4) 12#5
          (read64Mem s9.mem (s9.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
        rw [hs10]; exact cpuStep_ld 0#12 17#5 12#5 s9
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by
        rw [hs10_cpu, cpuPut_pc, cpuAdvance, hs9_pc]; exact pc_step e.base 0x1c 4
      have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu, cpuPut_mem]; rfl
      have hs10_pl : CodePlaced .minimal e.base s10.mem := hs10_mem ▸ hs9_pl
      have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_ra
      have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs9_pres r hr
      have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := hs10_pres 2 (by simp [lp64dPreservedRegs])
      have hs10_5 : s10.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_5
      have hs10_10 : s10.reg 10#5 = addr a.state := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_10
      have hs10_11 : s10.reg 11#5 = addr a.out := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_11
      have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_13
      have hs10_12 : s10.reg 12#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hea_ptr]
        have hm9 : s9.mem = m := funext (fun p => by
          rw [hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hAd.memory p)
        rw [hm9, ← hp]
        exact read64Mem_eq_ofNat_u64At m _ (by rw [hp]; exact hfit_ptr)
      -- 10: c.add a2, a0
      obtain ⟨m11, hstep11, hb11, hag11⟩ :=
        step_c_add .minimal m10 s10 e.base 0x20 (by decide) (by decide) 0x962a#16 nh_20 (by decide)
          12#5 10#5 (dec_cadd12 m10 hb10) hb10 hag10 hs10_pl (hp ▸ him0) hs10_pc
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iCadd12 := ⟨_, rfl⟩
      rw [← hs11] at hag11
      have hs11_cpu : s11 = cpuPut (cpuAdvance s10 2) 12#5 (s10.reg 12#5 + s10.reg 10#5) := by
        rw [hs11]; exact cpuStep_cadd 12#5 10#5 s10
      have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x22 := by
        rw [hs11_cpu, cpuPut_pc, cpuAdvance, hs10_pc]; exact pc_step e.base 0x20 2
      have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu, cpuPut_mem]; rfl
      have hs11_pl : CodePlaced .minimal e.base s11.mem := hs11_mem ▸ hs10_pl
      have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_ra
      have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs10_pres r hr
      have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := hs11_pres 2 (by simp [lp64dPreservedRegs])
      have hs11_5 : s11.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_5
      have hs11_11 : s11.reg 11#5 = addr a.out := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_11
      have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_13
      have hs11_12 : s11.reg 12#5 = addr (builderAddr m a 0) := by
        rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hs10_12, hs10_10]
        unfold builderAddr
        simp only [addr, Lantern.Reference.addr, Nat.mul_zero, Nat.add_zero]
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      -- 11: c.li a4, 0
      obtain ⟨m12, hstep12, hb12, hag12⟩ :=
        step_c_li .minimal m11 s11 e.base 0x22 (by decide) (by decide) 0x4701#16 nh_22 (by decide)
          0#6 14#5 (dec_cli14 m11 hb11) hb11 hag11 hs11_pl (hp ▸ him0) hs11_pc
      obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 iCli14 := ⟨_, rfl⟩
      rw [← hs12] at hag12
      have hs12_cpu : s12 = cpuPut (cpuAdvance s11 2) 14#5 0#64 := by
        rw [hs12]; exact cpuStep_cli 0#6 14#5 s11
      have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (loopOff .minimal) := by
        rw [hs12_cpu, cpuPut_pc, cpuAdvance, hs11_pc]; exact pc_step e.base 0x22 2
      have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu, cpuPut_mem]; rfl
      have hs12_pl : CodePlaced .minimal e.base s12.mem := hs12_mem ▸ hs11_pl
      have hs12_memM : ∀ p, s12.mem p = m p := fun p => by
        rw [hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem,
          hs4_mem, hs3_mem, hs2_mem, hs1_mem]
        exact hAd.memory p
      have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_ra
      have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have hne := lp64d_preserved_ne hr
        rw [hs12_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs11_pres r hr
      have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := hs12_pres 2 (by simp [lp64dPreservedRegs])
      have hs12_5 : s12.reg 5#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_5
      have hs12_11 : s12.reg 11#5 = addr a.out := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_11
      have hs12_12 : s12.reg 12#5 = addr (builderAddr m a 0) := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_12
      have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs11_13
      have hs12_14 : s12.reg 14#5 = 0#64 := by rw [hs12_cpu, cpuPut_reg_eq _ (by decide)]
      refine ⟨m12, s12,
        [ ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iLdSlot, none⟩,
          ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iSrli 3#6), none⟩,
          ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCluiN, none⟩,
          ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iAddi17 0x980#12), none⟩,
          ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCadd17, none⟩,
          ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLd13, none⟩,
          ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCluiN, none⟩,
          ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iAddi17 0x978#12), none⟩,
          ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCadd17, none⟩,
          ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iLd12, none⟩,
          ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iCadd12, none⟩,
          ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iCli14, none⟩ ],
        ?_, hb12, hag12, hs12_pl, hs12_memM, hs12_pc, hs12_ra, hs12_5, hs12_11, hs12_12, hs12_13, hs12_14,
        hs12_pres, ?_, ?_, ?_, rfl⟩
      · intro mf sf restEvs hrest
        exact .step rfl hstep1 hs1 hag1
          (.step rfl hstep2 hs2 hag2
            (.step rfl hstep3 hs3 hag3
              (.step rfl hstep4 hs4 hag4
                (.step rfl hstep5 hs5 hag5
                  (.step rfl hstep6 hs6 hag6
                    (.step rfl hstep7 hs7 hag7
                      (.step rfl hstep8 hs8 hag8
                        (.step rfl hstep9 hs9 hag9
                          (.step rfl hstep10 hs10 hag10
                            (.step rfl hstep11 hs11 hag11
                              (.step rfl hstep12 hs12 hag12 hrest)))))))))))
      · simp [dataAccessesAt]; exact ⟨by simpa using hea_slot, hs5_17, hs9_17⟩
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · simp [Contract.calls]
  obtain ⟨mL, sL, pfxEvs, hpfxWalk, hbL, hagL, hplL, hmemL, hpcL, hraL, h5L, h11L, h12L, h13L, h14L,
    hpresL, hpfxAcc, hpfxSp, hpfxCalls, hpfxLen⟩ := hpro
  obtain ⟨mf, sf, loopEvs, hloopWalk, hsf_pc, _, hsf_pres, hsf_a0, hsf_mem, hloopAcc, hloopSp, hloopCalls, hloopLen⟩ :=
    loop_eval e m a hEnt ⟨⟨⟨v, hvMem, hImg⟩, hAd⟩, ⟨v, hvMem, hvp, hImg⟩⟩ hboard0 hram0 him0 hApart_img
      (buildersCount m a) 0 mL sL (by omega) hbL hagL hplL hmemL hpcL hraL h5L h11L h12L h13L h14L hpresL
  have hwalk_all : e.execRun e.sail e.cpu mf sf (pfxEvs ++ loopEvs) := by
    rw [hexecEq]; exact hpfxWalk mf sf loopEvs hloopWalk
  refine ⟨⟨mf, sf⟩, pfxEvs ++ loopEvs, hwalk_all, ?_, ?_, ?_, ?_, hsf_pc, hsf_pres, ?_, ?_⟩
  · simp [fullAccesses, List.flatMap_append, hpfxAcc, hloopAcc]
  · simp [hpfxLen, hloopLen]
  · rw [calls_append, hpfxCalls, hloopCalls]; rfl
  · apply stackUse_eq_zero_of_sp
    intro ev hev
    rcases List.mem_append.mp hev with hev | hev
    · exact hpfxSp ev hev
    · exact hloopSp ev hev
  · simp [hsf_a0]; rfl
  · intro p; rw [hsf_mem p, newBuilderIndex_eq_findRem]

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack, hf_pc, hf_pres, hf_a0, hf_mem⟩ :=
    eval_fn e m a hent hadm
  obtain ⟨_, hAd⟩ := hadm.1
  obtain ⟨_, _, _, hImg⟩ := hadm.2
  have hexecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2
  have hst : (project e f.cpu evs).status = Status.OK := by simpa [project] using hf_a0
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hent.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.1
  have hguar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu evs) :=
    { result := by
        refine ⟨hst, newBuilderIndex_lt m a, ?_⟩
        change u64At (fun p => f.cpu.mem p) a.out = newBuilderIndex m a
        have hmem_eq : (fun p => f.cpu.mem p) =
            store64Mem m (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a)) :=
          funext hf_mem
        rw [hmem_eq, u64At_store64Mem m a.out _ hfit_out, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (newBuilderIndex_lt m a)]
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
        · have hw := loopAccesses_writes_empty m a (buildersCount m a) 0 acc hlp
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
          exact Or.inl (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (slot_offset_fits a.preset) j hj))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
        · exact Or.inl (Or.inr (loopAccesses_reads_subset m a (buildersCount m a) 0 acc (by omega) hfit_part hlp p hp_acc))
        · rw [h] at hacc_r; simp at hacc_r
      unchanged := by
        intro p hnw _ _
        change f.cpu.mem p = m p
        rw [hf_mem p, store64Mem_outside m a.out _ hfit_out p hnw]
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls]
      effects := by simp [project, spec, GetIndexForNewBuilder.spec]
      stack := by simp [project, hstack, spec, GetIndexForNewBuilder.spec]
      steps := by
        simp only [project, hlen_full, stepBound]
        have hlp := loopSteps_le m a (buildersCount m a) 0
        omega }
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
  obtain ⟨_, hfit_st, _, _, hfit_part, _, _, _, _⟩ := hent1
  have hslot_eq : stateSlot m₁ a = stateSlot m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (slot_offset_fits a.preset) j hj)) id
  have hepoch_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    unfold currentEpoch; rw [hslot_eq]
  have hpart_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj)) id
  have hcnt_eq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj)) id
  have hba_eq : ∀ i, builderAddr m₁ a i = builderAddr m₂ a i := by
    intro i; unfold builderAddr; rw [hpart_eq]
  have hwe_eq : ∀ i < buildersCount m₁ a, builderWithdrawableEpoch m₁ a i = builderWithdrawableEpoch m₂ a i := by
    intro i hi
    unfold builderWithdrawableEpoch; rw [hba_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (by
      have hw := within_builder_field m₁ a hfit_part hi builderWithdrawableEpochOffset (by decide) j hj
      rwa [hba_eq i] at hw)) id
  have hbal_eq : ∀ i < buildersCount m₁ a, builderBalance m₁ a i = builderBalance m₂ a i := by
    intro i hi
    unfold builderBalance; rw [hba_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (by
      have hw := within_builder_field m₁ a hfit_part hi builderBalanceOffset (by decide) j hj
      rwa [hba_eq i] at hw)) id
  have hloop_eq : ∀ rem idx, idx + rem = buildersCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem ∧
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses, loopSteps]
    | succ rem ih =>
      intro idx hsum
      have hi : idx < buildersCount m₁ a := by omega
      have ⟨ihA, ihS⟩ := ih (idx + 1) (by omega)
      dsimp only [loopAccesses, loopSteps]
      rw [hwe_eq idx hi, hbal_eq idx hi, hepoch_eq, hba_eq idx, ihA, ihS]
      exact ⟨rfl, rfl⟩
  obtain ⟨hlA, hlS⟩ := hloop_eq (buildersCount m₁ a) 0 (by omega)
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [← hcnt_eq, hlA]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_eq]
  have hreads : (project e₁ f₁.cpu evs1).reads = (project e₂ f₂.cpu evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁.cpu evs1).writes = (project e₂ f₂.cpu evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁.cpu evs1).calls = (project e₂ f₂.cpu evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁.cpu evs1).steps = (project e₂ f₂.cpu evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, ← hcnt_eq, hlS]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wRa   : Addr := 0x80004000#64

private def wArgs : Args where
  preset := .minimal
  state := 0x80020000
  out := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + buildersOffset .minimal + 1 then
    0x30#8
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
  (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80040000 8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x30#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes .minimal) ||
     (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change ((insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80040000 8).insert
    (wArgs.state + buildersOffset .minimal + 1) 0x30#8)[p.toNat]? = some (wRefMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  change (if wArgs.state + buildersOffset .minimal + 1 == p.toNat then some 0x30#8
    else (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
      (0x80001000 + presetTextBytes .minimal) 2)
      0x80020000 (beaconStateMinBytes .minimal)) 0x80040000 8).get? p.toNat) = some (wRefMem p)
  simp only [insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  by_cases hbyte : p.toNat = wArgs.state + buildersOffset .minimal + 1
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      have hsz : presetTextBytes .minimal = 70 := by decide
      simp only [wArgs, buildersOffset] at hbyte
      rw [hsz]; omega
    rw [hbyte] at hnotCode
    dsimp only [wRefMem]
    rw [hbyte]
    simp only [hnotCode, beq_self_eq_true, ↓reduceIte]
  · have hbeqF : (wArgs.state + buildersOffset .minimal + 1 == p.toNat) = false :=
      beq_false_of_ne (Ne.symm hbyte)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
    rcases hp with (hCode | hS) | hOut
    · by_cases hlt : p.toNat < 0x80001000 + presetTextBytes .minimal
      · have hS' : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
          have hsz : presetTextBytes .minimal = 70 := by decide
          rw [hsz] at hlt; omega
        have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
          have hsz : presetTextBytes .minimal = 70 := by decide
          rw [hsz] at hlt; omega
        have hTail' : ¬(0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2) := by omega
        simp [wRefMem, hCode.1, hlt, hTail', hS', hOut']
      · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by omega
        have hTail : 0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2 := by
          have hsz1 : presetTextBytes .minimal = 70 := by decide
          have hsz2 : fetchTextBytes .minimal = 72 := by decide
          rw [hsz1]; rw [hsz2] at hCode; omega
        have hS' : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
          have hsz : fetchTextBytes .minimal = 72 := by decide
          rw [hsz] at hCode; omega
        have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
          have hsz : fetchTextBytes .minimal = 72 := by decide
          rw [hsz] at hCode; omega
        simp [wRefMem, hCode', hTail, hS', hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 70 := by decide
        rw [hsz]; omega
      have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
        dsimp only [beaconStateMinBytes, buildersCountOffset, buildersOffset] at hS; omega
      simp [wRefMem, hCode', hS.1, hS.2, hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 70 := by decide
        rw [hsz]; omega
      simp [wRefMem, hCode', hOut.1, hOut.2, hbyte]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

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
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨_, (hq | hq) | hq⟩
    · have hsz : fetchTextBytes .minimal = 72 := by decide
      rw [hsz] at hq; exact ⟨by omega, by omega⟩
    · dsimp only [beaconStateMinBytes, buildersCountOffset, buildersOffset] at hq
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hsz : presetTextBytes .minimal = 70 := by decide
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + presetTextBytes .minimal :=
      ⟨by omega, by omega⟩
    simp only [hBaseN, hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hq.1, hq.2⟩)
  have hHasImW : HasImage wEnv ⟨none, .minimal, some .gloas, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hvMem : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have hFixW : fixEnv wEnv := ⟨⟨none, .minimal, some .gloas, 1⟩, hvMem, hHasImW⟩
  have hVMW : VariantMatch wEnv wArgs.preset := ⟨⟨none, .minimal, some .gloas, 1⟩, hvMem, rfl, hHasImW⟩
  have hpart_eq : buildersPartOffset wRefMem wArgs = 0x3000 := by
    dsimp only [buildersPartOffset, u64At, wArgs]
    have hb : ∀ j < 8, (byteAt wRefMem (wArgs.state + buildersOffset .minimal + j)).toNat =
        if j = 1 then 0x30 else 0 := by
      intro j hj
      dsimp only [byteAt, wRefMem, addr, Lantern.Reference.addr]
      have hfit : wArgs.state + buildersOffset .minimal + j < 2 ^ 64 := by
        dsimp only [wArgs, buildersOffset]; omega
      have hnat : (BitVec.ofNat 64 (wArgs.state + buildersOffset .minimal + j)).toNat =
          wArgs.state + buildersOffset .minimal + j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      have hnc : ¬(0x80001000 ≤ wArgs.state + buildersOffset .minimal + j ∧
          wArgs.state + buildersOffset .minimal + j < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 70 := by decide
        dsimp only [wArgs, buildersOffset]; rw [hsz]; omega
      rw [hnat]
      simp only [hnc, ↓reduceIte]
      split <;> rename_i h <;> split <;> rename_i h'
      · decide
      · omega
      · omega
      · decide
    have h0 : (byteAt wRefMem (0x80020000 + buildersOffset Preset.minimal)).toNat = 0 := by
      simpa [wArgs] using hb 0 (by omega)
    have h1 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + 1))).toNat = 0x30 := by
      simpa [wArgs, Nat.add_assoc] using hb 1 (by omega)
    have h2 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + (1 + 1)))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 2 (by omega)
    have h3 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + (1 + (1 + 1))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 3 (by omega)
    have h4 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + (1 + (1 + (1 + 1)))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 4 (by omega)
    have h5 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + (1 + (1 + (1 + (1 + 1))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 5 (by omega)
    have h6 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + (1 + (1 + (1 + (1 + (1 + 1)))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 6 (by omega)
    have h7 : (byteAt wRefMem (0x80020000 + (buildersOffset Preset.minimal + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 7 (by omega)
    rw [readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE]
    simp only [Nat.add_assoc]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hcnt_eq : buildersCount wRefMem wArgs = 0 := by
    dsimp only [buildersCount, u64At, wArgs]
    have hb : ∀ j < 8, (byteAt wRefMem (wArgs.state + buildersCountOffset .minimal + j)).toNat = 0 := by
      intro j hj
      dsimp only [byteAt, wRefMem, addr, Lantern.Reference.addr]
      have hfit : wArgs.state + buildersCountOffset .minimal + j < 2 ^ 64 := by
        dsimp only [wArgs, buildersCountOffset, buildersOffset]; omega
      have hnat : (BitVec.ofNat 64 (wArgs.state + buildersCountOffset .minimal + j)).toNat =
          wArgs.state + buildersCountOffset .minimal + j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      have hnc : ¬(0x80001000 ≤ wArgs.state + buildersCountOffset .minimal + j ∧
          wArgs.state + buildersCountOffset .minimal + j < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 70 := by decide
        dsimp only [wArgs, buildersCountOffset, buildersOffset]; rw [hsz]; omega
      have hnb : wArgs.state + buildersCountOffset .minimal + j ≠ wArgs.state + buildersOffset .minimal + 1 := by
        dsimp only [wArgs, buildersCountOffset, buildersOffset]; omega
      rw [hnat]
      simp only [hnc, hnb, ↓reduceIte]
      decide
    have h0 : (byteAt wRefMem (0x80020000 + buildersCountOffset Preset.minimal)).toNat = 0 := by
      simpa [wArgs] using hb 0 (by omega)
    have h1 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + 1))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 1 (by omega)
    have h2 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + (1 + 1)))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 2 (by omega)
    have h3 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + (1 + (1 + 1))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 3 (by omega)
    have h4 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + (1 + (1 + (1 + 1)))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 4 (by omega)
    have h5 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + (1 + (1 + (1 + (1 + 1))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 5 (by omega)
    have h6 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + (1 + (1 + (1 + (1 + (1 + 1)))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 6 (by omega)
    have h7 : (byteAt wRefMem (0x80020000 + (buildersCountOffset Preset.minimal + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 7 (by omega)
    rw [readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE]
    simp only [Nat.add_assoc]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [wArgs]
    · unfold Fits; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset]
    · rw [hpart_eq]
    · rw [hpart_eq]; decide
    · rw [hpart_eq, hcnt_eq]; unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · unfold Apart; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset]
    · rw [hpart_eq, hcnt_eq]; unfold Apart; simp [wArgs]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, GetIndexForNewBuilder.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, GetIndexForNewBuilder.argsList, wArgs]
  · intro x hx
    simp only [argsList, GetIndexForNewBuilder.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : fetchTextBytes .minimal = 72 := by decide
    simp only [wEnv] at hImg
    rw [hwb, hsz] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes wArgs.preset) p ∨
      Within (wArgs.state + buildersPartOffset wRefMem wArgs) (builderMemBytes * buildersCount wRefMem wArgs) p at hp
    rcases hp with hp | hp
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inr hp)
    · rw [hcnt_eq] at hp; unfold Within at hp; omega
  · intro p hp
    change Within wArgs.out 8 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr hp
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_get_index_for_new_builder

end
