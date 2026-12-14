import LanternReference.IsActiveBuilder
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_active_builderImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_is_active_builder`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.IsActiveBuilder.spec` (backed by
`EthLib.Consensus.Builders.isActiveBuilder`) for both `.mainnet` and `.minimal`
`gloas` presets across the Linux and macOS RISC-V targets.
-/

noncomputable section

namespace Lantern.RISCV64.lantern_is_active_builder

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_active_builder
open Lantern.Reference
open Lantern.Reference.IsActiveBuilder
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsActiveBuilder.spec
abbrev argsList := Lantern.Reference.IsActiveBuilder.argsList

/-! ## Image Relocation & Word/Halfword Verification -/

def presetTextBytes : Preset → Nat
  | .mainnet => bytes0.size
  | .minimal => bytes1.size

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  simp [fetchTextBytes]

private def midBase : Preset → Nat
  | .mainnet => 0x24
  | .minimal => 0x20

private def tailCheckBase : Preset → Nat
  | .mainnet => 0x48
  | .minimal => 0x42

private def tailOkBase : Preset → Nat
  | .mainnet => 0x56
  | .minimal => 0x50

private def tailFailBase : Preset → Nat
  | .mainnet => 0x5a
  | .minimal => 0x54

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    match p with
    | .mainnet => bytes0[i]?.getD 0
    | .minimal => bytes1[i]?.getD 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x20 then 0x63
      else if i = 0x21 then 0xfd
      else if i = 0x22 then 0x65
      else if i = 0x23 then 0x02
      else if i = 0x44 then 0x63
      else if i = 0x45 then 0x79
      else if i = 0x46 then 0x73
      else if i = 0x47 then 0x00
      else raw
    | .minimal =>
      if i = 0x1c then 0x63
      else if i = 0x1d then 0xfc
      else if i = 0x1e then 0x65
      else if i = 0x1f then 0x02
      else if i = 0x3e then 0x63
      else if i = 0x3f then 0x79
      else if i = 0x40 then 0x73
      else if i = 0x41 then 0x00
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private theorem relocs_check :
    relocations0 = [
      ⟨0x20, ".local+0x5a", "R_RISCV_BRANCH"⟩,
      ⟨0x44, ".local+0x56", "R_RISCV_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0x1c, ".local+0x54", "R_RISCV_BRANCH"⟩,
      ⟨0x3e, ".local+0x50", "R_RISCV_BRANCH"⟩
    ] ∧
    bytes0.size = 94 ∧ bytes1.size = 88 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem presetTextBytes_eq :
    presetTextBytes .mainnet = 94 ∧ presetTextBytes .minimal = 88 ∧
    fetchTextBytes .mainnet = 96 ∧ fetchTextBytes .minimal = 90 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

-- Mainnet halves/words
private theorem mh_00 : lHalf .mainnet 0x00 = 0x618c#16     := by decide
private theorem mw_02 : lWord .mainnet 0x02 = 0x0029c8b7#32 := by decide
private theorem mw_06 : lWord .mainnet 0x06 = 0x50088893#32 := by decide
private theorem mh_0a : lHalf .mainnet 0x0a = 0x98aa#16     := by decide
private theorem mw_0c : lWord .mainnet 0x0c = 0x0008b303#32 := by decide
private theorem mw_10 : lWord .mainnet 0x10 = 0x0029c8b7#32 := by decide
private theorem mw_14 : lWord .mainnet 0x14 = 0x4f888893#32 := by decide
private theorem mh_18 : lHalf .mainnet 0x18 = 0x98aa#16     := by decide
private theorem mw_1a : lWord .mainnet 0x1a = 0x0008b283#32 := by decide
private theorem mh_1e : lHalf .mainnet 0x1e = 0x92aa#16     := by decide
private theorem mw_20 : lWord .mainnet 0x20 = 0x0265fd63#32 := by decide
private theorem mw_24 : lWord .mainnet 0x24 = 0x06000313#32 := by decide
private theorem mw_28 : lWord .mainnet 0x28 = 0x02658333#32 := by decide
private theorem mh_2c : lHalf .mainnet 0x2c = 0x929a#16     := by decide
private theorem mw_2e : lWord .mainnet 0x2e = 0x00063023#32 := by decide
private theorem mw_32 : lWord .mainnet 0x32 = 0x0502b303#32 := by decide
private theorem mw_36 : lWord .mainnet 0x36 = 0x002908b7#32 := by decide
private theorem mw_3a : lWord .mainnet 0x3a = 0x1c088893#32 := by decide
private theorem mh_3e : lHalf .mainnet 0x3e = 0x98aa#16     := by decide
private theorem mw_40 : lWord .mainnet 0x40 = 0x0008b383#32 := by decide
private theorem mw_44 : lWord .mainnet 0x44 = 0x00737963#32 := by decide

-- Minimal halves/words
private theorem nh_00 : lHalf .minimal 0x00 = 0x618c#16     := by decide
private theorem nh_02 : lHalf .minimal 0x02 = 0x688d#16     := by decide
private theorem nw_04 : lWord .minimal 0x04 = 0x98088893#32 := by decide
private theorem nh_08 : lHalf .minimal 0x08 = 0x98aa#16     := by decide
private theorem nw_0a : lWord .minimal 0x0a = 0x0008b303#32 := by decide
private theorem nh_0e : lHalf .minimal 0x0e = 0x688d#16     := by decide
private theorem nw_10 : lWord .minimal 0x10 = 0x97888893#32 := by decide
private theorem nh_14 : lHalf .minimal 0x14 = 0x98aa#16     := by decide
private theorem nw_16 : lWord .minimal 0x16 = 0x0008b283#32 := by decide
private theorem nh_1a : lHalf .minimal 0x1a = 0x92aa#16     := by decide
private theorem nw_1c : lWord .minimal 0x1c = 0x0265fc63#32 := by decide
private theorem nw_20 : lWord .minimal 0x20 = 0x06000313#32 := by decide
private theorem nw_24 : lWord .minimal 0x24 = 0x02658333#32 := by decide
private theorem nh_28 : lHalf .minimal 0x28 = 0x929a#16     := by decide
private theorem nw_2a : lWord .minimal 0x2a = 0x00063023#32 := by decide
private theorem nw_2e : lWord .minimal 0x2e = 0x0502b303#32 := by decide
private theorem nh_32 : lHalf .minimal 0x32 = 0x6889#16     := by decide
private theorem nw_34 : lWord .minimal 0x34 = 0xbc088893#32 := by decide
private theorem nh_38 : lHalf .minimal 0x38 = 0x98aa#16     := by decide
private theorem nw_3a : lWord .minimal 0x3a = 0x0008b383#32 := by decide
private theorem nw_3e : lWord .minimal 0x3e = 0x00737963#32 := by decide

-- Shared tail halves/words (parametrized by preset)
private theorem lw_tc0 (p : Preset) : lWord p (tailCheckBase p) = 0x0582b303#32 := by
  cases p <;> decide
private theorem lh_tc4 (p : Preset) : lHalf p (tailCheckBase p + 4) = 0x0305#16 := by
  cases p <;> decide
private theorem lw_tc6 (p : Preset) : lWord p (tailCheckBase p + 6) = 0x00133313#32 := by
  cases p <;> decide
private theorem lw_tc10 (p : Preset) : lWord p (tailCheckBase p + 10) = 0x00663023#32 := by
  cases p <;> decide
private theorem lh_tc14 (p : Preset) : lHalf p (tailCheckBase p + 14) = 0x4501#16 := by
  cases p <;> decide
private theorem lh_tc16 (p : Preset) : lHalf p (tailCheckBase p + 16) = 0x8082#16 := by
  cases p <;> decide
private theorem lh_ok0 (p : Preset) : lHalf p (tailOkBase p) = 0x4501#16 := by
  cases p <;> decide
private theorem lh_ok2 (p : Preset) : lHalf p (tailOkBase p + 2) = 0x8082#16 := by
  cases p <;> decide
private theorem lh_fail0 (p : Preset) : lHalf p (tailFailBase p) = 0x457d#16 := by
  cases p <;> decide
private theorem lh_fail2 (p : Preset) : lHalf p (tailFailBase p + 2) = 0x8082#16 := by
  cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iCld11   : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3))
private abbrev iLuiM    : instruction := .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI))
private abbrev iLuiFinM : instruction := .Make_instruction_U (.UTYPE (0x00290#20, .Regidx 17#5, .LUI))
private abbrev iClui3   : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iClui2   : instruction := .Make_instruction_C (.C_LUI (2#6, .Regidx 17#5))
private abbrev iAddi17  (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd6     : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 6#5, false, 8))
private abbrev iLd5     : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 5#5, false, 8))
private abbrev iCadd5   : instruction := .Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 10#5))
private abbrev iBgeu58  : instruction := .Make_instruction_B (.BTYPE (58#13, .Regidx 6#5, .Regidx 11#5, .BGEU))
private abbrev iBgeu56  : instruction := .Make_instruction_B (.BTYPE (56#13, .Regidx 6#5, .Regidx 11#5, .BGEU))
private abbrev iAddi6_60 : instruction := .Make_instruction_I (.ITYPE (0x060#12, .Regidx 0#5, .Regidx 6#5, .ADDI))
private abbrev iMul     : instruction :=
  .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 11#5, .Regidx 6#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev iCadd5_6 : instruction := .Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 6#5))
private abbrev iSdZero  : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 12#5, 8))
private abbrev iLdDep   : instruction := .Make_instruction_L (.LOAD (0x050#12, .Regidx 5#5, .Regidx 6#5, false, 8))
private abbrev iLd7     : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 7#5, false, 8))
private abbrev iBgeu18  : instruction := .Make_instruction_B (.BTYPE (18#13, .Regidx 7#5, .Regidx 6#5, .BGEU))
private abbrev iLdWe    : instruction := .Make_instruction_L (.LOAD (0x058#12, .Regidx 5#5, .Regidx 6#5, false, 8))
private abbrev iCaddi6  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 6#5))
private abbrev iSltiu   : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 6#5, .Regidx 6#5, .SLTIU))
private abbrev iSd6     : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 12#5, 8))
private abbrev iLi0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iLi31    : instruction := .Make_instruction_C (.C_LI (31#6, .Regidx 10#5))
private abbrev iRet     : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_cld11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x618c#16).run m = .ok iCld11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCld11
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_luiM (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok iLuiM m := by
  unfold ext_decode encdec_backwards iLuiM
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_luiFinM (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x002908b7#32).run m = .ok iLuiFinM m := by
  unfold ext_decode encdec_backwards iLuiFinM
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok iClui3 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui3
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_clui2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6889#16).run m = .ok iClui2 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui2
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
private theorem dec_addi_1c0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1c088893#32).run m = .ok (iAddi17 0x1c0#12) m := by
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_bc0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xbc088893#32).run m = .ok (iAddi17 0xbc0#12) m := by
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
private theorem dec_ld6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b303#32).run m = .ok iLd6 m := by
  unfold ext_decode encdec_backwards iLd6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b283#32).run m = .ok iLd5 m := by
  unfold ext_decode encdec_backwards iLd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x92aa#16).run m = .ok iCadd5 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu58 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0265fd63#32).run m = .ok iBgeu58 m := by
  unfold ext_decode encdec_backwards iBgeu58
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu56 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0265fc63#32).run m = .ok iBgeu56 m := by
  unfold ext_decode encdec_backwards iBgeu56
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi6_60 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06000313#32).run m = .ok iAddi6_60 m := by
  unfold ext_decode encdec_backwards iAddi6_60
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02658333#32).run m = .ok iMul m := by
  unfold ext_decode encdec_backwards iMul
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rw [show BitVec.extractLsb' 12 (14 - 12 + 1) (0x02658333#32 : BitVec 32) = (0#3 : BitVec (14 - 12 + 1)) from by decide]
  rw [show encdec_mul_op_backwards (0#3 : BitVec 3) =
    pure { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } from rfl]
  simp only [run_pure, run_orM, run_ext_m_ok m b, ite_true]
  rfl

private theorem dec_cadd5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x929a#16).run m = .ok iCadd5_6 m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd5_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sdZero (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00063023#32).run m = .ok iSdZero m := by
  unfold ext_decode encdec_backwards iSdZero
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldDep (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0502b303#32).run m = .ok iLdDep m := by
  unfold ext_decode encdec_backwards iLdDep
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b383#32).run m = .ok iLd7 m := by
  unfold ext_decode encdec_backwards iLd7
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00737963#32).run m = .ok iBgeu18 m := by
  unfold ext_decode encdec_backwards iBgeu18
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldWe (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0582b303#32).run m = .ok iLdWe m := by
  unfold ext_decode encdec_backwards iLdWe
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0305#16).run m = .ok iCaddi6 m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sltiu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00133313#32).run m = .ok iSltiu m := by
  unfold ext_decode encdec_backwards iSltiu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663023#32).run m = .ok iSd6 m := by
  unfold ext_decode encdec_backwards iSd6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iLi0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li31 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x457d#16).run m = .ok iLi31 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi31
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

/-! ## Machine Semantics & Contract Binding -/

def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = linkedByte p i

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [⟨false, s.reg rs1 + imm12.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm12, _, .Regidx rs1, 8)) =>
      [⟨true, s.reg rs1 + imm12.signExtend 64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm6.signExtend 20 +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs1).toNat < (imm12.signExtend 64).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, _)) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg rs2).toNat) % 2 ^ 64))
  | .Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm12.signExtend 64) (s.reg src) }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cld11 (s : CPU) :
    cpuStep s iCld11 = cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5)) := rfl

private theorem cpuStep_lui (imm : BitVec 20) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))) =
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64) := rfl

private theorem cpuStep_clui (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_LUI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd ((imm6.signExtend 20 +++ 0#12).signExtend 64) := rfl

private theorem cpuStep_addi (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64) := rfl

private theorem cpuStep_sltiu (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .SLTIU))) =
      cpuPut (cpuAdvance s 4) rd
        (if (s.reg rs1).toNat < (imm12.signExtend 64).toNat then 1#64 else 0#64) := rfl

private theorem cpuStep_cadd (rsd rs2 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2) := rfl

private theorem cpuStep_caddi (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64) := rfl

private theorem cpuStep_ld (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) := rfl

private theorem cpuStep_mul (s : CPU) :
    cpuStep s iMul =
      cpuPut (cpuAdvance s 4) 6#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 6#5).toNat) % 2 ^ 64)) := rfl

private theorem cpuStep_sd (imm12 : BitVec 12) (src base : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx base, 8))) =
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm12.signExtend 64) (s.reg src) } := rfl

private theorem cpuStep_bgeu (imm13 : BitVec 13) (rs2 rs1 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU))) =
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_cli (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_LI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64) := rfl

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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 27

/-! ## Address, Memory, Alignment, and Arithmetic Helpers -/

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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

private theorem pc_align4_false {base : Addr} (h4 : base.toNat % 4 = 0) {off : Nat}
    (hoff : off % 4 ≠ 0) (hwin : RAMWindow base (off + 2)) (h2 : off % 2 = 0) :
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

private theorem pc_mod2_zero {p : Preset} {base : Addr} (_h4 : base.toNat % 4 = 0) {off : Nat}
    (hoff : off % 2 = 0) (hwin : RAMWindow base (fetchTextBytes p)) (hle : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hle64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle64, Nat.mod_eq_of_lt hsum]
  omega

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

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem finalized_offset_fits (p : Preset) :
    finalizedCheckpointEpochOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_aligned (p : Preset) :
    buildersCountOffset p % 8 = 0 := by
  cases p <;> decide

private theorem builders_offset_aligned (p : Preset) :
    buildersOffset p % 8 = 0 := by
  cases p <;> decide

private theorem finalized_offset_aligned (p : Preset) :
    finalizedCheckpointEpochOffset p % 8 = 0 := by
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

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  simp only [Within, addr, Lantern.Reference.addr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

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

private theorem read64Mem_eq_ofNat_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At m a hfit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (IsActiveBuilder.u64At_lt m a)]

private theorem u64At_store64Mem_apart (m : Lantern.Reference.Memory) (dst : Nat) (v : BitVec 64)
    (src : Nat) (hfit_dst : Fits dst 8) (hfit_src : Fits src 8) (hap : Apart dst 8 src 8) :
    u64At (store64Mem m (addr dst) v) src = u64At m src := by
  apply u64At_eq_of_agree
  intro j hj
  apply store64Mem_outside m dst v hfit_dst
  have hw := within_of_add hfit_src hj
  intro hwd
  unfold Apart at hap; unfold Within at hwd hw; omega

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

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem sltiu1_add1_eq {w : Nat} (hw : w < 2 ^ 64) :
    (if (BitVec.ofNat 64 w + 1#64).toNat < ((1#12 : BitVec 12).signExtend 64).toNat
      then (1#64 : BitVec 64) else 0#64) =
    if w = farFutureEpoch then 1#64 else 0#64 := by
  have h1 : ((1#12 : BitVec 12).signExtend 64).toNat = 1 := by decide
  have hadd : (BitVec.ofNat 64 w + 1#64).toNat = (w + 1) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    simp
  rw [h1, hadd]
  have hfar : farFutureEpoch = 2 ^ 64 - 1 := by decide
  by_cases heq : w = farFutureEpoch
  · have hmod : (farFutureEpoch + 1) % 2 ^ 64 = 0 := by rw [hfar]
    simp [heq, hmod]
  · have hpos : 1 ≤ (w + 1) % 2 ^ 64 := by
      have : w + 1 < 2 ^ 64 := by rw [hfar] at heq; omega
      rw [Nat.mod_eq_of_lt this]; omega
    have hnot : ¬((w + 1) % 2 ^ 64 < 1) := by omega
    simp [hnot, heq]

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
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by cases p <;> simp [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega),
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
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by cases p <;> simp [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega),
    hpc ▸ hpl.1.offset (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by omega)⟩

private theorem step_cld11 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x618c#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (eaNat : Nat) (hea : s.reg 11#5 = addr eaNat)
    (hfit : Fits eaNat 8) (hal : eaNat % 8 = 0)
    (hwin : RAMWindow (addr eaNat) 8) (hspan : canReadSpan canRead (addr eaNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCld11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCld11) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x618c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  have h1 : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := rfl
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 11#5, false, 8))
  have hexp : (executeSupported iCld11).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iCld11, exp]
    simp [h1, zero_extend, Sail.BitVec.zeroExtend]
  have ha_eq : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr eaNat := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hea]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : eaNat < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 11#5 (read64Mem s.mem (s.reg 11#5))) := by
    have he := execute_LOAD8_RAM next s 11#5 11#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (ha_eq ▸ hwin) hal_a (ha_eq ▸ hspan)
    simpa [exp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCld11 exp 11#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x618c#16 hread2 (by decide) iCld11 (dec_cld11 m hboard) hret, hb', hag'⟩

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

private theorem step_i_lui {canRead : Addr → Nat → Bool}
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
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd ((imm +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_c_lui {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LUI (imm6, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_LUI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_U (.UTYPE (imm6.signExtend 20, .Regidx rd, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd ((imm6.signExtend 20 +++ 0#12).signExtend 64)) := by
    simpa [exp] using exec_UTYPE_LUI next (imm6.signExtend 20) rd
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 ins exp rd ((imm6.signExtend 20 +++ 0#12).signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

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
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd (s.reg rs1 + imm12.signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_sltiu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .SLTIU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .SLTIU))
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
  let res : Addr := if (s.reg rs1).toNat < (imm12.signExtend 64).toNat then 1#64 else 0#64
  have hexec : (executeSupported ins).run next = .ok (.Retire_Success ()) (writeGpr next rd res) := by
    simpa [ins, res] using exec_ITYPE next s (hagree.regs.next pc') imm12 rs1 rd .SLTIU
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd res hexec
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
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rsd (s.reg rsd + s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_caddi6 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x0305#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCaddi6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCaddi6) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x0305#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE ((1#6 : BitVec 6).signExtend 12, .Regidx 6#5, .Regidx 6#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCaddi6).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (s.reg 6#5 + (1#6 : BitVec 6).signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') ((1#6 : BitVec 6).signExtend 12) 6#5 6#5 .ADDI
    have himm : ((1#6 : BitVec 6).signExtend 12).signExtend 64 = (1#6 : BitVec 6).signExtend 64 := by decide
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCaddi6 exp 6#5 (s.reg 6#5 + (1#6 : BitVec 6).signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x0305#16 hread2 (by decide) iCaddi6 (dec_caddi6 m hboard) hret, hb', hag'⟩

private theorem step_mul {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x02658333#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iMul) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iMul) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x02658333#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let prod := BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 6#5).toNat) % 2 ^ 64)
  have hexec : (executeSupported iMul).run next = .ok (.Retire_Success ()) (writeGpr next 6#5 prod) := by
    have he := exec_MUL_run next s (hagree.regs.next pc') 6#5 11#5 6#5
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
    simpa [iMul, mult_signed_low, prod] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iMul 6#5 prod hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x02658333#32 hread4 hnrvc' iMul (dec_mul m hboard) hret, hb', hag'⟩

private theorem step_sd0 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (src : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_S (.STORE (0#12, .Regidx src, .Regidx 12#5, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (dstNat : Nat) (hdst : s.reg 12#5 = addr dstNat)
    (hfit : Fits dstNat 8) (hal : dstNat % 8 = 0)
    (hwin : RAMWindow (addr dstNat) 8) :
    let ins := instruction.Make_instruction_S (.STORE (0#12, .Regidx src, .Regidx 12#5, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr dstNat := by
    rw [h0, BitVec.add_zero, hdst]
  have hal_a : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : dstNat < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src 12#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  have hcpu : { pc := s.pc + 4#64, regs := s.regs, mem := store64Mem s.mem (s.reg 12#5) (s.reg src) } = cpuStep s ins := by
    simp [ins, cpuStep_sd, cpuAdvance]
  change StateAgrees canRead m' { pc := s.pc + 4#64, regs := s.regs, mem := store64Mem s.mem (s.reg 12#5) (s.reg src) } at hag'
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_bgeu_gen {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm13 : BitVec 13) (rs2 rs1 : Reg)
    (himm_even : (imm13.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU))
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
  have hexec0 := run_BTYPE_BGEU next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 imm13 himm_even hm2
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true then
          setNextPC next (s.pc + imm13.signExtend 64)
        else next) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat))
      (s.pc + imm13.signExtend 64) hexec
  have hcpu : { s with pc := if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true
        then s.pc + imm13.signExtend 64 else pc' } = cpuStep s ins := by
    rw [cpuStep_bgeu]
    by_cases hcmp : (s.reg rs2).toNat ≤ (s.reg rs1).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' ins hdec hret, hb', hag'⟩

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
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, .Regidx 0#5, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm6.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) 0#5 rd .ADDI
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have himm : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm6
    simpa [exp, h0, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (imm6.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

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

/-! ## Reference Run Shape & Prefix/Mid/Tail Verification -/

private def runAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let accIdx : DataAccess := ⟨false, addr a.builderIndex, 8⟩
  let accCnt : DataAccess := ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩
  let accPtr : DataAccess := ⟨false, addr (a.state + buildersOffset a.preset), 8⟩
  if buildersCount m a ≤ builderIndexVal m a then
    [accIdx, accCnt, accPtr]
  else
    let accOut0 : DataAccess := ⟨true, addr a.out, 8⟩
    let accDep : DataAccess := ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩
    let accFin : DataAccess := ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩
    if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a) then
      [accIdx, accCnt, accPtr, accOut0, accDep, accFin]
    else
      let accWe : DataAccess := ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩
      let accOut1 : DataAccess := ⟨true, addr a.out, 8⟩
      [accIdx, accCnt, accPtr, accOut0, accDep, accFin, accWe, accOut1]

private def runSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if buildersCount m a ≤ builderIndexVal m a then 13
  else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a) then 23
  else 27

private theorem runSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    runSteps m a ≤ stepBound m a := by
  unfold runSteps stepBound
  split
  · omega
  · split <;> omega

private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hboard0 : ScalarBoard e.sail) (hram0 : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hagree0 : StateAgrees e.canRead e.sail e.cpu)
    (hpl0 : CodePlaced a.preset e.base e.cpu.mem)
    (him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hentry : e.entryOffset = 0) :
    ∃ mPre sPre evsPre,
      ScalarBoard mPre ∧
      StateAgrees e.canRead mPre sPre ∧
      CodePlaced a.preset e.base sPre.mem ∧
      sPre.mem = m ∧
      sPre.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (tailFailBase a.preset)
        else e.base + BitVec.ofNat 64 (midBase a.preset)) ∧
      sPre.reg 1#5 = e.cpu.reg 1#5 ∧
      sPre.reg 2#5 = e.cpu.reg 2#5 ∧
      sPre.reg 5#5 = addr (a.state + buildersPartOffset m a) ∧
      sPre.reg 10#5 = addr a.state ∧
      sPre.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) ∧
      sPre.reg 12#5 = addr a.out ∧
      (∀ r ∈ lp64dPreservedRegs, sPre.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ mF sF evsRest, SailWalk e.canRead mPre sPre mF sF evsRest →
        SailWalk e.canRead e.sail e.cpu mF sF (evsPre ++ evsRest)) ∧
      evsPre.length = 11 ∧
      evsPre.flatMap Event.accesses =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩] ∧
      (∀ ev ∈ evsPre, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evsPre = [] := by
  have hmem0 : e.cpu.mem = m := funext hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, IsActiveBuilder.argsList] using hadm.argRegs 0 (by simp [argsList, IsActiveBuilder.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.builderIndex := by
    simpa [argsList, IsActiveBuilder.argsList] using hadm.argRegs 1 (by simp [argsList, IsActiveBuilder.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, IsActiveBuilder.argsList] using hadm.argRegs 2 (by simp [argsList, IsActiveBuilder.argsList])
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_cnt : Fits (a.state + buildersCountOffset a.preset) 8 :=
    fits_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset)
  have hfit_ptr : Fits (a.state + buildersOffset a.preset) 8 :=
    fits_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset)
  have hal_idx : a.builderIndex % 8 = 0 := hent.2.2.2.2.2.1
  have hal_cnt : (a.state + buildersCountOffset a.preset) % 8 = 0 := by
    have h8 := hent.1; have ha := builders_count_offset_aligned a.preset; omega
  have hal_ptr : (a.state + buildersOffset a.preset) % 8 = 0 := by
    have h8 := hent.1; have ha := builders_offset_aligned a.preset; omega
  have hcan_read := hadm.readPerm
  have hspan_idx : canReadSpan e.canRead (addr a.builderIndex) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj => hcan_read _ (Or.inr (Or.inr (within_of_add hfit_idx hj)))
  have hspan_cnt : canReadSpan e.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
  have hspan_ptr : canReadSpan e.canRead (addr (a.state + buildersOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
  have hwin_idx : RAMWindow (addr a.builderIndex) 8 :=
    ramWindow_8_of_pointwise hram0 a.builderIndex hfit_idx fun j hj =>
      hcan_read _ (Or.inr (Or.inr (within_of_add hfit_idx hj)))
  have hwin_cnt : RAMWindow (addr (a.state + buildersCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.state + buildersCountOffset a.preset) hfit_cnt fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
  have hwin_ptr : RAMWindow (addr (a.state + buildersOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.state + buildersOffset a.preset) hfit_ptr fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hcnt_lt : buildersCount m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hpart_lt : buildersPartOffset m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  cases hp : a.preset
  · -- Mainnet prefix (0x00..0x20, 11 instructions)
    have hpl0' : CodePlaced .mainnet e.base e.cpu.mem := hp ▸ hpl0
    have him0' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him0
    -- 0x00: c.ld a1, 0(a1)
    obtain ⟨m1, hst1, hb1, hag1⟩ :=
      step_cld11 .mainnet e.sail e.cpu e.base 0x00 (by decide) (by decide) mh_00
        hboard0 hagree0 hpl0' him0' hpc0 a.builderIndex ha1 hfit_idx hal_idx hwin_idx hspan_idx
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCld11 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := by rw [hs1, cpuStep_cld11]; exact hpl0'
    have hs1_mem : s1.mem = m := by rw [hs1, cpuStep_cld11]; exact hmem0
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by rw [hs1, cpuStep_cld11]; dsimp [cpuAdvance]; rw [hpc0]; exact pc_step e.base 0 2
    have hs1_11 : s1.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs1, cpuStep_cld11, cpuPut_reg_eq _ (by decide), ha1, hmem0]; exact read64Mem_eq_ofNat_u64At m _ hfit_idx
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact ha0
    have hs1_12 : s1.reg 12#5 = addr a.out := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact ha2
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; obtain ⟨h0, _, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ h0 (lp64d_preserved_ne hr).2.2.2.2.2.2.1]; rfl
    -- 0x02: lui a7, 0x29c
    obtain ⟨m2, hst2, hb2, hag2⟩ :=
      step_i_lui .mainnet m1 s1 e.base 0x02 (by decide) (by decide) 0x0029c8b7#32 mw_02 (by decide)
        0x0029c#20 17#5 (dec_luiM m1 hb1) hb1 hag1 hs1_pl him0' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLuiM := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := by rw [hs2, cpuStep_lui]; exact hs1_pl
    have hs2_mem : s2.mem = m := by rw [hs2, cpuStep_lui]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by rw [hs2, cpuStep_lui]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base 2 4
    have hs2_17 : s2.reg 17#5 = 0x29c000#64 := by rw [hs2, cpuStep_lui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs2, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_12
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2, cpuStep_lui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs1_pres r hr
    -- 0x06: addi a7, a7, 0x500
    obtain ⟨m3, hst3, hb3, hag3⟩ :=
      step_i_addi .mainnet m2 s2 e.base 0x06 (by decide) (by decide) 0x50088893#32 mw_06 (by decide)
        0x500#12 17#5 17#5 (dec_addi_500 m2 hb2) hb2 hag2 hs2_pl him0' hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iAddi17 0x500#12) := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_pl : CodePlaced .mainnet e.base s3.mem := by rw [hs3, cpuStep_addi]; exact hs2_pl
    have hs3_mem : s3.mem = m := by rw [hs3, cpuStep_addi]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by rw [hs3, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base 6 4
    have hs3_17 : s3.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
      rw [hs3, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs2_17]; rfl
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
    have hs3_11 : s3.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_11
    have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_12
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs2_pres r hr
    -- 0x0a: c.add a7, a0
    obtain ⟨m4, hst4, hb4, hag4⟩ :=
      step_c_add .mainnet m3 s3 e.base 0x0a (by decide) (by decide) 0x98aa#16 mh_0a (by decide)
        17#5 10#5 (dec_cadd17 m3 hb3) hb3 hag3 hs3_pl him0' hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCadd17 := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_pl : CodePlaced .mainnet e.base s4.mem := by rw [hs4, cpuStep_cadd]; exact hs3_pl
    have hs4_mem : s4.mem = m := by rw [hs4, cpuStep_cadd]; exact hs3_mem
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by rw [hs4, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base 10 2
    have hs4_17 : s4.reg 17#5 = addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs4, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_10
    have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_11
    have hs4_12 : s4.reg 12#5 = addr a.out := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_12
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_2
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs3_pres r hr
    -- 0x0c: ld t1, 0(a7)
    have hea4 : s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersCountOffset .mainnet) := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs4_17]
    obtain ⟨m5, hst5, hb5, hag5⟩ :=
      step_i_ld_off .mainnet m4 s4 e.base 0x0c (by decide) (by decide) 0x0008b303#32 mw_0c (by decide)
        0#12 17#5 6#5 (dec_ld6 m4 hb4) hb4 hag4 hs4_pl him0' hs4_pc
        (a.state + buildersCountOffset .mainnet) hea4 (hp ▸ hfit_cnt) (hp ▸ hal_cnt) (hp ▸ hwin_cnt) (hp ▸ hspan_cnt)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLd6 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pl : CodePlaced .mainnet e.base s5.mem := by rw [hs5, cpuStep_ld]; exact hs4_pl
    have hs5_mem : s5.mem = m := by rw [hs5, cpuStep_ld]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by rw [hs5, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base 12 4
    have hs5_6 : s5.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs5, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea4, hs4_mem]
      simpa [buildersCount, hp] using read64Mem_eq_ofNat_u64At m (a.state + buildersCountOffset .mainnet) (hp ▸ hfit_cnt)
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_10
    have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_11
    have hs5_12 : s5.reg 12#5 = addr a.out := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_12
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs4_pres r hr
    -- 0x10: lui a7, 0x29c
    obtain ⟨m6, hst6, hb6, hag6⟩ :=
      step_i_lui .mainnet m5 s5 e.base 0x10 (by decide) (by decide) 0x0029c8b7#32 mw_10 (by decide)
        0x0029c#20 17#5 (dec_luiM m5 hb5) hb5 hag5 hs5_pl him0' hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLuiM := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := by rw [hs6, cpuStep_lui]; exact hs5_pl
    have hs6_mem : s6.mem = m := by rw [hs6, cpuStep_lui]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by rw [hs6, cpuStep_lui]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base 16 4
    have hs6_17 : s6.reg 17#5 = 0x29c000#64 := by rw [hs6, cpuStep_lui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs6_6 : s6.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_6
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
    have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_11
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_12
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs5_pres r hr
    -- 0x14: addi a7, a7, 0x4f8
    obtain ⟨m7, hst7, hb7, hag7⟩ :=
      step_i_addi .mainnet m6 s6 e.base 0x14 (by decide) (by decide) 0x4f888893#32 mw_14 (by decide)
        0x4f8#12 17#5 17#5 (dec_addi_4f8 m6 hb6) hb6 hag6 hs6_pl him0' hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iAddi17 0x4f8#12) := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := by rw [hs7, cpuStep_addi]; exact hs6_pl
    have hs7_mem : s7.mem = m := by rw [hs7, cpuStep_addi]; exact hs6_mem
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by rw [hs7, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base 20 4
    have hs7_17 : s7.reg 17#5 = BitVec.ofNat 64 (buildersOffset .mainnet) := by
      rw [hs7, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs6_17]; rfl
    have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_6
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
    have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_11
    have hs7_12 : s7.reg 12#5 = addr a.out := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_12
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs6_pres r hr
    -- 0x18: c.add a7, a0
    obtain ⟨m8, hst8, hb8, hag8⟩ :=
      step_c_add .mainnet m7 s7 e.base 0x18 (by decide) (by decide) 0x98aa#16 mh_18 (by decide)
        17#5 10#5 (dec_cadd17 m7 hb7) hb7 hag7 hs7_pl him0' hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCadd17 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_pl : CodePlaced .mainnet e.base s8.mem := by rw [hs8, cpuStep_cadd]; exact hs7_pl
    have hs8_mem : s8.mem = m := by rw [hs8, cpuStep_cadd]; exact hs7_mem
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by rw [hs8, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs7_pc]; exact pc_step e.base 24 2
    have hs8_17 : s8.reg 17#5 = addr (a.state + buildersOffset .mainnet) := by
      rw [hs8, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs7_17, hs7_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs8_6 : s8.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_6
    have hs8_10 : s8.reg 10#5 = addr a.state := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_10
    have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_11
    have hs8_12 : s8.reg 12#5 = addr a.out := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_12
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs7_pres r hr
    -- 0x1a: ld t0, 0(a7)
    have hea8 : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersOffset .mainnet) := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs8_17]
    obtain ⟨m9, hst9, hb9, hag9⟩ :=
      step_i_ld_off .mainnet m8 s8 e.base 0x1a (by decide) (by decide) 0x0008b283#32 mw_1a (by decide)
        0#12 17#5 5#5 (dec_ld5 m8 hb8) hb8 hag8 hs8_pl him0' hs8_pc
        (a.state + buildersOffset .mainnet) hea8 (hp ▸ hfit_ptr) (hp ▸ hal_ptr) (hp ▸ hwin_ptr) (hp ▸ hspan_ptr)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLd5 := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_pl : CodePlaced .mainnet e.base s9.mem := by rw [hs9, cpuStep_ld]; exact hs8_pl
    have hs9_mem : s9.mem = m := by rw [hs9, cpuStep_ld]; exact hs8_mem
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1e := by rw [hs9, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs8_pc]; exact pc_step e.base 26 4
    have hs9_5 : s9.reg 5#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs9, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea8, hs8_mem]
      simpa [buildersPartOffset, hp] using read64Mem_eq_ofNat_u64At m (a.state + buildersOffset .mainnet) (hp ▸ hfit_ptr)
    have hs9_6 : s9.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_6
    have hs9_10 : s9.reg 10#5 = addr a.state := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_10
    have hs9_11 : s9.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_11
    have hs9_12 : s9.reg 12#5 = addr a.out := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_12
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs8_pres r hr
    -- 0x1e: c.add t0, a0
    obtain ⟨m10, hst10, hb10, hag10⟩ :=
      step_c_add .mainnet m9 s9 e.base 0x1e (by decide) (by decide) 0x92aa#16 mh_1e (by decide)
        5#5 10#5 (dec_cadd5 m9 hb9) hb9 hag9 hs9_pl him0' hs9_pc
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCadd5 := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_pl : CodePlaced .mainnet e.base s10.mem := by rw [hs10, cpuStep_cadd]; exact hs9_pl
    have hs10_mem : s10.mem = m := by rw [hs10, cpuStep_cadd]; exact hs9_mem
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by rw [hs10, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs9_pc]; exact pc_step e.base 30 2
    have hs10_5 : s10.reg 5#5 = addr (a.state + buildersPartOffset m a) := by
      rw [hs10, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs9_5, hs9_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs10_6 : s10.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_6
    have hs10_10 : s10.reg 10#5 = addr a.state := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_10
    have hs10_11 : s10.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_11
    have hs10_12 : s10.reg 12#5 = addr a.out := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_12
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_2
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs9_pres r hr
    -- 0x20: bgeu a1, t1, pc+58
    obtain ⟨m11, hst11, hb11, hag11⟩ :=
      step_bgeu_gen .mainnet m10 s10 e.base 0x20 (by decide) (by decide) 0x0265fd63#32 mw_20 (by decide)
        58#13 6#5 11#5 (by decide) (dec_bgeu58 m10 hb10) hb10 hag10 hs10_pl him0' hs10_pc
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iBgeu58 := ⟨_, rfl⟩
    rw [← hs11] at hag11
    have hs11_pl : CodePlaced .mainnet e.base s11.mem := by rw [hs11, cpuStep_bgeu]; exact hs10_pl
    have hs11_mem : s11.mem = m := by rw [hs11, cpuStep_bgeu]; exact hs10_mem
    have hs11_pc : s11.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (tailFailBase .mainnet)
        else e.base + BitVec.ofNat 64 (midBase .mainnet)) := by
      rw [hs11, cpuStep_bgeu, hs10_6, hs10_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt hidx_lt]
      by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp only [hge, ↓reduceIte, hs10_pc, tailFailBase, show (58#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 58 from by decide]
        exact pc_step e.base 0x20 58
      · simp only [hge, ↓reduceIte, midBase, cpuAdvance, hs10_pc]
        exact pc_step e.base 0x20 4
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11, cpuStep_bgeu]; exact hs10_1
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11, cpuStep_bgeu]; exact hs10_2
    have hs11_5 : s11.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs11, cpuStep_bgeu]; exact hs10_5
    have hs11_10 : s11.reg 10#5 = addr a.state := by rw [hs11, cpuStep_bgeu]; exact hs10_10
    have hs11_11 : s11.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs11, cpuStep_bgeu]; exact hs10_11
    have hs11_12 : s11.reg 12#5 = addr a.out := by rw [hs11, cpuStep_bgeu]; exact hs10_12
    have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs11, cpuStep_bgeu]; exact hs10_pres r hr
    let evsPre : List Event := [
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCld11, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLuiM, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iAddi17 0x500#12), none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCadd17, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLd6, none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLuiM, none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iAddi17 0x4f8#12), none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCadd17, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd5, none⟩,
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCadd5, none⟩,
      ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iBgeu58, none⟩]
    refine ⟨m11, s11, evsPre, hb11, hag11, hs11_pl, hs11_mem, hs11_pc, hs11_1, hs11_2, hs11_5,
      hs11_10, hs11_11, hs11_12, hs11_pres, ?_, rfl, ?_, ?_, ?_⟩
    · intro mF sF evsRest hrest
      exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
        (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
          (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 (.step rfl hst9 hs9 hag9
            (.step rfl hst10 hs10 hag10 (.step rfl hst11 hs11 hag11 hrest))))))))))
    · simp [evsPre, dataAccessesAt, ha1, hs4_17, hs8_17]
    · intro ev hev
      simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hs4_2
      · exact hs5_2
      · exact hs6_2
      · exact hs7_2
      · exact hs8_2
      · exact hs9_2
      · exact hs10_2
    · simp [evsPre, Contract.calls]
  · -- Minimal prefix (0x00..0x1c, 11 instructions)
    have hpl0' : CodePlaced .minimal e.base e.cpu.mem := hp ▸ hpl0
    have him0' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him0
    -- 0x00: c.ld a1, 0(a1)
    obtain ⟨m1, hst1, hb1, hag1⟩ :=
      step_cld11 .minimal e.sail e.cpu e.base 0x00 (by decide) (by decide) nh_00
        hboard0 hagree0 hpl0' him0' hpc0 a.builderIndex ha1 hfit_idx hal_idx hwin_idx hspan_idx
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCld11 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pl : CodePlaced .minimal e.base s1.mem := by rw [hs1, cpuStep_cld11]; exact hpl0'
    have hs1_mem : s1.mem = m := by rw [hs1, cpuStep_cld11]; exact hmem0
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by rw [hs1, cpuStep_cld11]; dsimp [cpuAdvance]; rw [hpc0]; exact pc_step e.base 0 2
    have hs1_11 : s1.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs1, cpuStep_cld11, cpuPut_reg_eq _ (by decide), ha1, hmem0]; exact read64Mem_eq_ofNat_u64At m _ hfit_idx
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact ha0
    have hs1_12 : s1.reg 12#5 = addr a.out := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact ha2
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; obtain ⟨h0, _, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs1, cpuStep_cld11, cpuPut_reg_ne _ h0 (lp64d_preserved_ne hr).2.2.2.2.2.2.1]; rfl
    -- 0x02: c.lui a7, 3
    obtain ⟨m2, hst2, hb2, hag2⟩ :=
      step_c_lui .minimal m1 s1 e.base 0x02 (by decide) (by decide) 0x688d#16 nh_02 (by decide)
        3#6 17#5 (dec_clui3 m1 hb1) hb1 hag1 hs1_pl him0' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iClui3 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_pl : CodePlaced .minimal e.base s2.mem := by rw [hs2, cpuStep_clui]; exact hs1_pl
    have hs2_mem : s2.mem = m := by rw [hs2, cpuStep_clui]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x04 := by rw [hs2, cpuStep_clui]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base 2 2
    have hs2_17 : s2.reg 17#5 = 0x3000#64 := by rw [hs2, cpuStep_clui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs2, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_12
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2, cpuStep_clui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs1_pres r hr
    -- 0x04: addi a7, a7, -0x680
    obtain ⟨m3, hst3, hb3, hag3⟩ :=
      step_i_addi .minimal m2 s2 e.base 0x04 (by decide) (by decide) 0x98088893#32 nw_04 (by decide)
        0x980#12 17#5 17#5 (dec_addi_980 m2 hb2) hb2 hag2 hs2_pl him0' hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iAddi17 0x980#12) := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_pl : CodePlaced .minimal e.base s3.mem := by rw [hs3, cpuStep_addi]; exact hs2_pl
    have hs3_mem : s3.mem = m := by rw [hs3, cpuStep_addi]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by rw [hs3, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base 4 4
    have hs3_17 : s3.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .minimal) := by
      rw [hs3, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs2_17]; rfl
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
    have hs3_11 : s3.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_11
    have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_12
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs2_pres r hr
    -- 0x08: c.add a7, a0
    obtain ⟨m4, hst4, hb4, hag4⟩ :=
      step_c_add .minimal m3 s3 e.base 0x08 (by decide) (by decide) 0x98aa#16 nh_08 (by decide)
        17#5 10#5 (dec_cadd17 m3 hb3) hb3 hag3 hs3_pl him0' hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCadd17 := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_pl : CodePlaced .minimal e.base s4.mem := by rw [hs4, cpuStep_cadd]; exact hs3_pl
    have hs4_mem : s4.mem = m := by rw [hs4, cpuStep_cadd]; exact hs3_mem
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0a := by rw [hs4, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base 8 2
    have hs4_17 : s4.reg 17#5 = addr (a.state + buildersCountOffset .minimal) := by
      rw [hs4, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_10
    have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_11
    have hs4_12 : s4.reg 12#5 = addr a.out := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_12
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_2
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs3_pres r hr
    -- 0x0a: ld t1, 0(a7)
    have hea4 : s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersCountOffset .minimal) := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs4_17]
    obtain ⟨m5, hst5, hb5, hag5⟩ :=
      step_i_ld_off .minimal m4 s4 e.base 0x0a (by decide) (by decide) 0x0008b303#32 nw_0a (by decide)
        0#12 17#5 6#5 (dec_ld6 m4 hb4) hb4 hag4 hs4_pl him0' hs4_pc
        (a.state + buildersCountOffset .minimal) hea4 (hp ▸ hfit_cnt) (hp ▸ hal_cnt) (hp ▸ hwin_cnt) (hp ▸ hspan_cnt)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLd6 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pl : CodePlaced .minimal e.base s5.mem := by rw [hs5, cpuStep_ld]; exact hs4_pl
    have hs5_mem : s5.mem = m := by rw [hs5, cpuStep_ld]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by rw [hs5, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base 10 4
    have hs5_6 : s5.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs5, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea4, hs4_mem]
      simpa [buildersCount, hp] using read64Mem_eq_ofNat_u64At m (a.state + buildersCountOffset .minimal) (hp ▸ hfit_cnt)
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_10
    have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_11
    have hs5_12 : s5.reg 12#5 = addr a.out := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_12
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs4_pres r hr
    -- 0x0e: c.lui a7, 3
    obtain ⟨m6, hst6, hb6, hag6⟩ :=
      step_c_lui .minimal m5 s5 e.base 0x0e (by decide) (by decide) 0x688d#16 nh_0e (by decide)
        3#6 17#5 (dec_clui3 m5 hb5) hb5 hag5 hs5_pl him0' hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iClui3 := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pl : CodePlaced .minimal e.base s6.mem := by rw [hs6, cpuStep_clui]; exact hs5_pl
    have hs6_mem : s6.mem = m := by rw [hs6, cpuStep_clui]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x10 := by rw [hs6, cpuStep_clui]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base 14 2
    have hs6_17 : s6.reg 17#5 = 0x3000#64 := by rw [hs6, cpuStep_clui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs6_6 : s6.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_6
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
    have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_11
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_12
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs5_pres r hr
    -- 0x10: addi a7, a7, -0x688
    obtain ⟨m7, hst7, hb7, hag7⟩ :=
      step_i_addi .minimal m6 s6 e.base 0x10 (by decide) (by decide) 0x97888893#32 nw_10 (by decide)
        0x978#12 17#5 17#5 (dec_addi_978 m6 hb6) hb6 hag6 hs6_pl him0' hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iAddi17 0x978#12) := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pl : CodePlaced .minimal e.base s7.mem := by rw [hs7, cpuStep_addi]; exact hs6_pl
    have hs7_mem : s7.mem = m := by rw [hs7, cpuStep_addi]; exact hs6_mem
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by rw [hs7, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base 16 4
    have hs7_17 : s7.reg 17#5 = BitVec.ofNat 64 (buildersOffset .minimal) := by
      rw [hs7, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs6_17]; rfl
    have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_6
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
    have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_11
    have hs7_12 : s7.reg 12#5 = addr a.out := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_12
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs6_pres r hr
    -- 0x14: c.add a7, a0
    obtain ⟨m8, hst8, hb8, hag8⟩ :=
      step_c_add .minimal m7 s7 e.base 0x14 (by decide) (by decide) 0x98aa#16 nh_14 (by decide)
        17#5 10#5 (dec_cadd17 m7 hb7) hb7 hag7 hs7_pl him0' hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCadd17 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_pl : CodePlaced .minimal e.base s8.mem := by rw [hs8, cpuStep_cadd]; exact hs7_pl
    have hs8_mem : s8.mem = m := by rw [hs8, cpuStep_cadd]; exact hs7_mem
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x16 := by rw [hs8, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs7_pc]; exact pc_step e.base 20 2
    have hs8_17 : s8.reg 17#5 = addr (a.state + buildersOffset .minimal) := by
      rw [hs8, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs7_17, hs7_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs8_6 : s8.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_6
    have hs8_10 : s8.reg 10#5 = addr a.state := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_10
    have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_11
    have hs8_12 : s8.reg 12#5 = addr a.out := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_12
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs7_pres r hr
    -- 0x16: ld t0, 0(a7)
    have hea8 : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersOffset .minimal) := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs8_17]
    obtain ⟨m9, hst9, hb9, hag9⟩ :=
      step_i_ld_off .minimal m8 s8 e.base 0x16 (by decide) (by decide) 0x0008b283#32 nw_16 (by decide)
        0#12 17#5 5#5 (dec_ld5 m8 hb8) hb8 hag8 hs8_pl him0' hs8_pc
        (a.state + buildersOffset .minimal) hea8 (hp ▸ hfit_ptr) (hp ▸ hal_ptr) (hp ▸ hwin_ptr) (hp ▸ hspan_ptr)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLd5 := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_pl : CodePlaced .minimal e.base s9.mem := by rw [hs9, cpuStep_ld]; exact hs8_pl
    have hs9_mem : s9.mem = m := by rw [hs9, cpuStep_ld]; exact hs8_mem
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1a := by rw [hs9, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs8_pc]; exact pc_step e.base 22 4
    have hs9_5 : s9.reg 5#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs9, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea8, hs8_mem]
      simpa [buildersPartOffset, hp] using read64Mem_eq_ofNat_u64At m (a.state + buildersOffset .minimal) (hp ▸ hfit_ptr)
    have hs9_6 : s9.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_6
    have hs9_10 : s9.reg 10#5 = addr a.state := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_10
    have hs9_11 : s9.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_11
    have hs9_12 : s9.reg 12#5 = addr a.out := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_12
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs8_pres r hr
    -- 0x1a: c.add t0, a0
    obtain ⟨m10, hst10, hb10, hag10⟩ :=
      step_c_add .minimal m9 s9 e.base 0x1a (by decide) (by decide) 0x92aa#16 nh_1a (by decide)
        5#5 10#5 (dec_cadd5 m9 hb9) hb9 hag9 hs9_pl him0' hs9_pc
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCadd5 := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_pl : CodePlaced .minimal e.base s10.mem := by rw [hs10, cpuStep_cadd]; exact hs9_pl
    have hs10_mem : s10.mem = m := by rw [hs10, cpuStep_cadd]; exact hs9_mem
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x1c := by rw [hs10, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs9_pc]; exact pc_step e.base 26 2
    have hs10_5 : s10.reg 5#5 = addr (a.state + buildersPartOffset m a) := by
      rw [hs10, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs9_5, hs9_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs10_6 : s10.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_6
    have hs10_10 : s10.reg 10#5 = addr a.state := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_10
    have hs10_11 : s10.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_11
    have hs10_12 : s10.reg 12#5 = addr a.out := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_12
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_2
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs9_pres r hr
    -- 0x1c: bgeu a1, t1, pc+56
    obtain ⟨m11, hst11, hb11, hag11⟩ :=
      step_bgeu_gen .minimal m10 s10 e.base 0x1c (by decide) (by decide) 0x0265fc63#32 nw_1c (by decide)
        56#13 6#5 11#5 (by decide) (dec_bgeu56 m10 hb10) hb10 hag10 hs10_pl him0' hs10_pc
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iBgeu56 := ⟨_, rfl⟩
    rw [← hs11] at hag11
    have hs11_pl : CodePlaced .minimal e.base s11.mem := by rw [hs11, cpuStep_bgeu]; exact hs10_pl
    have hs11_mem : s11.mem = m := by rw [hs11, cpuStep_bgeu]; exact hs10_mem
    have hs11_pc : s11.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (tailFailBase .minimal)
        else e.base + BitVec.ofNat 64 (midBase .minimal)) := by
      rw [hs11, cpuStep_bgeu, hs10_6, hs10_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt hidx_lt]
      by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp only [hge, ↓reduceIte, hs10_pc, tailFailBase, show (56#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 56 from by decide]
        exact pc_step e.base 0x1c 56
      · simp only [hge, ↓reduceIte, midBase, cpuAdvance, hs10_pc]
        exact pc_step e.base 0x1c 4
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11, cpuStep_bgeu]; exact hs10_1
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11, cpuStep_bgeu]; exact hs10_2
    have hs11_5 : s11.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs11, cpuStep_bgeu]; exact hs10_5
    have hs11_10 : s11.reg 10#5 = addr a.state := by rw [hs11, cpuStep_bgeu]; exact hs10_10
    have hs11_11 : s11.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs11, cpuStep_bgeu]; exact hs10_11
    have hs11_12 : s11.reg 12#5 = addr a.out := by rw [hs11, cpuStep_bgeu]; exact hs10_12
    have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs11, cpuStep_bgeu]; exact hs10_pres r hr
    let evsPre : List Event := [
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCld11, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iClui3, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iAddi17 0x980#12), none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCadd17, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLd6, none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iClui3, none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iAddi17 0x978#12), none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCadd17, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd5, none⟩,
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCadd5, none⟩,
      ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iBgeu56, none⟩]
    refine ⟨m11, s11, evsPre, hb11, hag11, hs11_pl, hs11_mem, hs11_pc, hs11_1, hs11_2, hs11_5,
      hs11_10, hs11_11, hs11_12, hs11_pres, ?_, rfl, ?_, ?_, ?_⟩
    · intro mF sF evsRest hrest
      exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
        (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
          (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 (.step rfl hst9 hs9 hag9
            (.step rfl hst10 hs10 hag10 (.step rfl hst11 hs11 hag11 hrest))))))))))
    · simp [evsPre, dataAccessesAt, ha1, hs4_17, hs8_17]
    · intro ev hev
      simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hs4_2
      · exact hs5_2
      · exact hs6_2
      · exact hs7_2
      · exact hs8_2
      · exact hs9_2
      · exact hs10_2
    · simp [evsPre, Contract.calls]

private theorem eval_mid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hram0 : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart_img : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hlt : builderIndexVal m a < buildersCount m a)
    (mPre : SailMachine) (sPre : CPU)
    (hbPre : ScalarBoard mPre) (hagPre : StateAgrees e.canRead mPre sPre)
    (hplPre : CodePlaced a.preset e.base sPre.mem)
    (hmemPre : sPre.mem = m)
    (hpcPre : sPre.pc = e.base + BitVec.ofNat 64 (midBase a.preset))
    (hs1Pre : sPre.reg 1#5 = e.cpu.reg 1#5)
    (hs2Pre : sPre.reg 2#5 = e.cpu.reg 2#5)
    (hs5Pre : sPre.reg 5#5 = addr (a.state + buildersPartOffset m a))
    (hs10Pre : sPre.reg 10#5 = addr a.state)
    (hs11Pre : sPre.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a))
    (hs12Pre : sPre.reg 12#5 = addr a.out)
    (hpresPre : ∀ r ∈ lp64dPreservedRegs, sPre.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mMid sMid evsMid,
      ScalarBoard mMid ∧
      StateAgrees e.canRead mMid sMid ∧
      CodePlaced a.preset e.base sMid.mem ∧
      sMid.mem = store64Mem m (addr a.out) 0#64 ∧
      sMid.pc = (if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
        then e.base + BitVec.ofNat 64 (tailOkBase a.preset)
        else e.base + BitVec.ofNat 64 (tailCheckBase a.preset)) ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      sMid.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) ∧
      sMid.reg 12#5 = addr a.out ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ mF sF evsRest, SailWalk e.canRead mMid sMid mF sF evsRest →
        SailWalk e.canRead mPre sPre mF sF (evsMid ++ evsRest)) ∧
      evsMid.length = 10 ∧
      evsMid.flatMap Event.accesses =
        [⟨true, addr a.out, 8⟩,
         ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩,
         ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩] ∧
      (∀ ev ∈ evsMid, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evsMid = [] := by
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hal_out : a.out % 8 = 0 := hent.2.2.2.2.2.2.2.1
  have hap_out_st : Apart a.out 8 a.state (beaconStateMinBytes a.preset) := hent.2.2.2.2.2.2.2.2.2.1
  have hap_out_part : Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hent.2.2.2.2.2.2.2.2.2.2.1
  have hcan_read := hadm.readPerm
  have hcan_out_1 : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hadm.writePerm _ (within_of_add hfit_out hj)).1
  have hwin_out : RAMWindow (addr a.out) 8 := ramWindow_8_of_pointwise hram0 a.out hfit_out hcan_out_1
  have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
  have hdep_off_le : builderMemBytes * builderIndexVal m a + builderDepositEpochOffset + 8 ≤ builderMemBytes * buildersCount m a := by
    have : builderDepositEpochOffset + 8 ≤ builderMemBytes := by decide
    omega
  have hfit_dep : Fits (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) 8 := by
    unfold builderAddr Fits at hfit_part ⊢; omega
  have hal_dep : (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) % 8 = 0 := by
    have h8 := hent.1; have hp8 := hent.2.2.1; unfold builderAddr builderMemBytes builderDepositEpochOffset; omega
  have hfit_fin : Fits (a.state + finalizedCheckpointEpochOffset a.preset) 8 :=
    fits_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset)
  have hal_fin : (a.state + finalizedCheckpointEpochOffset a.preset) % 8 = 0 := by
    have h8 := hent.1; have ha := finalized_offset_aligned a.preset; omega
  have hspan_dep : canReadSpan e.canRead (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderDepositEpochOffset (by decide) j hj)))
  have hwin_dep : RAMWindow (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_dep fun j hj =>
      hcan_read _ (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderDepositEpochOffset (by decide) j hj)))
  have hspan_fin : canReadSpan e.canRead (addr (a.state + finalizedCheckpointEpochOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj))
  have hwin_fin : RAMWindow (addr (a.state + finalizedCheckpointEpochOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_fin fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj))
  have hap_out_dep : Apart a.out 8 (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) 8 := by
    unfold Apart at hap_out_part ⊢; unfold Fits at hfit_part; unfold builderAddr; omega
  have hap_out_fin : Apart a.out 8 (a.state + finalizedCheckpointEpochOffset a.preset) 8 := by
    have := finalized_offset_fits a.preset
    unfold Apart at hap_out_st ⊢; unfold Fits at hfit_st; omega
  have hdep_lt : builderDepositEpoch m a (builderIndexVal m a) < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hfin_lt : finalizedCheckpointEpoch m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hmul_eq : BitVec.ofNat 64 ((builderIndexVal m a * 96) % 2 ^ 64) =
      BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
    have hlt64 : builderMemBytes * builderIndexVal m a < 2 ^ 64 := by
      unfold Fits at hfit_part; unfold builderMemBytes at *; omega
    rw [Nat.mul_comm (builderIndexVal m a) 96]
    change BitVec.ofNat 64 ((builderMemBytes * builderIndexVal m a) % 2 ^ 64) = _
    rw [Nat.mod_eq_of_lt hlt64]
  cases hp : a.preset
  · -- Mainnet mid (0x24..0x44, 10 instructions)
    have hpl' : CodePlaced .mainnet e.base sPre.mem := hp ▸ hplPre
    have him' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him0
    have hpc' : sPre.pc = e.base + BitVec.ofNat 64 0x24 := by simpa [hp, midBase] using hpcPre
    -- 0x24: addi t1, zero, 0x60
    obtain ⟨m1, hst1, hb1, hag1⟩ :=
      step_i_addi .mainnet mPre sPre e.base 0x24 (by decide) (by decide) 0x06000313#32 mw_24 (by decide)
        0x060#12 0#5 6#5 (dec_addi6_60 mPre hbPre) hbPre hagPre hpl' him' hpc'
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sPre iAddi6_60 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := by rw [hs1, cpuStep_addi]; exact hpl'
    have hs1_mem : s1.mem = m := by rw [hs1, cpuStep_addi]; exact hmemPre
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x28 := by rw [hs1, cpuStep_addi]; dsimp [cpuAdvance]; rw [hpc']; exact pc_step e.base 0x24 4
    have hs1_6 : s1.reg 6#5 = 96#64 := by
      rw [hs1, cpuStep_addi, cpuPut_reg_eq _ (by decide), show sPre.reg 0#5 = 0#64 from rfl]; rfl
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1Pre
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2Pre
    have hs1_5 : s1.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5Pre
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10Pre
    have hs1_11 : s1.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11Pre
    have hs1_12 : s1.reg 12#5 = addr a.out := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12Pre
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hpresPre r hr
    -- 0x28: mul t1, a1, t1
    obtain ⟨m2, hst2, hb2, hag2⟩ :=
      step_mul .mainnet m1 s1 e.base 0x28 (by decide) (by decide) mw_28 (by decide) hb1 hag1 hs1_pl him' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iMul := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := by rw [hs2, cpuStep_mul]; exact hs1_pl
    have hs2_mem : s2.mem = m := by rw [hs2, cpuStep_mul]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x2c := by rw [hs2, cpuStep_mul]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base 0x28 4
    have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
      rw [hs2, cpuStep_mul, cpuPut_reg_eq _ (by decide), hs1_11, hs1_6]
      have h96 : (96#64 : BitVec 64).toNat = 96 := rfl
      have hidx64 : (BitVec.ofNat 64 (builderIndexVal m a)).toNat = builderIndexVal m a := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (IsActiveBuilder.u64At_lt m _)
      rw [h96, hidx64]
      exact hmul_eq
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
    have hs2_5 : s2.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_5
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
    have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_12
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs1_pres r hr
    -- 0x2c: c.add t0, t1
    obtain ⟨m3, hst3, hb3, hag3⟩ :=
      step_c_add .mainnet m2 s2 e.base 0x2c (by decide) (by decide) 0x929a#16 mh_2c (by decide)
        5#5 6#5 (dec_cadd5_6 m2 hb2) hb2 hag2 hs2_pl him' hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCadd5_6 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_pl : CodePlaced .mainnet e.base s3.mem := by rw [hs3, cpuStep_cadd]; exact hs2_pl
    have hs3_mem : s3.mem = m := by rw [hs3, cpuStep_cadd]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x2e := by rw [hs3, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base 0x2c 2
    have hs3_5 : s3.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs3, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs2_5, hs2_6]
      simp [builderAddr, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
    have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_12
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs2_pres r hr
    -- 0x2e: sd zero, 0(a2)
    have hea3 : s3.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs3_12]
    obtain ⟨m4, hst4, hb4, hag4⟩ :=
      step_sd0 .mainnet m3 s3 e.base 0x2e (by decide) (by decide) 0x00063023#32 mw_2e (by decide)
        0#5 (dec_sdZero m3 hb3) hb3 hag3 hs3_pl him' hs3_pc a.out hs3_12 hfit_out hal_out hwin_out
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iSdZero := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_mem : s4.mem = store64Mem m (addr a.out) 0#64 := by
      rw [hs4, cpuStep_sd, hs3_12, hs3_mem, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hs4_pl : CodePlaced .mainnet e.base s4.mem := by
      rw [hs4_mem]; exact codePlaced_store64 (hmemPre ▸ hpl') a.out 0#64 (hp ▸ hApart_img) hfit_out
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x32 := by
      rw [hs4, cpuStep_sd]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base 0x2e 4
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_sd]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_sd]; exact hs3_2
    have hs4_5 : s4.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs4, cpuStep_sd]; exact hs3_5
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4, cpuStep_sd]; exact hs3_10
    have hs4_12 : s4.reg 12#5 = addr a.out := by rw [hs4, cpuStep_sd]; exact hs3_12
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4, cpuStep_sd]; exact hs3_pres r hr
    -- 0x32: ld t1, 0x50(t0)
    have hea4 : s4.reg 5#5 + (0x050#12 : BitVec 12).signExtend 64 =
        addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) := by
      rw [hs4_5, show (0x050#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 builderDepositEpochOffset from rfl,
        addr, Lantern.Reference.addr, BitVec.ofNat_add]
    obtain ⟨m5, hst5, hb5, hag5⟩ :=
      step_i_ld_off .mainnet m4 s4 e.base 0x32 (by decide) (by decide) 0x0502b303#32 mw_32 (by decide)
        0x050#12 5#5 6#5 (dec_ldDep m4 hb4) hb4 hag4 hs4_pl him' hs4_pc
        (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) hea4 hfit_dep hal_dep hwin_dep hspan_dep
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLdDep := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pl : CodePlaced .mainnet e.base s5.mem := by rw [hs5, cpuStep_ld]; exact hs4_pl
    have hs5_mem : s5.mem = store64Mem m (addr a.out) 0#64 := by rw [hs5, cpuStep_ld]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x36 := by rw [hs5, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base 0x32 4
    have hs5_6 : s5.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs5, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea4, hs4_mem,
        read64Mem_eq_ofNat_u64At _ _ hfit_dep,
        u64At_store64Mem_apart m a.out 0#64 _ hfit_out hfit_dep hap_out_dep]; rfl
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
    have hs5_5 : s5.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_5
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_10
    have hs5_12 : s5.reg 12#5 = addr a.out := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_12
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs4_pres r hr
    -- 0x36: lui a7, 0x290
    obtain ⟨m6, hst6, hb6, hag6⟩ :=
      step_i_lui .mainnet m5 s5 e.base 0x36 (by decide) (by decide) 0x002908b7#32 mw_36 (by decide)
        0x00290#20 17#5 (dec_luiFinM m5 hb5) hb5 hag5 hs5_pl him' hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLuiFinM := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := by rw [hs6, cpuStep_lui]; exact hs5_pl
    have hs6_mem : s6.mem = store64Mem m (addr a.out) 0#64 := by rw [hs6, cpuStep_lui]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x3a := by rw [hs6, cpuStep_lui]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base 0x36 4
    have hs6_17 : s6.reg 17#5 = 0x290000#64 := by rw [hs6, cpuStep_lui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
    have hs6_5 : s6.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_5
    have hs6_6 : s6.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_6
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_12
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6, cpuStep_lui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs5_pres r hr
    -- 0x3a: addi a7, a7, 0x1c0
    obtain ⟨m7, hst7, hb7, hag7⟩ :=
      step_i_addi .mainnet m6 s6 e.base 0x3a (by decide) (by decide) 0x1c088893#32 mw_3a (by decide)
        0x1c0#12 17#5 17#5 (dec_addi_1c0 m6 hb6) hb6 hag6 hs6_pl him' hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iAddi17 0x1c0#12) := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := by rw [hs7, cpuStep_addi]; exact hs6_pl
    have hs7_mem : s7.mem = store64Mem m (addr a.out) 0#64 := by rw [hs7, cpuStep_addi]; exact hs6_mem
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x3e := by rw [hs7, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base 0x3a 4
    have hs7_17 : s7.reg 17#5 = BitVec.ofNat 64 (finalizedCheckpointEpochOffset .mainnet) := by
      rw [hs7, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs6_17]; rfl
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
    have hs7_5 : s7.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_5
    have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_6
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
    have hs7_12 : s7.reg 12#5 = addr a.out := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_12
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs6_pres r hr
    -- 0x3e: c.add a7, a0
    obtain ⟨m8, hst8, hb8, hag8⟩ :=
      step_c_add .mainnet m7 s7 e.base 0x3e (by decide) (by decide) 0x98aa#16 mh_3e (by decide)
        17#5 10#5 (dec_cadd17 m7 hb7) hb7 hag7 hs7_pl him' hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCadd17 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_pl : CodePlaced .mainnet e.base s8.mem := by rw [hs8, cpuStep_cadd]; exact hs7_pl
    have hs8_mem : s8.mem = store64Mem m (addr a.out) 0#64 := by rw [hs8, cpuStep_cadd]; exact hs7_mem
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x40 := by rw [hs8, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs7_pc]; exact pc_step e.base 0x3e 2
    have hs8_17 : s8.reg 17#5 = addr (a.state + finalizedCheckpointEpochOffset .mainnet) := by
      rw [hs8, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs7_17, hs7_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
    have hs8_5 : s8.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_5
    have hs8_6 : s8.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_6
    have hs8_12 : s8.reg 12#5 = addr a.out := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_12
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs7_pres r hr
    -- 0x40: ld t2, 0(a7)
    have hea8 : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + finalizedCheckpointEpochOffset .mainnet) := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs8_17]
    obtain ⟨m9, hst9, hb9, hag9⟩ :=
      step_i_ld_off .mainnet m8 s8 e.base 0x40 (by decide) (by decide) 0x0008b383#32 mw_40 (by decide)
        0#12 17#5 7#5 (dec_ld7 m8 hb8) hb8 hag8 hs8_pl him' hs8_pc
        (a.state + finalizedCheckpointEpochOffset .mainnet) hea8 (hp ▸ hfit_fin) (hp ▸ hal_fin) (hp ▸ hwin_fin) (hp ▸ hspan_fin)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLd7 := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_pl : CodePlaced .mainnet e.base s9.mem := by rw [hs9, cpuStep_ld]; exact hs8_pl
    have hs9_mem : s9.mem = store64Mem m (addr a.out) 0#64 := by rw [hs9, cpuStep_ld]; exact hs8_mem
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x44 := by rw [hs9, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs8_pc]; exact pc_step e.base 0x40 4
    have hs9_7 : s9.reg 7#5 = BitVec.ofNat 64 (finalizedCheckpointEpoch m a) := by
      rw [hs9, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea8, hs8_mem,
        read64Mem_eq_ofNat_u64At _ _ (hp ▸ hfit_fin),
        u64At_store64Mem_apart m a.out 0#64 _ hfit_out (hp ▸ hfit_fin) (hp ▸ hap_out_fin)]
      simp [finalizedCheckpointEpoch, hp]
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
    have hs9_5 : s9.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_5
    have hs9_6 : s9.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_6
    have hs9_12 : s9.reg 12#5 = addr a.out := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_12
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1]; exact hs8_pres r hr
    -- 0x44: bgeu t1, t2, pc+18
    obtain ⟨m10, hst10, hb10, hag10⟩ :=
      step_bgeu_gen .mainnet m9 s9 e.base 0x44 (by decide) (by decide) 0x00737963#32 mw_44 (by decide)
        18#13 7#5 6#5 (by decide) (dec_bgeu18 m9 hb9) hb9 hag9 hs9_pl him' hs9_pc
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iBgeu18 := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_pl : CodePlaced .mainnet e.base s10.mem := by rw [hs10, cpuStep_bgeu]; exact hs9_pl
    have hs10_mem : s10.mem = store64Mem m (addr a.out) 0#64 := by rw [hs10, cpuStep_bgeu]; exact hs9_mem
    have hs10_pc : s10.pc = (if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
        then e.base + BitVec.ofNat 64 (tailOkBase .mainnet)
        else e.base + BitVec.ofNat 64 (tailCheckBase .mainnet)) := by
      rw [hs10, cpuStep_bgeu, hs9_7, hs9_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfin_lt, Nat.mod_eq_of_lt hdep_lt]
      by_cases hdep : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp only [hdep, ↓reduceIte, hs9_pc, tailOkBase, show (18#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 18 from by decide]
        exact pc_step e.base 0x44 18
      · simp only [hdep, ↓reduceIte, tailCheckBase, cpuAdvance, hs9_pc]
        exact pc_step e.base 0x44 4
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10, cpuStep_bgeu]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10, cpuStep_bgeu]; exact hs9_2
    have hs10_5 : s10.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs10, cpuStep_bgeu]; exact hs9_5
    have hs10_12 : s10.reg 12#5 = addr a.out := by rw [hs10, cpuStep_bgeu]; exact hs9_12
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10, cpuStep_bgeu]; exact hs9_pres r hr
    let evsMid : List Event := [
      ⟨sPre.pc, sPre.reg 2#5, dataAccessesAt sPre iAddi6_60, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iMul, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd5_6, none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iSdZero, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLdDep, none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLuiFinM, none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iAddi17 0x1c0#12), none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCadd17, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd7, none⟩,
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iBgeu18, none⟩]
    refine ⟨m10, s10, evsMid, hb10, hag10, hs10_pl, hs10_mem, hs10_pc, hs10_1, hs10_2, hs10_5,
      hs10_12, hs10_pres, ?_, rfl, ?_, ?_, ?_⟩
    · intro mF sF evsRest hrest
      exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
        (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
          (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 (.step rfl hst9 hs9 hag9
            (.step rfl hst10 hs10 hag10 hrest)))))))))
    · simp [evsMid, dataAccessesAt]
      exact ⟨hs3_12, by simpa using hea4, hs8_17⟩
    · intro ev hev
      simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs2Pre
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hs4_2
      · exact hs5_2
      · exact hs6_2
      · exact hs7_2
      · exact hs8_2
      · exact hs9_2
    · simp [evsMid, Contract.calls]
  · -- Minimal mid (0x20..0x3e, 10 instructions)
    have hpl' : CodePlaced .minimal e.base sPre.mem := hp ▸ hplPre
    have him' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him0
    have hpc' : sPre.pc = e.base + BitVec.ofNat 64 0x20 := by simpa [hp, midBase] using hpcPre
    -- 0x20: addi t1, zero, 0x60
    obtain ⟨m1, hst1, hb1, hag1⟩ :=
      step_i_addi .minimal mPre sPre e.base 0x20 (by decide) (by decide) 0x06000313#32 nw_20 (by decide)
        0x060#12 0#5 6#5 (dec_addi6_60 mPre hbPre) hbPre hagPre hpl' him' hpc'
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sPre iAddi6_60 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pl : CodePlaced .minimal e.base s1.mem := by rw [hs1, cpuStep_addi]; exact hpl'
    have hs1_mem : s1.mem = m := by rw [hs1, cpuStep_addi]; exact hmemPre
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x24 := by rw [hs1, cpuStep_addi]; dsimp [cpuAdvance]; rw [hpc']; exact pc_step e.base 0x20 4
    have hs1_6 : s1.reg 6#5 = 96#64 := by
      rw [hs1, cpuStep_addi, cpuPut_reg_eq _ (by decide), show sPre.reg 0#5 = 0#64 from rfl]; rfl
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1Pre
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2Pre
    have hs1_5 : s1.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5Pre
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10Pre
    have hs1_11 : s1.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11Pre
    have hs1_12 : s1.reg 12#5 = addr a.out := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12Pre
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hpresPre r hr
    -- 0x24: mul t1, a1, t1
    obtain ⟨m2, hst2, hb2, hag2⟩ :=
      step_mul .minimal m1 s1 e.base 0x24 (by decide) (by decide) nw_24 (by decide) hb1 hag1 hs1_pl him' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iMul := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_pl : CodePlaced .minimal e.base s2.mem := by rw [hs2, cpuStep_mul]; exact hs1_pl
    have hs2_mem : s2.mem = m := by rw [hs2, cpuStep_mul]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x28 := by rw [hs2, cpuStep_mul]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base 0x24 4
    have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
      rw [hs2, cpuStep_mul, cpuPut_reg_eq _ (by decide), hs1_11, hs1_6]
      have h96 : (96#64 : BitVec 64).toNat = 96 := rfl
      have hidx64 : (BitVec.ofNat 64 (builderIndexVal m a)).toNat = builderIndexVal m a := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (IsActiveBuilder.u64At_lt m _)
      rw [h96, hidx64]
      exact hmul_eq
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
    have hs2_5 : s2.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_5
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
    have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_12
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs1_pres r hr
    -- 0x28: c.add t0, t1
    obtain ⟨m3, hst3, hb3, hag3⟩ :=
      step_c_add .minimal m2 s2 e.base 0x28 (by decide) (by decide) 0x929a#16 nh_28 (by decide)
        5#5 6#5 (dec_cadd5_6 m2 hb2) hb2 hag2 hs2_pl him' hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCadd5_6 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_pl : CodePlaced .minimal e.base s3.mem := by rw [hs3, cpuStep_cadd]; exact hs2_pl
    have hs3_mem : s3.mem = m := by rw [hs3, cpuStep_cadd]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x2a := by rw [hs3, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base 0x28 2
    have hs3_5 : s3.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs3, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs2_5, hs2_6]
      simp [builderAddr, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
    have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_12
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs2_pres r hr
    -- 0x2a: sd zero, 0(a2)
    have hea3 : s3.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs3_12]
    obtain ⟨m4, hst4, hb4, hag4⟩ :=
      step_sd0 .minimal m3 s3 e.base 0x2a (by decide) (by decide) 0x00063023#32 nw_2a (by decide)
        0#5 (dec_sdZero m3 hb3) hb3 hag3 hs3_pl him' hs3_pc a.out hs3_12 hfit_out hal_out hwin_out
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iSdZero := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_mem : s4.mem = store64Mem m (addr a.out) 0#64 := by
      rw [hs4, cpuStep_sd, hs3_12, hs3_mem, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hs4_pl : CodePlaced .minimal e.base s4.mem := by
      rw [hs4_mem]; exact codePlaced_store64 (hmemPre ▸ hpl') a.out 0#64 (hp ▸ hApart_img) hfit_out
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x2e := by
      rw [hs4, cpuStep_sd]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base 0x2a 4
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_sd]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_sd]; exact hs3_2
    have hs4_5 : s4.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs4, cpuStep_sd]; exact hs3_5
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4, cpuStep_sd]; exact hs3_10
    have hs4_12 : s4.reg 12#5 = addr a.out := by rw [hs4, cpuStep_sd]; exact hs3_12
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4, cpuStep_sd]; exact hs3_pres r hr
    -- 0x2e: ld t1, 0x50(t0)
    have hea4 : s4.reg 5#5 + (0x050#12 : BitVec 12).signExtend 64 =
        addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) := by
      rw [hs4_5, show (0x050#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 builderDepositEpochOffset from rfl,
        addr, Lantern.Reference.addr, BitVec.ofNat_add]
    obtain ⟨m5, hst5, hb5, hag5⟩ :=
      step_i_ld_off .minimal m4 s4 e.base 0x2e (by decide) (by decide) 0x0502b303#32 nw_2e (by decide)
        0x050#12 5#5 6#5 (dec_ldDep m4 hb4) hb4 hag4 hs4_pl him' hs4_pc
        (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) hea4 hfit_dep hal_dep hwin_dep hspan_dep
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLdDep := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pl : CodePlaced .minimal e.base s5.mem := by rw [hs5, cpuStep_ld]; exact hs4_pl
    have hs5_mem : s5.mem = store64Mem m (addr a.out) 0#64 := by rw [hs5, cpuStep_ld]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x32 := by rw [hs5, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base 0x2e 4
    have hs5_6 : s5.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs5, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea4, hs4_mem,
        read64Mem_eq_ofNat_u64At _ _ hfit_dep,
        u64At_store64Mem_apart m a.out 0#64 _ hfit_out hfit_dep hap_out_dep]; rfl
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
    have hs5_5 : s5.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_5
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_10
    have hs5_12 : s5.reg 12#5 = addr a.out := by rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_12
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs4_pres r hr
    -- 0x32: c.lui a7, 2
    obtain ⟨m6, hst6, hb6, hag6⟩ :=
      step_c_lui .minimal m5 s5 e.base 0x32 (by decide) (by decide) 0x6889#16 nh_32 (by decide)
        2#6 17#5 (dec_clui2 m5 hb5) hb5 hag5 hs5_pl him' hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iClui2 := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pl : CodePlaced .minimal e.base s6.mem := by rw [hs6, cpuStep_clui]; exact hs5_pl
    have hs6_mem : s6.mem = store64Mem m (addr a.out) 0#64 := by rw [hs6, cpuStep_clui]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x34 := by rw [hs6, cpuStep_clui]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base 0x32 2
    have hs6_17 : s6.reg 17#5 = 0x2000#64 := by rw [hs6, cpuStep_clui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
    have hs6_5 : s6.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_5
    have hs6_6 : s6.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_6
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_12
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6, cpuStep_clui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs5_pres r hr
    -- 0x34: addi a7, a7, -0x440
    obtain ⟨m7, hst7, hb7, hag7⟩ :=
      step_i_addi .minimal m6 s6 e.base 0x34 (by decide) (by decide) 0xbc088893#32 nw_34 (by decide)
        0xbc0#12 17#5 17#5 (dec_addi_bc0 m6 hb6) hb6 hag6 hs6_pl him' hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iAddi17 0xbc0#12) := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pl : CodePlaced .minimal e.base s7.mem := by rw [hs7, cpuStep_addi]; exact hs6_pl
    have hs7_mem : s7.mem = store64Mem m (addr a.out) 0#64 := by rw [hs7, cpuStep_addi]; exact hs6_mem
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x38 := by rw [hs7, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base 0x34 4
    have hs7_17 : s7.reg 17#5 = BitVec.ofNat 64 (finalizedCheckpointEpochOffset .minimal) := by
      rw [hs7, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs6_17]; rfl
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
    have hs7_5 : s7.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_5
    have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_6
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
    have hs7_12 : s7.reg 12#5 = addr a.out := by rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_12
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs6_pres r hr
    -- 0x38: c.add a7, a0
    obtain ⟨m8, hst8, hb8, hag8⟩ :=
      step_c_add .minimal m7 s7 e.base 0x38 (by decide) (by decide) 0x98aa#16 nh_38 (by decide)
        17#5 10#5 (dec_cadd17 m7 hb7) hb7 hag7 hs7_pl him' hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCadd17 := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_pl : CodePlaced .minimal e.base s8.mem := by rw [hs8, cpuStep_cadd]; exact hs7_pl
    have hs8_mem : s8.mem = store64Mem m (addr a.out) 0#64 := by rw [hs8, cpuStep_cadd]; exact hs7_mem
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x3a := by rw [hs8, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs7_pc]; exact pc_step e.base 0x38 2
    have hs8_17 : s8.reg 17#5 = addr (a.state + finalizedCheckpointEpochOffset .minimal) := by
      rw [hs8, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs7_17, hs7_10, BitVec.add_comm, addr, Lantern.Reference.addr, BitVec.ofNat_add]
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
    have hs8_5 : s8.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_5
    have hs8_6 : s8.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_6
    have hs8_12 : s8.reg 12#5 = addr a.out := by rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_12
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs8, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2]; exact hs7_pres r hr
    -- 0x3a: ld t2, 0(a7)
    have hea8 : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + finalizedCheckpointEpochOffset .minimal) := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs8_17]
    obtain ⟨m9, hst9, hb9, hag9⟩ :=
      step_i_ld_off .minimal m8 s8 e.base 0x3a (by decide) (by decide) 0x0008b383#32 nw_3a (by decide)
        0#12 17#5 7#5 (dec_ld7 m8 hb8) hb8 hag8 hs8_pl him' hs8_pc
        (a.state + finalizedCheckpointEpochOffset .minimal) hea8 (hp ▸ hfit_fin) (hp ▸ hal_fin) (hp ▸ hwin_fin) (hp ▸ hspan_fin)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLd7 := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_pl : CodePlaced .minimal e.base s9.mem := by rw [hs9, cpuStep_ld]; exact hs8_pl
    have hs9_mem : s9.mem = store64Mem m (addr a.out) 0#64 := by rw [hs9, cpuStep_ld]; exact hs8_mem
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x3e := by rw [hs9, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs8_pc]; exact pc_step e.base 0x3a 4
    have hs9_7 : s9.reg 7#5 = BitVec.ofNat 64 (finalizedCheckpointEpoch m a) := by
      rw [hs9, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea8, hs8_mem,
        read64Mem_eq_ofNat_u64At _ _ (hp ▸ hfit_fin),
        u64At_store64Mem_apart m a.out 0#64 _ hfit_out (hp ▸ hfit_fin) (hp ▸ hap_out_fin)]
      simp [finalizedCheckpointEpoch, hp]
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
    have hs9_5 : s9.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_5
    have hs9_6 : s9.reg 6#5 = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_6
    have hs9_12 : s9.reg 12#5 = addr a.out := by rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_12
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs9, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1]; exact hs8_pres r hr
    -- 0x3e: bgeu t1, t2, pc+18
    obtain ⟨m10, hst10, hb10, hag10⟩ :=
      step_bgeu_gen .minimal m9 s9 e.base 0x3e (by decide) (by decide) 0x00737963#32 nw_3e (by decide)
        18#13 7#5 6#5 (by decide) (dec_bgeu18 m9 hb9) hb9 hag9 hs9_pl him' hs9_pc
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iBgeu18 := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_pl : CodePlaced .minimal e.base s10.mem := by rw [hs10, cpuStep_bgeu]; exact hs9_pl
    have hs10_mem : s10.mem = store64Mem m (addr a.out) 0#64 := by rw [hs10, cpuStep_bgeu]; exact hs9_mem
    have hs10_pc : s10.pc = (if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
        then e.base + BitVec.ofNat 64 (tailOkBase .minimal)
        else e.base + BitVec.ofNat 64 (tailCheckBase .minimal)) := by
      rw [hs10, cpuStep_bgeu, hs9_7, hs9_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfin_lt, Nat.mod_eq_of_lt hdep_lt]
      by_cases hdep : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp only [hdep, ↓reduceIte, hs9_pc, tailOkBase, show (18#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 18 from by decide]
        exact pc_step e.base 0x3e 18
      · simp only [hdep, ↓reduceIte, tailCheckBase, cpuAdvance, hs9_pc]
        exact pc_step e.base 0x3e 4
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10, cpuStep_bgeu]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10, cpuStep_bgeu]; exact hs9_2
    have hs10_5 : s10.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs10, cpuStep_bgeu]; exact hs9_5
    have hs10_12 : s10.reg 12#5 = addr a.out := by rw [hs10, cpuStep_bgeu]; exact hs9_12
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10, cpuStep_bgeu]; exact hs9_pres r hr
    let evsMid : List Event := [
      ⟨sPre.pc, sPre.reg 2#5, dataAccessesAt sPre iAddi6_60, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iMul, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd5_6, none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iSdZero, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLdDep, none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iClui2, none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iAddi17 0xbc0#12), none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCadd17, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd7, none⟩,
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iBgeu18, none⟩]
    refine ⟨m10, s10, evsMid, hb10, hag10, hs10_pl, hs10_mem, hs10_pc, hs10_1, hs10_2, hs10_5,
      hs10_12, hs10_pres, ?_, rfl, ?_, ?_, ?_⟩
    · intro mF sF evsRest hrest
      exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
        (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
          (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 (.step rfl hst9 hs9 hag9
            (.step rfl hst10 hs10 hag10 hrest)))))))))
    · simp [evsMid, dataAccessesAt]
      exact ⟨hs3_12, by simpa using hea4, hs8_17⟩
    · intro ev hev
      simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs2Pre
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hs4_2
      · exact hs5_2
      · exact hs6_2
      · exact hs7_2
      · exact hs8_2
      · exact hs9_2
    · simp [evsMid, Contract.calls]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvm : VariantMatch e a.preset) :
    ∃ f evs,
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      evs.flatMap Event.accesses = runAccesses m a ∧
      evs.length = runSteps m a ∧
      Contract.calls e evs = [] ∧
      stackUse e evs = 0 ∧
      Returned e f ∧
      f.cpu.reg 10#5 = (if buildersCount m a ≤ builderIndexVal m a then 31#64 else 0#64) ∧
      f.cpu.mem = (if buildersCount m a ≤ builderIndexVal m a then m
        else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a) then
          store64Mem m (addr a.out) 0#64
        else
          store64Mem (store64Mem m (addr a.out) 0#64) (addr a.out)
            (if builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch then 1#64 else 0#64)) := by
  obtain ⟨v, _, hvPreset, htb_v, hentry, hview, hboard_v, hplaced_v, himRead_v, hexecEq⟩ := hvm
  rw [hvPreset] at htb_v hplaced_v himRead_v
  have hboard_and : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := by
    rw [← hboard_v]; exact hadm.board
  have hboard0 : ScalarBoard e.sail := hboard_and.1
  have hram0 : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hboard_and.2
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hpl0 : CodePlaced a.preset e.base e.cpu.mem := by rw [← hplaced_v]; exact hadm.placed
  have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← himRead_v]; exact hadm.imageRead
  have hApart_img : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := by
    intro q hq hw
    have hq' : Contract.image e q := by
      unfold Contract.image; rw [htb_v]; exact hq
    exact hadm.dataApart q hw hq'
  have hra_even : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  obtain ⟨mPre, sPre, evsPre, hbPre, hagPre, hplPre, hmemPre, hpcPre, hs1Pre, hs2Pre, hs5Pre,
      hs10Pre, hs11Pre, hs12Pre, hpresPre, hwalkPre, hlenPre, haccPre, hspPre, hcallsPre⟩ :=
    eval_prefix e m a hent hboard0 hram0 hagree0 hpl0 him0 hadm hentry
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · -- Branch 1: invalid builder index -> tailFailBase
    have hpcPre' : sPre.pc = e.base + BitVec.ofNat 64 (tailFailBase a.preset) := by simpa [hge] using hpcPre
    have hoff0 : tailFailBase a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev0 : tailFailBase a.preset % 2 = 0 := by cases a.preset <;> decide
    have hoff2 : tailFailBase a.preset + 2 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev2 : (tailFailBase a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
    -- c.li a0, 31
    obtain ⟨mt1, hstt1, hbt1, hagt1⟩ :=
      step_c_li a.preset mPre sPre e.base (tailFailBase a.preset) hoff0 hev0 0x457d#16 (lh_fail0 a.preset) (by decide)
        31#6 10#5 (dec_li31 mPre hbPre) hbPre hagPre hplPre him0 hpcPre'
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = cpuStep sPre iLi31 := ⟨_, rfl⟩
    rw [← ht1] at hagt1
    have ht1_pl : CodePlaced a.preset e.base t1.mem := by rw [ht1, cpuStep_cli]; exact hplPre
    have ht1_mem : t1.mem = m := by rw [ht1, cpuStep_cli]; exact hmemPre
    have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (tailFailBase a.preset + 2) := by
      rw [ht1, cpuStep_cli]; dsimp [cpuAdvance]; rw [hpcPre']; exact pc_step e.base _ 2
    have ht1_10 : t1.reg 10#5 = 31#64 := by rw [ht1, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
    have ht1_1 : t1.reg 1#5 = e.cpu.reg 1#5 := by rw [ht1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1Pre
    have ht1_2 : t1.reg 2#5 = e.cpu.reg 2#5 := by rw [ht1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2Pre
    have ht1_pres : ∀ r ∈ lp64dPreservedRegs, t1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [ht1, cpuStep_cli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.1]; exact hpresPre r hr
    -- c.jr ra
    obtain ⟨mf, hstf, _, hagf⟩ :=
      step_ret a.preset mt1 t1 e.base (tailFailBase a.preset + 2) hoff2 hev2 (lh_fail2 a.preset)
        hbt1 hagt1 ht1_pl him0 ht1_pc (ht1_1 ▸ hra_even)
    obtain ⟨fCpu, hfCpu⟩ : ∃ fCpu, fCpu = cpuStep t1 iRet := ⟨_, rfl⟩
    rw [← hfCpu] at hagf
    have hf_pc : fCpu.pc = e.cpu.reg 1#5 := by
      rw [hfCpu, cpuStep_ret, ht1_1]; exact mask1_eq_of_even _ hra_even
    have hf_mem : fCpu.mem = m := by rw [hfCpu, cpuStep_ret]; exact ht1_mem
    have hf_10 : fCpu.reg 10#5 = 31#64 := by rw [hfCpu, cpuStep_ret]; exact ht1_10
    have hf_2 : fCpu.reg 2#5 = e.cpu.reg 2#5 := by rw [hfCpu, cpuStep_ret]; exact ht1_2
    have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hfCpu, cpuStep_ret]; exact ht1_pres r hr
    let evsTail : List Event := [
      ⟨sPre.pc, sPre.reg 2#5, dataAccessesAt sPre iLi31, none⟩,
      ⟨t1.pc, t1.reg 2#5, dataAccessesAt t1 iRet, none⟩]
    have hwalk_tail : SailWalk e.canRead mPre sPre mf fCpu evsTail :=
      .step rfl hstt1 ht1 hagt1 (.last rfl hstf hfCpu hagf)
    refine ⟨⟨mf, fCpu⟩, evsPre ++ evsTail, ?_, ?_, ?_, ?_, ?_, ⟨hf_pc, hf_pres⟩, ?_, ?_⟩
    · rw [hexecEq]; exact hwalkPre mf fCpu evsTail hwalk_tail
    · rw [List.flatMap_append, haccPre]
      simp [evsTail, dataAccessesAt, runAccesses, hge]
    · rw [List.length_append, hlenPre]; simp [evsTail, runSteps, hge]
    · rw [calls_append, hcallsPre]; simp [evsTail, Contract.calls]
    · apply stackUse_eq_zero_of_sp
      intro ev hev
      rcases List.mem_append.mp hev with hev | hev
      · exact hspPre ev hev
      · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · exact hs2Pre
        · exact ht1_2
    · simp [hge, hf_10]
    · simp [hge, hf_mem]
  · -- Branch 2 & 3: idx < buildersCount m a
    have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    have hpcPre' : sPre.pc = e.base + BitVec.ofNat 64 (midBase a.preset) := by simpa [hge] using hpcPre
    obtain ⟨mMid, sMid, evsMid, hbMid, hagMid, hplMid, hmemMid, hpcMid, hs1Mid, hs2Mid, hs5Mid,
        hs12Mid, hpresMid, hwalkMid, hlenMid, haccMid, hspMid, hcallsMid⟩ :=
      eval_mid e m a hent hram0 him0 hApart_img hadm hlt mPre sPre hbPre hagPre hplPre hmemPre hpcPre'
        hs1Pre hs2Pre hs5Pre hs10Pre hs11Pre hs12Pre hpresPre
    by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
    · -- Branch 2: deposit >= finalized -> tailOkBase
      have hpcMid' : sMid.pc = e.base + BitVec.ofNat 64 (tailOkBase a.preset) := by simpa [hdep_ge] using hpcMid
      have hoff0 : tailOkBase a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev0 : tailOkBase a.preset % 2 = 0 := by cases a.preset <;> decide
      have hoff2 : tailOkBase a.preset + 2 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev2 : (tailOkBase a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
      -- c.li a0, 0
      obtain ⟨mt1, hstt1, hbt1, hagt1⟩ :=
        step_c_li a.preset mMid sMid e.base (tailOkBase a.preset) hoff0 hev0 0x4501#16 (lh_ok0 a.preset) (by decide)
          0#6 10#5 (dec_li0 mMid hbMid) hbMid hagMid hplMid him0 hpcMid'
      obtain ⟨t1, ht1⟩ : ∃ t1, t1 = cpuStep sMid iLi0 := ⟨_, rfl⟩
      rw [← ht1] at hagt1
      have ht1_pl : CodePlaced a.preset e.base t1.mem := by rw [ht1, cpuStep_cli]; exact hplMid
      have ht1_mem : t1.mem = store64Mem m (addr a.out) 0#64 := by rw [ht1, cpuStep_cli]; exact hmemMid
      have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (tailOkBase a.preset + 2) := by
        rw [ht1, cpuStep_cli]; dsimp [cpuAdvance]; rw [hpcMid']; exact pc_step e.base _ 2
      have ht1_10 : t1.reg 10#5 = 0#64 := by rw [ht1, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
      have ht1_1 : t1.reg 1#5 = e.cpu.reg 1#5 := by rw [ht1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1Mid
      have ht1_2 : t1.reg 2#5 = e.cpu.reg 2#5 := by rw [ht1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2Mid
      have ht1_pres : ∀ r ∈ lp64dPreservedRegs, t1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [ht1, cpuStep_cli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.1]; exact hpresMid r hr
      -- c.jr ra
      obtain ⟨mf, hstf, _, hagf⟩ :=
        step_ret a.preset mt1 t1 e.base (tailOkBase a.preset + 2) hoff2 hev2 (lh_ok2 a.preset)
          hbt1 hagt1 ht1_pl him0 ht1_pc (ht1_1 ▸ hra_even)
      obtain ⟨fCpu, hfCpu⟩ : ∃ fCpu, fCpu = cpuStep t1 iRet := ⟨_, rfl⟩
      rw [← hfCpu] at hagf
      have hf_pc : fCpu.pc = e.cpu.reg 1#5 := by
        rw [hfCpu, cpuStep_ret, ht1_1]; exact mask1_eq_of_even _ hra_even
      have hf_mem : fCpu.mem = store64Mem m (addr a.out) 0#64 := by rw [hfCpu, cpuStep_ret]; exact ht1_mem
      have hf_10 : fCpu.reg 10#5 = 0#64 := by rw [hfCpu, cpuStep_ret]; exact ht1_10
      have hf_2 : fCpu.reg 2#5 = e.cpu.reg 2#5 := by rw [hfCpu, cpuStep_ret]; exact ht1_2
      have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hfCpu, cpuStep_ret]; exact ht1_pres r hr
      let evsTail : List Event := [
        ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid iLi0, none⟩,
        ⟨t1.pc, t1.reg 2#5, dataAccessesAt t1 iRet, none⟩]
      have hwalk_tail : SailWalk e.canRead mMid sMid mf fCpu evsTail :=
        .step rfl hstt1 ht1 hagt1 (.last rfl hstf hfCpu hagf)
      refine ⟨⟨mf, fCpu⟩, evsPre ++ (evsMid ++ evsTail), ?_, ?_, ?_, ?_, ?_, ⟨hf_pc, hf_pres⟩, ?_, ?_⟩
      · rw [hexecEq]; exact hwalkPre mf fCpu (evsMid ++ evsTail) (hwalkMid mf fCpu evsTail hwalk_tail)
      · rw [List.flatMap_append, List.flatMap_append, haccPre, haccMid]
        simp [evsTail, dataAccessesAt, runAccesses, hge, hdep_ge]
      · rw [List.length_append, List.length_append, hlenPre, hlenMid]; simp [evsTail, runSteps, hge, hdep_ge]
      · rw [calls_append, calls_append, hcallsPre, hcallsMid]; simp [evsTail, Contract.calls]
      · apply stackUse_eq_zero_of_sp
        intro ev hev
        rcases List.mem_append.mp hev with hev | hev
        · exact hspPre ev hev
        · rcases List.mem_append.mp hev with hev | hev
          · exact hspMid ev hev
          · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl
            · exact hs2Mid
            · exact ht1_2
      · simp [hge, hf_10]
      · simp [hge, hdep_ge, hf_mem]
    · -- Branch 3: deposit < finalized -> tailCheckBase
      have hpcMid' : sMid.pc = e.base + BitVec.ofNat 64 (tailCheckBase a.preset) := by simpa [hdep_ge] using hpcMid
      have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
      have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
      have hal_out : a.out % 8 = 0 := hent.2.2.2.2.2.2.2.1
      have hap_out_part : Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
        hent.2.2.2.2.2.2.2.2.2.2.1
      have hcan_read := hadm.readPerm
      have hcan_out_1 : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
        (hadm.writePerm _ (within_of_add hfit_out hj)).1
      have hwin_out : RAMWindow (addr a.out) 8 := ramWindow_8_of_pointwise hram0 a.out hfit_out hcan_out_1
      have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
        calc builderMemBytes * builderIndexVal m a + builderMemBytes
            = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
          _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
      have hwe_off_le : builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset + 8 ≤ builderMemBytes * buildersCount m a := by
        have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
        omega
      have hfit_we : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
        unfold builderAddr Fits at hfit_part ⊢; omega
      have hal_we : (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) % 8 = 0 := by
        have h8 := hent.1; have hp8 := hent.2.2.1; unfold builderAddr builderMemBytes builderWithdrawableEpochOffset; omega
      have hspan_we : canReadSpan e.canRead (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) 8 = true :=
        canReadSpan_of_all _ 8 fun j hj =>
          hcan_read _ (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderWithdrawableEpochOffset (by decide) j hj)))
      have hwin_we : RAMWindow (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) 8 :=
        ramWindow_8_of_pointwise hram0 _ hfit_we fun j hj =>
          hcan_read _ (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderWithdrawableEpochOffset (by decide) j hj)))
      have hap_out_we : Apart a.out 8 (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
        unfold Apart at hap_out_part ⊢; unfold Fits at hfit_part; unfold builderAddr; omega
      have hwe_lt : builderWithdrawableEpoch m a (builderIndexVal m a) < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
      have hoff0 : tailCheckBase a.preset + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev0 : tailCheckBase a.preset % 2 = 0 := by cases a.preset <;> decide
      have hnrvc0 : isRVC (lHalf a.preset (tailCheckBase a.preset)) = false := by cases a.preset <;> decide
      have hoff4 : tailCheckBase a.preset + 4 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (tailCheckBase a.preset + 4) % 2 = 0 := by cases a.preset <;> decide
      have hoff6 : tailCheckBase a.preset + 6 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev6 : (tailCheckBase a.preset + 6) % 2 = 0 := by cases a.preset <;> decide
      have hnrvc6 : isRVC (lHalf a.preset (tailCheckBase a.preset + 6)) = false := by cases a.preset <;> decide
      have hoff10 : tailCheckBase a.preset + 10 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev10 : (tailCheckBase a.preset + 10) % 2 = 0 := by cases a.preset <;> decide
      have hnrvc10 : isRVC (lHalf a.preset (tailCheckBase a.preset + 10)) = false := by cases a.preset <;> decide
      have hoff14 : tailCheckBase a.preset + 14 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev14 : (tailCheckBase a.preset + 14) % 2 = 0 := by cases a.preset <;> decide
      have hoff16 : tailCheckBase a.preset + 16 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev16 : (tailCheckBase a.preset + 16) % 2 = 0 := by cases a.preset <;> decide
      -- +0: ld t1, 0x58(t0)
      have heat0 : sMid.reg 5#5 + (0x058#12 : BitVec 12).signExtend 64 =
          addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        rw [hs5Mid, show (0x058#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 builderWithdrawableEpochOffset from rfl,
          addr, Lantern.Reference.addr, BitVec.ofNat_add]
      obtain ⟨mt1, hstt1, hbt1, hagt1⟩ :=
        step_i_ld_off a.preset mMid sMid e.base (tailCheckBase a.preset) hoff0 hev0 0x0582b303#32 (lw_tc0 a.preset) hnrvc0
          0x058#12 5#5 6#5 (dec_ldWe mMid hbMid) hbMid hagMid hplMid him0 hpcMid'
          (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) heat0 hfit_we hal_we hwin_we hspan_we
      obtain ⟨t1, ht1⟩ : ∃ t1, t1 = cpuStep sMid iLdWe := ⟨_, rfl⟩
      rw [← ht1] at hagt1
      have ht1_pl : CodePlaced a.preset e.base t1.mem := by rw [ht1, cpuStep_ld]; exact hplMid
      have ht1_mem : t1.mem = store64Mem m (addr a.out) 0#64 := by rw [ht1, cpuStep_ld]; exact hmemMid
      have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (tailCheckBase a.preset + 4) := by
        rw [ht1, cpuStep_ld]; dsimp [cpuAdvance]; rw [hpcMid']; exact pc_step e.base _ 4
      have ht1_6 : t1.reg 6#5 = BitVec.ofNat 64 (builderWithdrawableEpoch m a (builderIndexVal m a)) := by
        rw [ht1, cpuStep_ld, cpuPut_reg_eq _ (by decide), heat0, hmemMid,
          read64Mem_eq_ofNat_u64At _ _ hfit_we,
          u64At_store64Mem_apart m a.out 0#64 _ hfit_out hfit_we hap_out_we]; rfl
      have ht1_1 : t1.reg 1#5 = e.cpu.reg 1#5 := by rw [ht1, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1Mid
      have ht1_2 : t1.reg 2#5 = e.cpu.reg 2#5 := by rw [ht1, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2Mid
      have ht1_12 : t1.reg 12#5 = addr a.out := by rw [ht1, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12Mid
      have ht1_pres : ∀ r ∈ lp64dPreservedRegs, t1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [ht1, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hpresMid r hr
      -- +4: c.addi t1, 1
      obtain ⟨mt2, hstt2, hbt2, hagt2⟩ :=
        step_caddi6 a.preset mt1 t1 e.base (tailCheckBase a.preset + 4) hoff4 hev4 (lh_tc4 a.preset)
          hbt1 hagt1 ht1_pl him0 ht1_pc
      obtain ⟨t2, ht2⟩ : ∃ t2, t2 = cpuStep t1 iCaddi6 := ⟨_, rfl⟩
      rw [← ht2] at hagt2
      have ht2_pl : CodePlaced a.preset e.base t2.mem := by rw [ht2, cpuStep_caddi]; exact ht1_pl
      have ht2_mem : t2.mem = store64Mem m (addr a.out) 0#64 := by rw [ht2, cpuStep_caddi]; exact ht1_mem
      have ht2_pc : t2.pc = e.base + BitVec.ofNat 64 (tailCheckBase a.preset + 6) := by
        rw [ht2, cpuStep_caddi]; dsimp [cpuAdvance]; rw [ht1_pc]; exact pc_step e.base _ 2
      have ht2_6 : t2.reg 6#5 = BitVec.ofNat 64 (builderWithdrawableEpoch m a (builderIndexVal m a)) + 1#64 := by
        rw [ht2, cpuStep_caddi, cpuPut_reg_eq _ (by decide), ht1_6]; rfl
      have ht2_1 : t2.reg 1#5 = e.cpu.reg 1#5 := by rw [ht2, cpuStep_caddi, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht1_1
      have ht2_2 : t2.reg 2#5 = e.cpu.reg 2#5 := by rw [ht2, cpuStep_caddi, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht1_2
      have ht2_12 : t2.reg 12#5 = addr a.out := by rw [ht2, cpuStep_caddi, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht1_12
      have ht2_pres : ∀ r ∈ lp64dPreservedRegs, t2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [ht2, cpuStep_caddi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact ht1_pres r hr
      -- +6: sltiu t1, t1, 1
      obtain ⟨mt3, hstt3, hbt3, hagt3⟩ :=
        step_i_sltiu a.preset mt2 t2 e.base (tailCheckBase a.preset + 6) hoff6 hev6 0x00133313#32 (lw_tc6 a.preset) hnrvc6
          1#12 6#5 6#5 (dec_sltiu mt2 hbt2) hbt2 hagt2 ht2_pl him0 ht2_pc
      obtain ⟨t3, ht3⟩ : ∃ t3, t3 = cpuStep t2 iSltiu := ⟨_, rfl⟩
      rw [← ht3] at hagt3
      have ht3_pl : CodePlaced a.preset e.base t3.mem := by rw [ht3, cpuStep_sltiu]; exact ht2_pl
      have ht3_mem : t3.mem = store64Mem m (addr a.out) 0#64 := by rw [ht3, cpuStep_sltiu]; exact ht2_mem
      have ht3_pc : t3.pc = e.base + BitVec.ofNat 64 (tailCheckBase a.preset + 10) := by
        rw [ht3, cpuStep_sltiu]; dsimp [cpuAdvance]; rw [ht2_pc]; exact pc_step e.base _ 4
      have ht3_6 : t3.reg 6#5 = if builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch then 1#64 else 0#64 := by
        rw [ht3, cpuStep_sltiu, cpuPut_reg_eq _ (by decide), ht2_6]
        exact sltiu1_add1_eq hwe_lt
      have ht3_1 : t3.reg 1#5 = e.cpu.reg 1#5 := by rw [ht3, cpuStep_sltiu, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht2_1
      have ht3_2 : t3.reg 2#5 = e.cpu.reg 2#5 := by rw [ht3, cpuStep_sltiu, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht2_2
      have ht3_12 : t3.reg 12#5 = addr a.out := by rw [ht3, cpuStep_sltiu, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht2_12
      have ht3_pres : ∀ r ∈ lp64dPreservedRegs, t3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [ht3, cpuStep_sltiu, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact ht2_pres r hr
      -- +10: sd t1, 0(a2)
      have heat3 : t3.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
        rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, ht3_12]
      obtain ⟨mt4, hstt4, hbt4, hagt4⟩ :=
        step_sd0 a.preset mt3 t3 e.base (tailCheckBase a.preset + 10) hoff10 hev10 0x00663023#32 (lw_tc10 a.preset) hnrvc10
          6#5 (dec_sd6 mt3 hbt3) hbt3 hagt3 ht3_pl him0 ht3_pc a.out ht3_12 hfit_out hal_out hwin_out
      obtain ⟨t4, ht4⟩ : ∃ t4, t4 = cpuStep t3 iSd6 := ⟨_, rfl⟩
      rw [← ht4] at hagt4
      have ht4_mem : t4.mem = store64Mem (store64Mem m (addr a.out) 0#64) (addr a.out)
          (if builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch then 1#64 else 0#64) := by
        rw [ht4, cpuStep_sd, ht3_12, ht3_6, ht3_mem, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      have ht4_pl : CodePlaced a.preset e.base t4.mem := by
        rw [ht4_mem]; exact codePlaced_store64 (hmemMid ▸ hplMid) a.out _ hApart_img hfit_out
      have ht4_pc : t4.pc = e.base + BitVec.ofNat 64 (tailCheckBase a.preset + 14) := by
        rw [ht4, cpuStep_sd]; dsimp [cpuAdvance]; rw [ht3_pc]; exact pc_step e.base _ 4
      have ht4_1 : t4.reg 1#5 = e.cpu.reg 1#5 := by rw [ht4, cpuStep_sd]; exact ht3_1
      have ht4_2 : t4.reg 2#5 = e.cpu.reg 2#5 := by rw [ht4, cpuStep_sd]; exact ht3_2
      have ht4_pres : ∀ r ∈ lp64dPreservedRegs, t4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [ht4, cpuStep_sd]; exact ht3_pres r hr
      -- +14: c.li a0, 0
      obtain ⟨mt5, hstt5, hbt5, hagt5⟩ :=
        step_c_li a.preset mt4 t4 e.base (tailCheckBase a.preset + 14) hoff14 hev14 0x4501#16 (lh_tc14 a.preset) (by decide)
          0#6 10#5 (dec_li0 mt4 hbt4) hbt4 hagt4 ht4_pl him0 ht4_pc
      obtain ⟨t5, ht5⟩ : ∃ t5, t5 = cpuStep t4 iLi0 := ⟨_, rfl⟩
      rw [← ht5] at hagt5
      have ht5_pl : CodePlaced a.preset e.base t5.mem := by rw [ht5, cpuStep_cli]; exact ht4_pl
      have ht5_mem : t5.mem = t4.mem := by rw [ht5, cpuStep_cli]; rfl
      have ht5_pc : t5.pc = e.base + BitVec.ofNat 64 (tailCheckBase a.preset + 16) := by
        rw [ht5, cpuStep_cli]; dsimp [cpuAdvance]; rw [ht4_pc]; exact pc_step e.base _ 2
      have ht5_10 : t5.reg 10#5 = 0#64 := by rw [ht5, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
      have ht5_1 : t5.reg 1#5 = e.cpu.reg 1#5 := by rw [ht5, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht4_1
      have ht5_2 : t5.reg 2#5 = e.cpu.reg 2#5 := by rw [ht5, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact ht4_2
      have ht5_pres : ∀ r ∈ lp64dPreservedRegs, t5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [ht5, cpuStep_cli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.1]; exact ht4_pres r hr
      -- +16: c.jr ra
      obtain ⟨mf, hstf, _, hagf⟩ :=
        step_ret a.preset mt5 t5 e.base (tailCheckBase a.preset + 16) hoff16 hev16 (lh_tc16 a.preset)
          hbt5 hagt5 ht5_pl him0 ht5_pc (ht5_1 ▸ hra_even)
      obtain ⟨fCpu, hfCpu⟩ : ∃ fCpu, fCpu = cpuStep t5 iRet := ⟨_, rfl⟩
      rw [← hfCpu] at hagf
      have hf_pc : fCpu.pc = e.cpu.reg 1#5 := by
        rw [hfCpu, cpuStep_ret, ht5_1]; exact mask1_eq_of_even _ hra_even
      have hf_mem : fCpu.mem = t4.mem := by rw [hfCpu, cpuStep_ret]; exact ht5_mem
      have hf_10 : fCpu.reg 10#5 = 0#64 := by rw [hfCpu, cpuStep_ret]; exact ht5_10
      have hf_2 : fCpu.reg 2#5 = e.cpu.reg 2#5 := by rw [hfCpu, cpuStep_ret]; exact ht5_2
      have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hfCpu, cpuStep_ret]; exact ht5_pres r hr
      let evsTail : List Event := [
        ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid iLdWe, none⟩,
        ⟨t1.pc, t1.reg 2#5, dataAccessesAt t1 iCaddi6, none⟩,
        ⟨t2.pc, t2.reg 2#5, dataAccessesAt t2 iSltiu, none⟩,
        ⟨t3.pc, t3.reg 2#5, dataAccessesAt t3 iSd6, none⟩,
        ⟨t4.pc, t4.reg 2#5, dataAccessesAt t4 iLi0, none⟩,
        ⟨t5.pc, t5.reg 2#5, dataAccessesAt t5 iRet, none⟩]
      have hwalk_tail : SailWalk e.canRead mMid sMid mf fCpu evsTail :=
        .step rfl hstt1 ht1 hagt1 (.step rfl hstt2 ht2 hagt2 (.step rfl hstt3 ht3 hagt3
          (.step rfl hstt4 ht4 hagt4 (.step rfl hstt5 ht5 hagt5 (.last rfl hstf hfCpu hagf)))))
      refine ⟨⟨mf, fCpu⟩, evsPre ++ (evsMid ++ evsTail), ?_, ?_, ?_, ?_, ?_, ⟨hf_pc, hf_pres⟩, ?_, ?_⟩
      · rw [hexecEq]; exact hwalkPre mf fCpu (evsMid ++ evsTail) (hwalkMid mf fCpu evsTail hwalk_tail)
      · rw [List.flatMap_append, List.flatMap_append, haccPre, haccMid]
        simp [evsTail, dataAccessesAt, runAccesses, hge, hdep_ge]
        exact ⟨by simpa using heat0, by simpa using heat3⟩
      · rw [List.length_append, List.length_append, hlenPre, hlenMid]; simp [evsTail, runSteps, hge, hdep_ge]
      · rw [calls_append, calls_append, hcallsPre, hcallsMid]; simp [evsTail, Contract.calls]
      · apply stackUse_eq_zero_of_sp
        intro ev hev
        rcases List.mem_append.mp hev with hev | hev
        · exact hspPre ev hev
        · rcases List.mem_append.mp hev with hev | hev
          · exact hspMid ev hev
          · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hs2Mid
            · exact ht1_2
            · exact ht2_2
            · exact ht3_2
            · exact ht4_2
            · exact ht5_2
      · simp [hge, hf_10]
      · simp [hge, hdep_ge, hf_mem, ht4_mem]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hwalk, hacc_all, hlen_all, hcalls_all, hstack_all, hret, ha0, hafter⟩ :=
    eval_fn e m a hent hfix hadm hvm
  obtain ⟨_, _, _, htb_v, _, _, _, _, _, hexecEq⟩ := hvm
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hguar_result : spec.result m a (project e f.cpu evs).status (project e f.cpu evs).after := by
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · have hst : (project e f.cpu evs).status = Status.INVALID_VALIDATOR_INDEX := by
        simp [project, ha0, hge]; rfl
      have haft : (project e f.cpu evs).after = m := by
        simp [project, hafter, hge]
      rw [hst, haft, spec_result_eq_error hge]
      exact ⟨rfl, fun _ _ => rfl⟩
    · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
      have hst : (project e f.cpu evs).status = Status.OK := by
        simp [project, ha0, hge]; rfl
      rw [hst, spec_result_eq_ok hlt]
      by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · have hnot_lt : ¬(builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a ∧
            builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch) := by omega
        have haft : (project e f.cpu evs).after = store64Mem m (addr a.out) 0#64 := by
          simp [project, hafter, hge, hdep_ge]
        rw [haft]
        simp only [hnot_lt, ↓reduceIte]
        refine ⟨trivial, by decide, (u64At_store64Mem m a.out 0#64 hfit_out).trans (by decide)⟩
      · have hdep_lt : builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a :=
          Nat.lt_of_not_le hdep_ge
        let outVal : BitVec 64 :=
          if builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch then 1#64 else 0#64
        have haft : (project e f.cpu evs).after = store64Mem (store64Mem m (addr a.out) 0#64) (addr a.out) outVal := by
          simp [project, hafter, hge, hdep_ge, outVal]
        rw [haft]
        refine ⟨rfl, by split <;> decide, ?_⟩
        change u64At (store64Mem (store64Mem m (addr a.out) 0#64) (addr a.out) outVal) a.out = _
        rw [u64At_store64Mem _ a.out outVal hfit_out]
        by_cases hwe : builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch <;>
          simp [outVal, hdep_lt, hwe]
  have hguar_writes : ∀ p ∈ (project e f.cpu evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · simp only [runAccesses, hge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with rfl | rfl | rfl <;> simp at hacc_w
    · by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_of_add hfit_out hj)
        · simp at hacc_w
        · simp at hacc_w
      · simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_of_add hfit_out hj)
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_of_add hfit_out hj)
  have hguar_reads : ∀ p ∈ (project e f.cpu evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · simp only [runAccesses, hge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with rfl | rfl | rfl <;>
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc <;>
        rcases hp_acc with ⟨j, hj, rfl⟩
      · exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
      · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
      · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
    · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
      by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
        · simp at hacc_r
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderDepositEpochOffset (by decide) j hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj))
      · simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
        · simp at hacc_r
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderDepositEpochOffset (by decide) j hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderWithdrawableEpochOffset (by decide) j hj)))
        · simp at hacc_r
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p →
      (project e f.cpu evs).after p = m p := by
    intro p hnw _ _
    dsimp only [project]
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · simp [hafter, hge]
    · by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp [hafter, hge, hdep_ge, store64Mem_outside m a.out 0#64 hfit_out p hnw]
      · simp only [hafter, hge, hdep_ge, ↓reduceIte]
        rw [store64Mem_outside _ a.out _ hfit_out p hnw, store64Mem_outside m a.out 0#64 hfit_out p hnw]
  have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e f.cpu evs) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun hnz => by
        by_cases hge : buildersCount m a ≤ builderIndexVal m a
        · intro p; dsimp only [project]; simp [hafter, hge]
        · exfalso; apply hnz; simp [project, ha0, hge]
      noFailedEffects := fun hnz => by
        by_cases hge : buildersCount m a ≤ builderIndexVal m a
        · rfl
        · exfalso; apply hnz; simp [project, ha0, hge]
      calls := by simp [project, hcalls_all]
      stack := by simp [project, hstack_all, spec, IsActiveBuilder.spec]
      steps := by simp [project, hlen_all, runSteps_le m a]
      effects := rfl }
  refine ⟨⟨f, project e f.cpu evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  rw [hexecEq] at hw'
  have hwalk' : SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs := by rwa [hexecEq] at hwalk
  obtain ⟨_, hcpu, rfl⟩ := SailWalk.unique hwalk' hw'
  rw [hproj]
  refine ⟨?_, ?_⟩
  · change spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e f'.cpu evs)
    simpa [hcpu] using hguar
  · change Returned e f'
    rcases hret with ⟨hrc1, hrc2⟩
    exact ⟨by simpa [hcpu] using hrc1, fun r hr => by simpa [hcpu] using hrc2 r hr⟩

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  simp only [dataBytes, hacc, pubFilter_eq hpub]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hvm1⟩ ⟨⟨hfix2, hadm2⟩, hvm2⟩ hpub hmem_agree hex1 hex2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  obtain ⟨evs1', hw1', hproj1⟩ := hex1
  obtain ⟨evs2', hw2', hproj2⟩ := hex2
  obtain ⟨_, _, _, hImg1⟩ := hvm1
  obtain ⟨_, _, _, hImg2⟩ := hvm2
  rw [hImg1.2.2.2.2.2.2] at hwalk1 hw1'
  rw [hImg2.2.2.2.2.2.2] at hwalk2 hw2'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk2 hw2'
  obtain ⟨_, hfit_st, _, _, hfit_part, _, hfit_idx, _⟩ := hent1
  have hidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_of_add hfit_idx hj))) id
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
  have hacc_eq : runAccesses m₁ a = runAccesses m₂ a := by
    unfold runAccesses
    rw [hidx_eq, hcnt_eq]
    by_cases hge : buildersCount m₂ a ≤ builderIndexVal m₂ a
    · simp only [hge, ↓reduceIte]
    · have hlt1 : builderIndexVal m₁ a < buildersCount m₁ a := by omega
      have hdep_eq : builderDepositEpoch m₁ a (builderIndexVal m₁ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) := by
        unfold builderDepositEpoch; rw [hidx_eq, hba_eq]
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inr (Or.inl (by
          have hw := within_builder_field m₁ a hfit_part hlt1 builderDepositEpochOffset (by decide) j hj
          rwa [hidx_eq, hba_eq] at hw))) id
      have hfin_eq : finalizedCheckpointEpoch m₁ a = finalizedCheckpointEpoch m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj)) id
      have hdep_eq' : builderDepositEpoch m₁ a (builderIndexVal m₂ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) :=
        (congrArg (builderDepositEpoch m₁ a) hidx_eq.symm).trans hdep_eq
      simp only [hge, ↓reduceIte, hfin_eq, hba_eq, hdep_eq']
  have hlen_eq : runSteps m₁ a = runSteps m₂ a := by
    unfold runSteps
    rw [hidx_eq, hcnt_eq]
    by_cases hge : buildersCount m₂ a ≤ builderIndexVal m₂ a
    · simp only [hge, ↓reduceIte]
    · have hlt1 : builderIndexVal m₁ a < buildersCount m₁ a := by omega
      have hdep_eq : builderDepositEpoch m₁ a (builderIndexVal m₁ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) := by
        unfold builderDepositEpoch; rw [hidx_eq, hba_eq]
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inr (Or.inl (by
          have hw := within_builder_field m₁ a hfit_part hlt1 builderDepositEpochOffset (by decide) j hj
          rwa [hidx_eq, hba_eq] at hw))) id
      have hfin_eq : finalizedCheckpointEpoch m₁ a = finalizedCheckpointEpoch m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj)) id
      have hdep_eq' : builderDepositEpoch m₁ a (builderIndexVal m₂ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) :=
        (congrArg (builderDepositEpoch m₁ a) hidx_eq.symm).trans hdep_eq
      simp only [hge, ↓reduceIte, hfin_eq, hdep_eq']
  have hacc_evs : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hacc_eq]
  rw [hproj1, hproj2]
  have hreads : (project e₁ f₁.cpu evs1).reads = (project e₂ f₂.cpu evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_evs
  have hwrites : (project e₁ f₁.cpu evs1).writes = (project e₂ f₂.cpu evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_evs
  have hcalls : (project e₁ f₁.cpu evs1).calls = (project e₂ f₂.cpu evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁.cpu evs1).steps = (project e₂ f₂.cpu evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hlen_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

/-! ## Non-Vacuity Witness -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wRa   : Addr := 0x80008000#64
private def wSp   : Addr := 0x80010000#64

private def wArgs : Args where
  preset := .minimal
  state := 0x80020000
  builderIndex := 0x80030000
  out := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  let n := p.toNat
  if 0x80001000 ≤ n ∧ n < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (n - 0x80001000)
  else if n = wArgs.state + buildersOffset .minimal + 1 then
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
  (insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 8) 0x80040000 8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x30#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.builderIndex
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
     (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change ((insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 8) 0x80040000 8).insert
    (wArgs.state + buildersOffset .minimal + 1) 0x30#8)[p.toNat]? = some (wRefMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  change (if wArgs.state + buildersOffset .minimal + 1 == p.toNat then some 0x30#8
    else (insertZeros (insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
      (0x80001000 + presetTextBytes .minimal) 2)
      0x80020000 (beaconStateMinBytes .minimal)) 0x80030000 8) 0x80040000 8).get? p.toNat) = some (wRefMem p)
  simp only [insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  by_cases hbyte : p.toNat = wArgs.state + buildersOffset .minimal + 1
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      have hsz : presetTextBytes .minimal = 88 := by decide
      simp only [wArgs, buildersOffset] at hbyte
      rw [hsz]; omega
    rw [hbyte] at hnotCode
    dsimp only [wRefMem]
    rw [hbyte]
    simp only [hnotCode, beq_self_eq_true, ↓reduceIte]
  · have hbeqF : (wArgs.state + buildersOffset .minimal + 1 == p.toNat) = false :=
      beq_false_of_ne (Ne.symm hbyte)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
    rcases hp with ((hCode | hS) | hIdx) | hOut
    · by_cases hlt : p.toNat < 0x80001000 + presetTextBytes .minimal
      · have hS' : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
          have hsz : presetTextBytes .minimal = 88 := by decide
          rw [hsz] at hlt; omega
        have hIdx' : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by
          have hsz : presetTextBytes .minimal = 88 := by decide
          rw [hsz] at hlt; omega
        have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
          have hsz : presetTextBytes .minimal = 88 := by decide
          rw [hsz] at hlt; omega
        have hTail' : ¬(0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2) := by omega
        simp [wRefMem, hCode.1, hlt, hTail', hS', hIdx', hOut']
      · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by omega
        have hTail : 0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2 := by
          have hsz1 : presetTextBytes .minimal = 88 := by decide
          have hsz2 : fetchTextBytes .minimal = 90 := by decide
          rw [hsz1]; rw [hsz2] at hCode; omega
        have hS' : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
          have hsz : fetchTextBytes .minimal = 90 := by decide
          rw [hsz] at hCode; omega
        have hIdx' : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by
          have hsz : fetchTextBytes .minimal = 90 := by decide
          rw [hsz] at hCode; omega
        have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
          have hsz : fetchTextBytes .minimal = 90 := by decide
          rw [hsz] at hCode; omega
        simp [wRefMem, hCode', hTail, hS', hIdx', hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 88 := by decide
        rw [hsz]; omega
      have hIdx' : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by
        dsimp only [beaconStateMinBytes, buildersCountOffset, buildersOffset] at hS; omega
      have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
        dsimp only [beaconStateMinBytes, buildersCountOffset, buildersOffset] at hS; omega
      simp [wRefMem, hCode', hS.1, hS.2, hIdx', hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 88 := by decide
        rw [hsz]; omega
      have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
      simp [wRefMem, hCode', hIdx.1, hIdx.2, hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 88 := by decide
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
    rcases hq with ⟨_, ((hq | hq) | hq) | hq⟩
    · have hsz : fetchTextBytes .minimal = 90 := by decide
      rw [hsz] at hq; exact ⟨by omega, by omega⟩
    · dsimp only [beaconStateMinBytes, buildersCountOffset, buildersOffset] at hq
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hsz : presetTextBytes .minimal = 88 := by decide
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
    exact Or.inl (Or.inl (Or.inl ⟨hq.1, hq.2⟩))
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
        have hsz : presetTextBytes .minimal = 88 := by decide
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
        have hsz : presetTextBytes .minimal = 88 := by decide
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [wArgs]
    · unfold Fits; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset]
    · rw [hpart_eq]
    · rw [hpart_eq]; decide
    · rw [hpart_eq, hcnt_eq]; unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · unfold Apart; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset]
    · rw [hpart_eq, hcnt_eq]; unfold Apart; simp [wArgs]
    · unfold Apart; simp [wArgs]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, IsActiveBuilder.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, IsActiveBuilder.argsList, wArgs]
  · intro x hx
    simp only [argsList, IsActiveBuilder.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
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
    have hsz : fetchTextBytes .minimal = 90 := by decide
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
      Within (wArgs.state + buildersPartOffset wRefMem wArgs) (builderMemBytes * buildersCount wRefMem wArgs) p ∨
      Within wArgs.builderIndex 8 p at hp
    rcases hp with hp | hp | hp
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inl (Or.inr hp))
    · rw [hcnt_eq] at hp; unfold Within at hp; omega
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inr hp)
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

end Lantern.RISCV64.lantern_is_active_builder

end
