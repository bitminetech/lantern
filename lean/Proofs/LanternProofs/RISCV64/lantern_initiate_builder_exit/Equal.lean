import LanternReference.InitiateBuilderExit
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_initiate_builder_exitImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_initiate_builder_exit`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.InitiateBuilderExit.spec` (backed by
`EthLib.Consensus.Builders.initiateBuilderExit`) for both `.mainnet` and `.minimal`
`gloas` presets across the Linux and macOS RISC-V targets.
-/

noncomputable section

namespace Lantern.RISCV64.lantern_initiate_builder_exit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_initiate_builder_exit
open Lantern.Reference
open Lantern.Reference.InitiateBuilderExit
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.InitiateBuilderExit.spec
abbrev argsList := Lantern.Reference.InitiateBuilderExit.argsList

/-! ## Image Relocation & Word/Halfword Verification -/

def presetTextBytes : Preset → Nat
  | .mainnet => bytes0.size
  | .minimal => bytes1.size

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  simp [fetchTextBytes]

private def midBase : Preset → Nat
  | .mainnet => 0x2a
  | .minimal => 0x26

private def tailOkBase : Preset → Nat
  | .mainnet => 0x46
  | .minimal => 0x42

private def tailOvBase : Preset → Nat
  | .mainnet => 0x4e
  | .minimal => 0x4a

private def tailFailBase : Preset → Nat
  | .mainnet => 0x58
  | .minimal => 0x54

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    match p with
    | .mainnet => bytes0[i]?.getD 0
    | .minimal => bytes1[i]?.getD 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x27 then 0xf9
      else if i = 0x29 then 0x02
      else if i = 0x43 then 0xe6
      else raw
    | .minimal =>
      if i = 0x23 then 0xf9
      else if i = 0x25 then 0x02
      else if i = 0x3f then 0xe6
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

-- Mainnet words & halfwords
private theorem mw_00 : lWord .mainnet 0x00 = 0x0006b023#32 := by decide
private theorem mh_04 : lHalf .mainnet 0x04 = 0x8732#16     := by decide
private theorem mh_06 : lHalf .mainnet 0x06 = 0x618c#16     := by decide
private theorem mw_08 : lWord .mainnet 0x08 = 0x0029c8b7#32 := by decide
private theorem mh_08 : isRVC (lHalf .mainnet 0x08) = false := by decide
private theorem mw_0c : lWord .mainnet 0x0c = 0x50088893#32 := by decide
private theorem mh_0c : isRVC (lHalf .mainnet 0x0c) = false := by decide
private theorem mh_10 : lHalf .mainnet 0x10 = 0x98aa#16     := by decide
private theorem mw_12 : lWord .mainnet 0x12 = 0x0008b303#32 := by decide
private theorem mh_12 : isRVC (lHalf .mainnet 0x12) = false := by decide
private theorem mw_16 : lWord .mainnet 0x16 = 0x0029c8b7#32 := by decide
private theorem mh_16 : isRVC (lHalf .mainnet 0x16) = false := by decide
private theorem mw_1a : lWord .mainnet 0x1a = 0x4f888893#32 := by decide
private theorem mh_1a : isRVC (lHalf .mainnet 0x1a) = false := by decide
private theorem mh_1e : lHalf .mainnet 0x1e = 0x98aa#16     := by decide
private theorem mw_20 : lWord .mainnet 0x20 = 0x0008b283#32 := by decide
private theorem mh_20 : isRVC (lHalf .mainnet 0x20) = false := by decide
private theorem mh_24 : lHalf .mainnet 0x24 = 0x92aa#16     := by decide
private theorem mw_26 : lWord .mainnet 0x26 = 0x0265f963#32 := by decide
private theorem mh_26 : isRVC (lHalf .mainnet 0x26) = false := by decide

-- Minimal words & halfwords
private theorem nw_00 : lWord .minimal 0x00 = 0x0006b023#32 := by decide
private theorem nh_04 : lHalf .minimal 0x04 = 0x8732#16     := by decide
private theorem nh_06 : lHalf .minimal 0x06 = 0x618c#16     := by decide
private theorem nh_08 : lHalf .minimal 0x08 = 0x688d#16     := by decide
private theorem nw_0a : lWord .minimal 0x0a = 0x98088893#32 := by decide
private theorem nh_0a : isRVC (lHalf .minimal 0x0a) = false := by decide
private theorem nh_0e : lHalf .minimal 0x0e = 0x98aa#16     := by decide
private theorem nw_10 : lWord .minimal 0x10 = 0x0008b303#32 := by decide
private theorem nh_10 : isRVC (lHalf .minimal 0x10) = false := by decide
private theorem nh_14 : lHalf .minimal 0x14 = 0x688d#16     := by decide
private theorem nw_16 : lWord .minimal 0x16 = 0x97888893#32 := by decide
private theorem nh_16 : isRVC (lHalf .minimal 0x16) = false := by decide
private theorem nh_1a : lHalf .minimal 0x1a = 0x98aa#16     := by decide
private theorem nw_1c : lWord .minimal 0x1c = 0x0008b283#32 := by decide
private theorem nh_1c : isRVC (lHalf .minimal 0x1c) = false := by decide
private theorem nh_20 : lHalf .minimal 0x20 = 0x92aa#16     := by decide
private theorem nw_22 : lWord .minimal 0x22 = 0x0265f963#32 := by decide
private theorem nh_22 : isRVC (lHalf .minimal 0x22) = false := by decide

-- Shared mid & tail words/halfwords parameterized by Preset
private theorem w_mid0 (p : Preset) : lWord p (midBase p) = 0x06000313#32 := by cases p <;> decide
private theorem h_mid0 (p : Preset) : isRVC (lHalf p (midBase p)) = false := by cases p <;> decide
private theorem w_mid4 (p : Preset) : lWord p (midBase p + 4) = 0x02658333#32 := by cases p <;> decide
private theorem h_mid4 (p : Preset) : isRVC (lHalf p (midBase p + 4)) = false := by cases p <;> decide
private theorem h_mid8 (p : Preset) : lHalf p (midBase p + 8) = 0x929a#16 := by cases p <;> decide
private theorem w_mid10 (p : Preset) : lWord p (midBase p + 10) = 0x03053303#32 := by cases p <;> decide
private theorem h_mid10 (p : Preset) : isRVC (lHalf p (midBase p + 10)) = false := by cases p <;> decide
private theorem w_mid14_m : lWord .mainnet (midBase .mainnet + 14) = 0x00535313#32 := by decide
private theorem w_mid14_n : lWord .minimal (midBase .minimal + 14) = 0x00335313#32 := by decide
private theorem h_mid14 (p : Preset) : isRVC (lHalf p (midBase p + 14)) = false := by cases p <;> decide
private theorem w_mid18 (p : Preset) : lWord p (midBase p + 18) = 0x52073383#32 := by cases p <;> decide
private theorem h_mid18 (p : Preset) : isRVC (lHalf p (midBase p + 18)) = false := by cases p <;> decide
private theorem h_mid22 (p : Preset) : lHalf p (midBase p + 22) = 0x939a#16 := by cases p <;> decide
private theorem w_mid24 (p : Preset) : lWord p (midBase p + 24) = 0x0063e663#32 := by cases p <;> decide
private theorem h_mid24 (p : Preset) : isRVC (lHalf p (midBase p + 24)) = false := by cases p <;> decide

private theorem w_ok0 (p : Preset) : lWord p (tailOkBase p) = 0x0472bc23#32 := by cases p <;> decide
private theorem h_ok0 (p : Preset) : isRVC (lHalf p (tailOkBase p)) = false := by cases p <;> decide
private theorem h_ok4 (p : Preset) : lHalf p (tailOkBase p + 4) = 0x4501#16 := by cases p <;> decide
private theorem h_ok6 (p : Preset) : lHalf p (tailOkBase p + 6) = 0x8082#16 := by cases p <;> decide

private theorem h_ov0 (p : Preset) : lHalf p (tailOvBase p) = 0x4291#16 := by cases p <;> decide
private theorem w_ov2 (p : Preset) : lWord p (tailOvBase p + 2) = 0x0056b023#32 := by cases p <;> decide
private theorem h_ov2 (p : Preset) : isRVC (lHalf p (tailOvBase p + 2)) = false := by cases p <;> decide
private theorem h_ov6 (p : Preset) : lHalf p (tailOvBase p + 6) = 0x4501#16 := by cases p <;> decide
private theorem h_ov8 (p : Preset) : lHalf p (tailOvBase p + 8) = 0x8082#16 := by cases p <;> decide

private theorem h_fail0 (p : Preset) : lHalf p (tailFailBase p) = 0x42fd#16 := by cases p <;> decide
private theorem w_fail2 (p : Preset) : lWord p (tailFailBase p + 2) = 0x0056b023#32 := by cases p <;> decide
private theorem h_fail2 (p : Preset) : isRVC (lHalf p (tailFailBase p + 2)) = false := by cases p <;> decide
private theorem h_fail6 (p : Preset) : lHalf p (tailFailBase p + 6) = 0x4501#16 := by cases p <;> decide
private theorem h_fail8 (p : Preset) : lHalf p (tailFailBase p + 8) = 0x8082#16 := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iSdZero  : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 13#5, 8))
private abbrev iCmv14   : instruction := .Make_instruction_C (.C_MV (.Regidx 14#5, .Regidx 12#5))
private abbrev iCld11   : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3))
private abbrev iLuiM    : instruction := .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI))
private abbrev iCluiN   : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iAddi17  (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd    (rsd rs2 : Reg) : instruction :=
  .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
private abbrev iLd17    (rd : Reg) : instruction :=
  .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8))
private abbrev iBgeu50  : instruction :=
  .Make_instruction_B (.BTYPE (50#13, .Regidx 6#5, .Regidx 11#5, .BGEU))
private abbrev iAddi6_96 : instruction :=
  .Make_instruction_I (.ITYPE (0x60#12, .Regidx 0#5, .Regidx 6#5, .ADDI))
private abbrev iMul     : instruction :=
  .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 11#5, .Regidx 6#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev iLdSlot  : instruction :=
  .Make_instruction_L (.LOAD (0x30#12, .Regidx 10#5, .Regidx 6#5, false, 8))
private abbrev iSrli    (sh : BitVec 6) : instruction :=
  .Make_instruction_S (.SHIFTIOP (sh, .Regidx 6#5, .Regidx 6#5, .SRLI))
private abbrev iLdDelay : instruction :=
  .Make_instruction_L (.LOAD (0x520#12, .Regidx 14#5, .Regidx 7#5, false, 8))
private abbrev iBltu12  : instruction :=
  .Make_instruction_B (.BTYPE (12#13, .Regidx 6#5, .Regidx 7#5, .BLTU))
private abbrev iSdWe    : instruction :=
  .Make_instruction_S (.STORE (0x58#12, .Regidx 7#5, .Regidx 5#5, 8))
private abbrev iCli5    (imm6 : BitVec 6) : instruction :=
  .Make_instruction_C (.C_LI (imm6, .Regidx 5#5))
private abbrev iSd5     : instruction :=
  .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 13#5, 8))
private abbrev iLi0     : instruction :=
  .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet     : instruction :=
  .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_zero (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0006b023#32).run m = .ok iSdZero m := by
  unfold ext_decode encdec_backwards iSdZero
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmv14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8732#16).run m = .ok iCmv14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv14
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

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

private theorem dec_cluiN (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok iCluiN m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCluiN
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_500 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x50088893#32).run m = .ok (iAddi17 0x500#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_4f8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x4f888893#32).run m = .ok (iAddi17 0x4f8#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_980 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x98088893#32).run m = .ok (iAddi17 0x980#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_978 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x97888893#32).run m = .ok (iAddi17 0x978#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok (iCadd 17#5 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_cadd5_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x92aa#16).run m = .ok (iCadd 5#5 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_cadd5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x929a#16).run m = .ok (iCadd 5#5 6#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_cadd7_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x939a#16).run m = .ok (iCadd 7#5 6#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld17_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b303#32).run m = .ok (iLd17 6#5) m := by
  unfold ext_decode encdec_backwards iLd17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld17_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b283#32).run m = .ok (iLd17 5#5) m := by
  unfold ext_decode encdec_backwards iLd17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu50 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0265f963#32).run m = .ok iBgeu50 m := by
  unfold ext_decode encdec_backwards iBgeu50
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi6_96 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06000313#32).run m = .ok iAddi6_96 m := by
  unfold ext_decode encdec_backwards iAddi6_96
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_slot (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03053303#32).run m = .ok iLdSlot m := by
  unfold ext_decode encdec_backwards iLdSlot
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00535313#32).run m = .ok (iSrli 5#6) m := by
  unfold ext_decode encdec_backwards iSrli
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00335313#32).run m = .ok (iSrli 3#6) m := by
  unfold ext_decode encdec_backwards iSrli
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_delay (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x52073383#32).run m = .ok iLdDelay m := by
  unfold ext_decode encdec_backwards iLdDelay
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0063e663#32).run m = .ok iBltu12 m := by
  unfold ext_decode encdec_backwards iBltu12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_we (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0472bc23#32).run m = .ok iSdWe m := by
  unfold ext_decode encdec_backwards iSdWe
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli5_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4291#16).run m = .ok (iCli5 4#6) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli5_31 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x42fd#16).run m = .ok (iCli5 31#6) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0056b023#32).run m = .ok iSd5 m := by
  unfold ext_decode encdec_backwards iSd5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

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
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm6.signExtend 20 +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, _)) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg rs2).toNat) % 2 ^ 64))
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm12.signExtend 64) (s.reg src) }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cmv (rd rs2 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))) =
      cpuPut (cpuAdvance s 2) rd (s.reg rs2) := rfl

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

private theorem cpuStep_cadd (rsd rs2 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2) := rfl

private theorem cpuStep_ld (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) := rfl

private theorem cpuStep_mul (s : CPU) :
    cpuStep s iMul =
      cpuPut (cpuAdvance s 4) 6#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 6#5).toNat) % 2 ^ 64)) := rfl

private theorem cpuStep_srli (sh : BitVec 6) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> sh.toNat) := rfl

private theorem cpuStep_sd (imm12 : BitVec 12) (src base : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx base, 8))) =
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm12.signExtend 64) (s.reg src) } := rfl

private theorem cpuStep_bgeu (imm13 : BitVec 13) (rs2 rs1 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU))) =
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_bltu (imm13 : BitVec 13) (rs2 rs1 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU))) =
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 25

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
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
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

private theorem pc_step (base : Addr) (off k : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fits_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) :
    Fits (a.state + off) 8 := by
  unfold Fits at hfit ⊢; omega

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  have h1 : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat a j h1]
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  have hfit' := fits_state_field a hfit off hoff
  have h1 : a.state + off + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  rw [addr_add_nat (a.state + off) j h1]
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

private theorem within_builder_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hlt : builderIndexVal m a < buildersCount m a)
    (off : Nat) (hoff : off + 8 ≤ builderMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a (builderIndexVal m a) + off) + BitVec.ofNat 64 j) := by
  have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    have : builderIndexVal m a + 1 ≤ buildersCount m a := hlt
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ this
  have h1 : builderAddr m a (builderIndexVal m a) + off + j < 2 ^ 64 := by
    unfold Fits at hfit_part; unfold builderAddr; omega
  rw [addr_add_nat (builderAddr m a (builderIndexVal m a) + off) j h1]
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  unfold builderAddr; omega

private theorem fits_builder_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hlt : builderIndexVal m a < buildersCount m a)
    (off : Nat) (hoff : off + 8 ≤ builderMemBytes) :
    Fits (builderAddr m a (builderIndexVal m a) + off) 8 := by
  have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    have : builderIndexVal m a + 1 ≤ buildersCount m a := hlt
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ this
  unfold Fits at hfit_part ⊢; unfold builderAddr; omega

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem state_slot_offset_fits (p : Preset) :
    stateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem delay_offset_fits :
    configMinBuilderWithdrawabilityDelayOffset + 8 ≤ CONFIG_SIZE := by decide

private theorem builders_offset_aligned (p : Preset) :
    buildersOffset p % 8 = 0 := by cases p <;> decide

private theorem builders_count_offset_aligned (p : Preset) :
    buildersCountOffset p % 8 = 0 := by cases p <;> decide

private theorem state_slot_offset_aligned :
    stateSlotOffset % 8 = 0 := by decide

private theorem delay_offset_aligned :
    configMinBuilderWithdrawabilityDelayOffset % 8 = 0 := by decide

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

private theorem codePlaced_store64Mem {p : Preset} {base : Addr} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced p base m) (dst : Nat) (v : BitVec 64) (hfit : Fits dst 8)
    (hdisj : ∀ i < presetTextBytes p, ¬Within dst 8 (base + BitVec.ofNat 64 i)) :
    CodePlaced p base (store64Mem m (addr dst) v) :=
  ⟨hpl.1, hpl.2.1, fun i hi => by
    rw [store64Mem_outside m dst v hfit (base + BitVec.ofNat 64 i) (hdisj i hi)]
    exact hpl.2.2 i hi⟩

private theorem codePlaced_disj_writable (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (htxt : e.textBytes = fetchTextBytes a.preset)
    {dst : Nat} (hwrit : ∀ j < 8, spec.writable m a (addr dst + BitVec.ofNat 64 j))
    (hfit : Fits dst 8)
    (hno : e.base.toNat + fetchTextBytes a.preset ≤ 2 ^ 64) :
    ∀ i < presetTextBytes a.preset, ¬Within dst 8 (e.base + BitVec.ofNat 64 i) := by
  intro i hi hw
  have hlt_ft : presetTextBytes a.preset < fetchTextBytes a.preset := by simp [fetchTextBytes]
  have hi8 : ∃ j < 8, e.base + BitVec.ofNat 64 i = addr dst + BitVec.ofNat 64 j := by
    unfold Within at hw
    have hsum : e.base.toNat + i < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
    rw [hnat] at hw
    refine ⟨(e.base.toNat + i) - dst, by omega, ?_⟩
    rw [addr_add_nat dst _ (by unfold Fits at hfit; omega),
      show dst + (e.base.toNat + i - dst) = e.base.toNat + i by omega]
    apply BitVec.eq_of_toNat_eq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsum, hnat]
  obtain ⟨j, hj, heq⟩ := hi8
  have hwr := heq ▸ hwrit j hj
  have hnin := hadm.dataApart (e.base + BitVec.ofNat 64 i) hwr
  apply hnin
  unfold Contract.image Within
  rw [htxt]
  have hsum : e.base.toNat + i < 2 ^ 64 := by omega
  have hi64 : i < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
  omega

private theorem read64Mem_eq_ofNat_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At m a hfit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (InitiateBuilderExit.u64At_lt m a)]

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

private theorem u64_add_lt_iff_overflow (x y : BitVec 64) :
    (x + y).toNat < x.toNat ↔ 2 ^ 64 ≤ x.toNat + y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat
  · have hm : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by omega
    rw [hm]; omega
  · have hm : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (hne : off % 4 ≠ 0) (heven : off % 2 = 0)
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

private theorem step_c_mv {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (rd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, zreg, .Regidx rd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs2)) := by
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have he := exec_RTYPE next s (hagree.regs.next pc') rs2 0#5 rd .ADD
    simpa [exp, hz, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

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
  have hexec : (executeSupported iMul).run next =
      .ok (.Retire_Success ())
        (writeGpr next 6#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 6#5).toNat) % 2 ^ 64))) := by
    have he := exec_MUL_run next s (hagree.regs.next pc') 6#5 11#5 6#5
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
    change (executeSupported iMul).run next = _ at he
    rw [mult_signed_low] at he
    exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 iMul 6#5
      (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 6#5).toNat) % 2 ^ 64)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x02658333#32 hread4 hnrvc' iMul (dec_mul m hboard) hret, hb', hag'⟩

private theorem step_srli {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (sh : BitVec 6)
    (hdec : (ext_decode word).run m = .ok (iSrli sh) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iSrli sh)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iSrli sh)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iSrli sh)).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (s.reg 6#5 >>> sh.toNat)) := by
    simpa [iSrli] using exec_SHIFTIOP next s (hagree.regs.next pc') sh 6#5 6#5 .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iSrli sh) 6#5 (s.reg 6#5 >>> sh.toNat) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' (iSrli sh) hdec hret, hb', hag'⟩

private theorem step_sd_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (src rbase : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx rbase, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (dstNat : Nat) (hdst : s.reg rbase + imm12.signExtend 64 = addr dstNat)
    (hfit : Fits dstNat 8) (hal : dstNat % 8 = 0)
    (hwin : RAMWindow (addr dstNat) 8) :
    let ins := instruction.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx rbase, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have hal_a : (s.reg rbase + imm12.signExtend 64).toNat % 8 = 0 := by
    rw [hdst]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : dstNat < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src rbase imm12 (hdst ▸ hwin) hal_a
  have hcpu : { pc := s.pc + 4#64, regs := s.regs, mem := store64Mem s.mem (s.reg rbase + imm12.signExtend 64) (s.reg src) } =
      cpuStep s ins := by
    simp [ins, cpuStep_sd, cpuAdvance]
  change StateAgrees canRead m'
    { pc := s.pc + 4#64, regs := s.regs, mem := store64Mem s.mem (s.reg rbase + imm12.signExtend 64) (s.reg src) } at hag'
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

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [Sail.BitVec.access, hb]

private theorem step_bltu_gen {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm13 : BitVec 13) (rs2 rs1 : Reg)
    (himm_even : (imm13.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU))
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
  have hexec0 := exec_BLTU next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')).bare imm13 rs2 rs1
    (access0_of_mod2 (mod2_add_even hm2 himm_even))
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs1).toNat < (s.reg rs2).toNat) = true then
          setNextPC next (s.pc + imm13.signExtend 64)
        else next) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide ((s.reg rs1).toNat < (s.reg rs2).toNat))
      (s.pc + imm13.signExtend 64) hexec
  have hcpu : { s with pc := if decide ((s.reg rs1).toNat < (s.reg rs2).toNat) = true
        then s.pc + imm13.signExtend 64 else pc' } = cpuStep s ins := by
    rw [cpuStep_bltu]
    by_cases hcmp : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hcmp, pc']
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

/-! ## Symbolic Execution by Phase -/

private def runAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let accRes0 : DataAccess := ⟨true, addr a.result, 8⟩
  let accIdx  : DataAccess := ⟨false, addr a.builderIndex, 8⟩
  let accCnt  : DataAccess := ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩
  let accPtr  : DataAccess := ⟨false, addr (a.state + buildersOffset a.preset), 8⟩
  if buildersCount m a ≤ builderIndexVal m a then
    let accRes1 : DataAccess := ⟨true, addr a.result, 8⟩
    [accRes0, accIdx, accCnt, accPtr, accRes1]
  else
    let accSlot : DataAccess := ⟨false, addr (a.state + stateSlotOffset), 8⟩
    let accDel  : DataAccess := ⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩
    if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then
      let accRes1 : DataAccess := ⟨true, addr a.result, 8⟩
      [accRes0, accIdx, accCnt, accPtr, accSlot, accDel, accRes1]
    else
      let accWe : DataAccess :=
        ⟨true, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩
      [accRes0, accIdx, accCnt, accPtr, accSlot, accDel, accWe]

private def runSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if buildersCount m a ≤ builderIndexVal m a then 17
  else if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then 25
  else 24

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
    (htxt : e.textBytes = fetchTextBytes a.preset)
    (hentry : e.entryOffset = 0) :
    ∃ mPre sPre evsPre,
      ScalarBoard mPre ∧
      StateAgrees e.canRead mPre sPre ∧
      CodePlaced a.preset e.base sPre.mem ∧
      sPre.mem = store64Mem m (addr a.result) 0#64 ∧
      sPre.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (tailFailBase a.preset)
        else e.base + BitVec.ofNat 64 (midBase a.preset)) ∧
      sPre.reg 1#5 = e.cpu.reg 1#5 ∧
      sPre.reg 2#5 = e.cpu.reg 2#5 ∧
      sPre.reg 5#5 = addr (a.state + buildersPartOffset m a) ∧
      sPre.reg 10#5 = addr a.state ∧
      sPre.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) ∧
      sPre.reg 13#5 = addr a.result ∧
      sPre.reg 14#5 = addr a.config ∧
      (∀ r ∈ lp64dPreservedRegs, sPre.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ mF sF evsRest, SailWalk e.canRead mPre sPre mF sF evsRest →
        SailWalk e.canRead e.sail e.cpu mF sF (evsPre ++ evsRest)) ∧
      evsPre.length = 13 ∧
      evsPre.flatMap Event.accesses =
        [⟨true, addr a.result, 8⟩,
         ⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩] ∧
      (∀ ev ∈ evsPre, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evsPre = [] := by
  have hmem0 : e.cpu.mem = m := funext hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, InitiateBuilderExit.argsList] using hadm.argRegs 0 (by simp [argsList, InitiateBuilderExit.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.builderIndex := by
    simpa [argsList, InitiateBuilderExit.argsList] using hadm.argRegs 1 (by simp [argsList, InitiateBuilderExit.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.config := by
    simpa [argsList, InitiateBuilderExit.argsList] using hadm.argRegs 2 (by simp [argsList, InitiateBuilderExit.argsList])
  have ha3 : e.cpu.reg 13#5 = addr a.result := by
    simpa [argsList, InitiateBuilderExit.argsList] using hadm.argRegs 3 (by simp [argsList, InitiateBuilderExit.argsList])
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_res : Fits a.result 8 := hent.2.2.2.2.2.2.2.2.2.2.1
  have hfit_cnt : Fits (a.state + buildersCountOffset a.preset) 8 :=
    fits_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset)
  have hfit_ptr : Fits (a.state + buildersOffset a.preset) 8 :=
    fits_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset)
  have hal_idx : a.builderIndex % 8 = 0 := hent.2.2.2.2.2.1
  have hal_res : a.result % 8 = 0 := hent.2.2.2.2.2.2.2.2.2.1
  have hal_cnt : (a.state + buildersCountOffset a.preset) % 8 = 0 := by
    have h8 := hent.1; have ha := builders_count_offset_aligned a.preset; omega
  have hal_ptr : (a.state + buildersOffset a.preset) % 8 = 0 := by
    have h8 := hent.1; have ha := builders_offset_aligned a.preset; omega
  have hap_res_st : Apart a.result 8 a.state (beaconStateMinBytes a.preset) := hent.2.2.2.2.2.2.2.2.2.2.2.1
  have hap_res_idx : Apart a.result 8 a.builderIndex 8 := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hap_res_cnt : Apart a.result 8 (a.state + buildersCountOffset a.preset) 8 := by
    have hfc := builders_count_offset_fits a.preset
    unfold Apart at hap_res_st ⊢; omega
  have hap_res_ptr : Apart a.result 8 (a.state + buildersOffset a.preset) 8 := by
    have hfp := builders_offset_fits a.preset
    unfold Apart at hap_res_st ⊢; omega
  have hcan_read := hadm.readPerm
  have hspan_idx : canReadSpan e.canRead (addr a.builderIndex) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj => hcan_read _ (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
  have hspan_cnt : canReadSpan e.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
  have hspan_ptr : canReadSpan e.canRead (addr (a.state + buildersOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
  have hwin_res : RAMWindow (addr a.result) 8 :=
    ramWindow_8_of_pointwise hram0 a.result hfit_res fun j hj =>
      (hadm.writePerm _ (Or.inl (within_of_add hfit_res hj))).1
  have hwin_idx : RAMWindow (addr a.builderIndex) 8 :=
    ramWindow_8_of_pointwise hram0 a.builderIndex hfit_idx fun j hj =>
      hcan_read _ (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
  have hwin_cnt : RAMWindow (addr (a.state + buildersCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.state + buildersCountOffset a.preset) hfit_cnt fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
  have hwin_ptr : RAMWindow (addr (a.state + buildersOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.state + buildersOffset a.preset) hfit_ptr fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
  have hcnt_lt : buildersCount m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
  have hpart_lt : buildersPartOffset m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
  have hdisj_res : ∀ i < presetTextBytes a.preset, ¬Within a.result 8 (e.base + BitVec.ofNat 64 i) :=
    codePlaced_disj_writable e m a hadm htxt (fun j hj => Or.inl (within_of_add hfit_res hj)) hfit_res hpl0.1.noWrap
  cases hp : a.preset
  · -- Mainnet prefix (0x00..0x26, 13 instructions)
    have hpl0' : CodePlaced .mainnet e.base e.cpu.mem := hp ▸ hpl0
    have him0' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him0
    have hdisj_res' : ∀ i < presetTextBytes .mainnet, ¬Within a.result 8 (e.base + BitVec.ofNat 64 i) := hp ▸ hdisj_res
    -- 0x00: sd zero, 0(a3)
    have h0_zero : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    have hea0 : e.cpu.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr a.result := by
      rw [h0_zero, BitVec.add_zero, ha3]
    obtain ⟨m1, hst1, hb1, hag1⟩ :=
      step_sd_off .mainnet e.sail e.cpu e.base 0x00 (by decide) (by decide) 0x0006b023#32 mw_00 (by decide)
        0#12 0#5 13#5 (dec_sd_zero e.sail hboard0) hboard0 hagree0 hpl0' him0' hpc0
        a.result hea0 hfit_res hal_res hwin_res
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iSdZero := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := by
      rw [hs1, cpuStep_sd, hea0]; exact codePlaced_store64Mem hpl0' a.result (e.cpu.reg 0#5) hfit_res hdisj_res'
    have hs1_mem : s1.mem = store64Mem m (addr a.result) 0#64 := by
      rw [hs1, cpuStep_sd, hea0, hmem0]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
      rw [hs1, cpuStep_sd]; dsimp [cpuAdvance]; rw [hpc0]; exact pc_step e.base 0 4
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_sd]; rfl
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_sd]; rfl
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_sd]; exact ha0
    have hs1_11 : s1.reg 11#5 = addr a.builderIndex := by rw [hs1, cpuStep_sd]; exact ha1
    have hs1_12 : s1.reg 12#5 = addr a.config := by rw [hs1, cpuStep_sd]; exact ha2
    have hs1_13 : s1.reg 13#5 = addr a.result := by rw [hs1, cpuStep_sd]; exact ha3
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r _; rw [hs1, cpuStep_sd]; rfl
    -- 0x04: c.mv a4, a2
    obtain ⟨m2, hst2, hb2, hag2⟩ :=
      step_c_mv .mainnet m1 s1 e.base 0x04 (by decide) (by decide) 0x8732#16 mh_04 (by decide)
        14#5 12#5 (dec_cmv14 m1 hb1) hb1 hag1 hs1_pl him0' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCmv14 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := by rw [hs2, cpuStep_cmv]; exact hs1_pl
    have hs2_mem : s2.mem = store64Mem m (addr a.result) 0#64 := by rw [hs2, cpuStep_cmv]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
      rw [hs2, cpuStep_cmv]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base 0x04 2
    have hs2_14 : s2.reg 14#5 = addr a.config := by rw [hs2, cpuStep_cmv, cpuPut_reg_eq _ (by decide)]; exact hs1_12
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = addr a.builderIndex := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_11
    have hs2_13 : s2.reg 13#5 = addr a.result := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_13
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.1]; exact hs1_pres r hr
    -- 0x06: c.ld a1, 0(a1)
    obtain ⟨m3, hst3, hb3, hag3⟩ :=
      step_cld11 .mainnet m2 s2 e.base 0x06 (by decide) (by decide) mh_06
        hb2 hag2 hs2_pl him0' hs2_pc a.builderIndex hs2_11 hfit_idx hal_idx hwin_idx hspan_idx
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCld11 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_pl : CodePlaced .mainnet e.base s3.mem := by rw [hs3, cpuStep_cld11]; exact hs2_pl
    have hs3_mem : s3.mem = store64Mem m (addr a.result) 0#64 := by rw [hs3, cpuStep_cld11]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs3, cpuStep_cld11]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base 0x06 2
    have hs3_11 : s3.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs3, cpuStep_cld11, cpuPut_reg_eq _ (by decide), hs2_11, hs2_mem,
        read64Mem_eq_ofNat_u64At _ _ hfit_idx,
        u64At_store64Mem_apart m a.result 0#64 a.builderIndex hfit_res hfit_idx hap_res_idx]; rfl
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
    have hs3_13 : s3.reg 13#5 = addr a.result := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_13
    have hs3_14 : s3.reg 14#5 = addr a.config := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_14
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.1]; exact hs2_pres r hr
    -- 0x08: lui a7, 0x29c
    obtain ⟨m4, hst4, hb4, hag4⟩ :=
      step_i_lui .mainnet m3 s3 e.base 0x08 (by decide) (by decide) 0x0029c8b7#32 mw_08 mh_08
        0x0029c#20 17#5 (dec_luiM m3 hb3) hb3 hag3 hs3_pl him0' hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLuiM := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_pl : CodePlaced .mainnet e.base s4.mem := by rw [hs4, cpuStep_lui]; exact hs3_pl
    have hs4_mem : s4.mem = store64Mem m (addr a.result) 0#64 := by rw [hs4, cpuStep_lui]; exact hs3_mem
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs4, cpuStep_lui]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base 0x08 4
    have hs4_17 : s4.reg 17#5 = 0x29c000#64 := by rw [hs4, cpuStep_lui, cpuPut_reg_eq _ (by decide)]; decide
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_2
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_10
    have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_11
    have hs4_13 : s4.reg 13#5 = addr a.result := by rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_13
    have hs4_14 : s4.reg 14#5 = addr a.config := by rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_14
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4, cpuStep_lui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs3_pres r hr
    -- 0x0c: addi a7, a7, 0x500
    obtain ⟨m5, hst5, hb5, hag5⟩ :=
      step_i_addi .mainnet m4 s4 e.base 0x0c (by decide) (by decide) 0x50088893#32 mw_0c mh_0c
        0x500#12 17#5 17#5 (dec_addi17_500 m4 hb4) hb4 hag4 hs4_pl him0' hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 (iAddi17 0x500#12) := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pl : CodePlaced .mainnet e.base s5.mem := by rw [hs5, cpuStep_addi]; exact hs4_pl
    have hs5_mem : s5.mem = store64Mem m (addr a.result) 0#64 := by rw [hs5, cpuStep_addi]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs5, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base 0x0c 4
    have hs5_17 : s5.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
      rw [hs5, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs4_17]; decide
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_10
    have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_11
    have hs5_13 : s5.reg 13#5 = addr a.result := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_13
    have hs5_14 : s5.reg 14#5 = addr a.config := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_14
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs4_pres r hr
    -- 0x10: c.add a7, a0
    obtain ⟨m6, hst6, hb6, hag6⟩ :=
      step_c_add .mainnet m5 s5 e.base 0x10 (by decide) (by decide) 0x98aa#16 mh_10 (by decide)
        17#5 10#5 (dec_cadd17 m5 hb5) hb5 hag5 hs5_pl him0' hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := by rw [hs6, cpuStep_cadd]; exact hs5_pl
    have hs6_mem : s6.mem = store64Mem m (addr a.result) 0#64 := by rw [hs6, cpuStep_cadd]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x12 := by
      rw [hs6, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base 0x10 2
    have hs6_17 : s6.reg 17#5 = addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs6, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs5_17, hs5_10, BitVec.add_comm]
      exact addr_add_nat a.state (buildersCountOffset .mainnet) (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
    have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_11
    have hs6_13 : s6.reg 13#5 = addr a.result := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_13
    have hs6_14 : s6.reg 14#5 = addr a.config := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_14
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs5_pres r hr
    -- 0x12: ld t1, 0(a7)
    have hea6 : s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersCountOffset .mainnet) := by
      rw [h0_zero, BitVec.add_zero, hs6_17]
    obtain ⟨m7, hst7, hb7, hag7⟩ :=
      step_i_ld_off .mainnet m6 s6 e.base 0x12 (by decide) (by decide) 0x0008b303#32 mw_12 mh_12
        0#12 17#5 6#5 (dec_ld17_6 m6 hb6) hb6 hag6 hs6_pl him0' hs6_pc
        (a.state + buildersCountOffset .mainnet) hea6 (hp ▸ hfit_cnt) (hp ▸ hal_cnt) (hp ▸ hwin_cnt) (hp ▸ hspan_cnt)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iLd17 6#5) := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := by rw [hs7, cpuStep_ld]; exact hs6_pl
    have hs7_mem : s7.mem = store64Mem m (addr a.result) 0#64 := by rw [hs7, cpuStep_ld]; exact hs6_mem
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x16 := by
      rw [hs7, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base 0x12 4
    have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs7, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea6, hs6_mem,
        read64Mem_eq_ofNat_u64At _ _ (hp ▸ hfit_cnt),
        u64At_store64Mem_apart m a.result 0#64 _ hfit_res (hp ▸ hfit_cnt) (hp ▸ hap_res_cnt)]
      simp [buildersCount, hp]
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
    have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_11
    have hs7_13 : s7.reg 13#5 = addr a.result := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_13
    have hs7_14 : s7.reg 14#5 = addr a.config := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_14
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs6_pres r hr
    -- 0x16: lui a7, 0x29c
    obtain ⟨m8, hst8, hb8, hag8⟩ :=
      step_i_lui .mainnet m7 s7 e.base 0x16 (by decide) (by decide) 0x0029c8b7#32 mw_16 mh_16
        0x0029c#20 17#5 (dec_luiM m7 hb7) hb7 hag7 hs7_pl him0' hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iLuiM := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_pl : CodePlaced .mainnet e.base s8.mem := by rw [hs8, cpuStep_lui]; exact hs7_pl
    have hs8_mem : s8.mem = store64Mem m (addr a.result) 0#64 := by rw [hs8, cpuStep_lui]; exact hs7_mem
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
      rw [hs8, cpuStep_lui]; dsimp [cpuAdvance]; rw [hs7_pc]; exact pc_step e.base 0x16 4
    have hs8_17 : s8.reg 17#5 = 0x29c000#64 := by rw [hs8, cpuStep_lui, cpuPut_reg_eq _ (by decide)]; decide
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
    have hs8_6 : s8.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_6
    have hs8_10 : s8.reg 10#5 = addr a.state := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_10
    have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_11
    have hs8_13 : s8.reg 13#5 = addr a.result := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_13
    have hs8_14 : s8.reg 14#5 = addr a.config := by rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_14
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs8, cpuStep_lui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs7_pres r hr
    -- 0x1a: addi a7, a7, 0x4f8
    obtain ⟨m9, hst9, hb9, hag9⟩ :=
      step_i_addi .mainnet m8 s8 e.base 0x1a (by decide) (by decide) 0x4f888893#32 mw_1a mh_1a
        0x4f8#12 17#5 17#5 (dec_addi17_4f8 m8 hb8) hb8 hag8 hs8_pl him0' hs8_pc
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 (iAddi17 0x4f8#12) := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_pl : CodePlaced .mainnet e.base s9.mem := by rw [hs9, cpuStep_addi]; exact hs8_pl
    have hs9_mem : s9.mem = store64Mem m (addr a.result) 0#64 := by rw [hs9, cpuStep_addi]; exact hs8_mem
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1e := by
      rw [hs9, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs8_pc]; exact pc_step e.base 0x1a 4
    have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (buildersOffset .mainnet) := by
      rw [hs9, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs8_17]; decide
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
    have hs9_6 : s9.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_6
    have hs9_10 : s9.reg 10#5 = addr a.state := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_10
    have hs9_11 : s9.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_11
    have hs9_13 : s9.reg 13#5 = addr a.result := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_13
    have hs9_14 : s9.reg 14#5 = addr a.config := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_14
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs8_pres r hr
    -- 0x1e: c.add a7, a0
    obtain ⟨m10, hst10, hb10, hag10⟩ :=
      step_c_add .mainnet m9 s9 e.base 0x1e (by decide) (by decide) 0x98aa#16 mh_1e (by decide)
        17#5 10#5 (dec_cadd17 m9 hb9) hb9 hag9 hs9_pl him0' hs9_pc
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_pl : CodePlaced .mainnet e.base s10.mem := by rw [hs10, cpuStep_cadd]; exact hs9_pl
    have hs10_mem : s10.mem = store64Mem m (addr a.result) 0#64 := by rw [hs10, cpuStep_cadd]; exact hs9_mem
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by
      rw [hs10, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs9_pc]; exact pc_step e.base 0x1e 2
    have hs10_17 : s10.reg 17#5 = addr (a.state + buildersOffset .mainnet) := by
      rw [hs10, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs9_17, hs9_10, BitVec.add_comm]
      exact addr_add_nat a.state (buildersOffset .mainnet) (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_2
    have hs10_6 : s10.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_6
    have hs10_10 : s10.reg 10#5 = addr a.state := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_10
    have hs10_11 : s10.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_11
    have hs10_13 : s10.reg 13#5 = addr a.result := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_13
    have hs10_14 : s10.reg 14#5 = addr a.config := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_14
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs9_pres r hr
    -- 0x20: ld t0, 0(a7)
    have hea10 : s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersOffset .mainnet) := by
      rw [h0_zero, BitVec.add_zero, hs10_17]
    obtain ⟨m11, hst11, hb11, hag11⟩ :=
      step_i_ld_off .mainnet m10 s10 e.base 0x20 (by decide) (by decide) 0x0008b283#32 mw_20 mh_20
        0#12 17#5 5#5 (dec_ld17_5 m10 hb10) hb10 hag10 hs10_pl him0' hs10_pc
        (a.state + buildersOffset .mainnet) hea10 (hp ▸ hfit_ptr) (hp ▸ hal_ptr) (hp ▸ hwin_ptr) (hp ▸ hspan_ptr)
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 (iLd17 5#5) := ⟨_, rfl⟩
    rw [← hs11] at hag11
    have hs11_pl : CodePlaced .mainnet e.base s11.mem := by rw [hs11, cpuStep_ld]; exact hs10_pl
    have hs11_mem : s11.mem = store64Mem m (addr a.result) 0#64 := by rw [hs11, cpuStep_ld]; exact hs10_mem
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x24 := by
      rw [hs11, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs10_pc]; exact pc_step e.base 0x20 4
    have hs11_5 : s11.reg 5#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs11, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea10, hs10_mem,
        read64Mem_eq_ofNat_u64At _ _ (hp ▸ hfit_ptr),
        u64At_store64Mem_apart m a.result 0#64 _ hfit_res (hp ▸ hfit_ptr) (hp ▸ hap_res_ptr)]
      simp [buildersPartOffset, hp]
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_1
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_2
    have hs11_6 : s11.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_6
    have hs11_10 : s11.reg 10#5 = addr a.state := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_10
    have hs11_11 : s11.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_11
    have hs11_13 : s11.reg 13#5 = addr a.result := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_13
    have hs11_14 : s11.reg 14#5 = addr a.config := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_14
    have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs10_pres r hr
    -- 0x24: c.add t0, a0
    obtain ⟨m12, hst12, hb12, hag12⟩ :=
      step_c_add .mainnet m11 s11 e.base 0x24 (by decide) (by decide) 0x92aa#16 mh_24 (by decide)
        5#5 10#5 (dec_cadd5_10 m11 hb11) hb11 hag11 hs11_pl him0' hs11_pc
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 (iCadd 5#5 10#5) := ⟨_, rfl⟩
    rw [← hs12] at hag12
    have hs12_pl : CodePlaced .mainnet e.base s12.mem := by rw [hs12, cpuStep_cadd]; exact hs11_pl
    have hs12_mem : s12.mem = store64Mem m (addr a.result) 0#64 := by rw [hs12, cpuStep_cadd]; exact hs11_mem
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x26 := by
      rw [hs12, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs11_pc]; exact pc_step e.base 0x24 2
    have hs12_5 : s12.reg 5#5 = addr (a.state + buildersPartOffset m a) := by
      rw [hs12, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs11_5, hs11_10, BitVec.add_comm]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hs12_1 : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_1
    have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_2
    have hs12_6 : s12.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_6
    have hs12_10 : s12.reg 10#5 = addr a.state := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_10
    have hs12_11 : s12.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_11
    have hs12_13 : s12.reg 13#5 = addr a.result := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_13
    have hs12_14 : s12.reg 14#5 = addr a.config := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_14
    have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs11_pres r hr
    -- 0x26: bgeu a1, t1, pc+50
    obtain ⟨m13, hst13, hb13, hag13⟩ :=
      step_bgeu_gen .mainnet m12 s12 e.base 0x26 (by decide) (by decide) 0x0265f963#32 mw_26 mh_26
        50#13 6#5 11#5 (by decide) (dec_bgeu50 m12 hb12) hb12 hag12 hs12_pl him0' hs12_pc
    obtain ⟨s13, hs13⟩ : ∃ s13, s13 = cpuStep s12 iBgeu50 := ⟨_, rfl⟩
    rw [← hs13] at hag13
    have hs13_pl : CodePlaced .mainnet e.base s13.mem := by rw [hs13, cpuStep_bgeu]; exact hs12_pl
    have hs13_mem : s13.mem = store64Mem m (addr a.result) 0#64 := by rw [hs13, cpuStep_bgeu]; exact hs12_mem
    have hs13_pc : s13.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (tailFailBase .mainnet)
        else e.base + BitVec.ofNat 64 (midBase .mainnet)) := by
      rw [hs13, cpuStep_bgeu, hs12_6, hs12_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt hidx_lt]
      by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp only [hge, ↓reduceIte, hs12_pc, tailFailBase,
          show (50#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 50 from by decide]
        exact pc_step e.base 0x26 50
      · simp only [hge, ↓reduceIte, midBase, cpuAdvance, hs12_pc]
        exact pc_step e.base 0x26 4
    have hs13_1 : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13, cpuStep_bgeu]; exact hs12_1
    have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13, cpuStep_bgeu]; exact hs12_2
    have hs13_5 : s13.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs13, cpuStep_bgeu]; exact hs12_5
    have hs13_10 : s13.reg 10#5 = addr a.state := by rw [hs13, cpuStep_bgeu]; exact hs12_10
    have hs13_11 : s13.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs13, cpuStep_bgeu]; exact hs12_11
    have hs13_13 : s13.reg 13#5 = addr a.result := by rw [hs13, cpuStep_bgeu]; exact hs12_13
    have hs13_14 : s13.reg 14#5 = addr a.config := by rw [hs13, cpuStep_bgeu]; exact hs12_14
    have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs13, cpuStep_bgeu]; exact hs12_pres r hr
    let evsPre : List Event := [
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iSdZero, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCmv14, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCld11, none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLuiM, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iAddi17 0x500#12), none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iCadd 17#5 10#5), none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iLd17 6#5), none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iLuiM, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iAddi17 0x4f8#12), none⟩,
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iCadd 17#5 10#5), none⟩,
      ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iLd17 5#5), none⟩,
      ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iCadd 5#5 10#5), none⟩,
      ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 iBgeu50, none⟩]
    refine ⟨m13, s13, evsPre, hb13, hag13, hs13_pl, hs13_mem, hs13_pc,
      hs13_1, hs13_2, hs13_5, hs13_10, hs13_11, hs13_13, hs13_14, hs13_pres,
      ?_, rfl, ?_, ?_, ?_⟩
    · intro mF sF evsRest hrest
      exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
        (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
          (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 (.step rfl hst9 hs9 hag9
            (.step rfl hst10 hs10 hag10 (.step rfl hst11 hs11 hag11 (.step rfl hst12 hs12 hag12
              (.step rfl hst13 hs13 hag13 hrest))))))))))))
    · simp only [evsPre, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, dataAccessesAt]
      rw [hea0, hs2_11, hea6, hea10]; rfl
    · intro ev hev
      simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs6_2, hs7_2, hs8_2, hs9_2, hs10_2, hs11_2, hs12_2]
    · simp [evsPre, Contract.calls]
  · -- Minimal prefix (0x00..0x22, 13 instructions)
    have hpl0' : CodePlaced .minimal e.base e.cpu.mem := hp ▸ hpl0
    have him0' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him0
    have hdisj_res' : ∀ i < presetTextBytes .minimal, ¬Within a.result 8 (e.base + BitVec.ofNat 64 i) := hp ▸ hdisj_res
    -- 0x00: sd zero, 0(a3)
    have h0_zero : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    have hea0 : e.cpu.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr a.result := by
      rw [h0_zero, BitVec.add_zero, ha3]
    obtain ⟨m1, hst1, hb1, hag1⟩ :=
      step_sd_off .minimal e.sail e.cpu e.base 0x00 (by decide) (by decide) 0x0006b023#32 nw_00 (by decide)
        0#12 0#5 13#5 (dec_sd_zero e.sail hboard0) hboard0 hagree0 hpl0' him0' hpc0
        a.result hea0 hfit_res hal_res hwin_res
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iSdZero := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pl : CodePlaced .minimal e.base s1.mem := by
      rw [hs1, cpuStep_sd, hea0]; exact codePlaced_store64Mem hpl0' a.result (e.cpu.reg 0#5) hfit_res hdisj_res'
    have hs1_mem : s1.mem = store64Mem m (addr a.result) 0#64 := by
      rw [hs1, cpuStep_sd, hea0, hmem0]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
      rw [hs1, cpuStep_sd]; dsimp [cpuAdvance]; rw [hpc0]; exact pc_step e.base 0 4
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_sd]; rfl
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_sd]; rfl
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_sd]; exact ha0
    have hs1_11 : s1.reg 11#5 = addr a.builderIndex := by rw [hs1, cpuStep_sd]; exact ha1
    have hs1_12 : s1.reg 12#5 = addr a.config := by rw [hs1, cpuStep_sd]; exact ha2
    have hs1_13 : s1.reg 13#5 = addr a.result := by rw [hs1, cpuStep_sd]; exact ha3
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r _; rw [hs1, cpuStep_sd]; rfl
    -- 0x04: c.mv a4, a2
    obtain ⟨m2, hst2, hb2, hag2⟩ :=
      step_c_mv .minimal m1 s1 e.base 0x04 (by decide) (by decide) 0x8732#16 nh_04 (by decide)
        14#5 12#5 (dec_cmv14 m1 hb1) hb1 hag1 hs1_pl him0' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCmv14 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_pl : CodePlaced .minimal e.base s2.mem := by rw [hs2, cpuStep_cmv]; exact hs1_pl
    have hs2_mem : s2.mem = store64Mem m (addr a.result) 0#64 := by rw [hs2, cpuStep_cmv]; exact hs1_mem
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
      rw [hs2, cpuStep_cmv]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base 0x04 2
    have hs2_14 : s2.reg 14#5 = addr a.config := by rw [hs2, cpuStep_cmv, cpuPut_reg_eq _ (by decide)]; exact hs1_12
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = addr a.builderIndex := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_11
    have hs2_13 : s2.reg 13#5 = addr a.result := by rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_13
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs2, cpuStep_cmv, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.1]; exact hs1_pres r hr
    -- 0x06: c.ld a1, 0(a1)
    obtain ⟨m3, hst3, hb3, hag3⟩ :=
      step_cld11 .minimal m2 s2 e.base 0x06 (by decide) (by decide) nh_06
        hb2 hag2 hs2_pl him0' hs2_pc a.builderIndex hs2_11 hfit_idx hal_idx hwin_idx hspan_idx
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iCld11 := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_pl : CodePlaced .minimal e.base s3.mem := by rw [hs3, cpuStep_cld11]; exact hs2_pl
    have hs3_mem : s3.mem = store64Mem m (addr a.result) 0#64 := by rw [hs3, cpuStep_cld11]; exact hs2_mem
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs3, cpuStep_cld11]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base 0x06 2
    have hs3_11 : s3.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs3, cpuStep_cld11, cpuPut_reg_eq _ (by decide), hs2_11, hs2_mem,
        read64Mem_eq_ofNat_u64At _ _ hfit_idx,
        u64At_store64Mem_apart m a.result 0#64 a.builderIndex hfit_res hfit_idx hap_res_idx]; rfl
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
    have hs3_13 : s3.reg 13#5 = addr a.result := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_13
    have hs3_14 : s3.reg 14#5 = addr a.config := by rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_14
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3, cpuStep_cld11, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.1]; exact hs2_pres r hr
    -- 0x08: c.lui a7, 0x3
    obtain ⟨m4, hst4, hb4, hag4⟩ :=
      step_c_lui .minimal m3 s3 e.base 0x08 (by decide) (by decide) 0x688d#16 nh_08 (by decide)
        3#6 17#5 (dec_cluiN m3 hb3) hb3 hag3 hs3_pl him0' hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCluiN := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_pl : CodePlaced .minimal e.base s4.mem := by rw [hs4, cpuStep_clui]; exact hs3_pl
    have hs4_mem : s4.mem = store64Mem m (addr a.result) 0#64 := by rw [hs4, cpuStep_clui]; exact hs3_mem
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0a := by
      rw [hs4, cpuStep_clui]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base 0x08 2
    have hs4_17 : s4.reg 17#5 = 0x3000#64 := by rw [hs4, cpuStep_clui, cpuPut_reg_eq _ (by decide)]; decide
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_2
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_10
    have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_11
    have hs4_13 : s4.reg 13#5 = addr a.result := by rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_13
    have hs4_14 : s4.reg 14#5 = addr a.config := by rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_14
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4, cpuStep_clui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs3_pres r hr
    -- 0x0a: addi a7, a7, -0x680
    obtain ⟨m5, hst5, hb5, hag5⟩ :=
      step_i_addi .minimal m4 s4 e.base 0x0a (by decide) (by decide) 0x98088893#32 nw_0a nh_0a
        0x980#12 17#5 17#5 (dec_addi17_980 m4 hb4) hb4 hag4 hs4_pl him0' hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 (iAddi17 0x980#12) := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pl : CodePlaced .minimal e.base s5.mem := by rw [hs5, cpuStep_addi]; exact hs4_pl
    have hs5_mem : s5.mem = store64Mem m (addr a.result) 0#64 := by rw [hs5, cpuStep_addi]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs5, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base 0x0a 4
    have hs5_17 : s5.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .minimal) := by
      rw [hs5, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs4_17]; decide
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_10
    have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_11
    have hs5_13 : s5.reg 13#5 = addr a.result := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_13
    have hs5_14 : s5.reg 14#5 = addr a.config := by rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_14
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs4_pres r hr
    -- 0x0e: c.add a7, a0
    obtain ⟨m6, hst6, hb6, hag6⟩ :=
      step_c_add .minimal m5 s5 e.base 0x0e (by decide) (by decide) 0x98aa#16 nh_0e (by decide)
        17#5 10#5 (dec_cadd17 m5 hb5) hb5 hag5 hs5_pl him0' hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pl : CodePlaced .minimal e.base s6.mem := by rw [hs6, cpuStep_cadd]; exact hs5_pl
    have hs6_mem : s6.mem = store64Mem m (addr a.result) 0#64 := by rw [hs6, cpuStep_cadd]; exact hs5_mem
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs6, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base 0x0e 2
    have hs6_17 : s6.reg 17#5 = addr (a.state + buildersCountOffset .minimal) := by
      rw [hs6, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs5_17, hs5_10, BitVec.add_comm]
      exact addr_add_nat a.state (buildersCountOffset .minimal) (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
    have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_11
    have hs6_13 : s6.reg 13#5 = addr a.result := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_13
    have hs6_14 : s6.reg 14#5 = addr a.config := by rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_14
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs5_pres r hr
    -- 0x10: ld t1, 0(a7)
    have hea6 : s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersCountOffset .minimal) := by
      rw [h0_zero, BitVec.add_zero, hs6_17]
    obtain ⟨m7, hst7, hb7, hag7⟩ :=
      step_i_ld_off .minimal m6 s6 e.base 0x10 (by decide) (by decide) 0x0008b303#32 nw_10 nh_10
        0#12 17#5 6#5 (dec_ld17_6 m6 hb6) hb6 hag6 hs6_pl him0' hs6_pc
        (a.state + buildersCountOffset .minimal) hea6 (hp ▸ hfit_cnt) (hp ▸ hal_cnt) (hp ▸ hwin_cnt) (hp ▸ hspan_cnt)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iLd17 6#5) := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pl : CodePlaced .minimal e.base s7.mem := by rw [hs7, cpuStep_ld]; exact hs6_pl
    have hs7_mem : s7.mem = store64Mem m (addr a.result) 0#64 := by rw [hs7, cpuStep_ld]; exact hs6_mem
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs7, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base 0x10 4
    have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs7, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea6, hs6_mem,
        read64Mem_eq_ofNat_u64At _ _ (hp ▸ hfit_cnt),
        u64At_store64Mem_apart m a.result 0#64 _ hfit_res (hp ▸ hfit_cnt) (hp ▸ hap_res_cnt)]
      simp [buildersCount, hp]
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
    have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_11
    have hs7_13 : s7.reg 13#5 = addr a.result := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_13
    have hs7_14 : s7.reg 14#5 = addr a.config := by rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_14
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs6_pres r hr
    -- 0x14: c.lui a7, 0x3
    obtain ⟨m8, hst8, hb8, hag8⟩ :=
      step_c_lui .minimal m7 s7 e.base 0x14 (by decide) (by decide) 0x688d#16 nh_14 (by decide)
        3#6 17#5 (dec_cluiN m7 hb7) hb7 hag7 hs7_pl him0' hs7_pc
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCluiN := ⟨_, rfl⟩
    rw [← hs8] at hag8
    have hs8_pl : CodePlaced .minimal e.base s8.mem := by rw [hs8, cpuStep_clui]; exact hs7_pl
    have hs8_mem : s8.mem = store64Mem m (addr a.result) 0#64 := by rw [hs8, cpuStep_clui]; exact hs7_mem
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x16 := by
      rw [hs8, cpuStep_clui]; dsimp [cpuAdvance]; rw [hs7_pc]; exact pc_step e.base 0x14 2
    have hs8_17 : s8.reg 17#5 = 0x3000#64 := by rw [hs8, cpuStep_clui, cpuPut_reg_eq _ (by decide)]; decide
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
    have hs8_6 : s8.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_6
    have hs8_10 : s8.reg 10#5 = addr a.state := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_10
    have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_11
    have hs8_13 : s8.reg 13#5 = addr a.result := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_13
    have hs8_14 : s8.reg 14#5 = addr a.config := by rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_14
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs8, cpuStep_clui, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs7_pres r hr
    -- 0x16: addi a7, a7, -0x688
    obtain ⟨m9, hst9, hb9, hag9⟩ :=
      step_i_addi .minimal m8 s8 e.base 0x16 (by decide) (by decide) 0x97888893#32 nw_16 nh_16
        0x978#12 17#5 17#5 (dec_addi17_978 m8 hb8) hb8 hag8 hs8_pl him0' hs8_pc
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 (iAddi17 0x978#12) := ⟨_, rfl⟩
    rw [← hs9] at hag9
    have hs9_pl : CodePlaced .minimal e.base s9.mem := by rw [hs9, cpuStep_addi]; exact hs8_pl
    have hs9_mem : s9.mem = store64Mem m (addr a.result) 0#64 := by rw [hs9, cpuStep_addi]; exact hs8_mem
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1a := by
      rw [hs9, cpuStep_addi]; dsimp [cpuAdvance]; rw [hs8_pc]; exact pc_step e.base 0x16 4
    have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (buildersOffset .minimal) := by
      rw [hs9, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs8_17]; decide
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_2
    have hs9_6 : s9.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_6
    have hs9_10 : s9.reg 10#5 = addr a.state := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_10
    have hs9_11 : s9.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_11
    have hs9_13 : s9.reg 13#5 = addr a.result := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_13
    have hs9_14 : s9.reg 14#5 = addr a.config := by rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs8_14
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs9, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs8_pres r hr
    -- 0x1a: c.add a7, a0
    obtain ⟨m10, hst10, hb10, hag10⟩ :=
      step_c_add .minimal m9 s9 e.base 0x1a (by decide) (by decide) 0x98aa#16 nh_1a (by decide)
        17#5 10#5 (dec_cadd17 m9 hb9) hb9 hag9 hs9_pl him0' hs9_pc
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs10] at hag10
    have hs10_pl : CodePlaced .minimal e.base s10.mem := by rw [hs10, cpuStep_cadd]; exact hs9_pl
    have hs10_mem : s10.mem = store64Mem m (addr a.result) 0#64 := by rw [hs10, cpuStep_cadd]; exact hs9_mem
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x1c := by
      rw [hs10, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs9_pc]; exact pc_step e.base 0x1a 2
    have hs10_17 : s10.reg 17#5 = addr (a.state + buildersOffset .minimal) := by
      rw [hs10, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs9_17, hs9_10, BitVec.add_comm]
      exact addr_add_nat a.state (buildersOffset .minimal) (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_2
    have hs10_6 : s10.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_6
    have hs10_10 : s10.reg 10#5 = addr a.state := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_10
    have hs10_11 : s10.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_11
    have hs10_13 : s10.reg 13#5 = addr a.result := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_13
    have hs10_14 : s10.reg 14#5 = addr a.config := by rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_14
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.2.2.2]; exact hs9_pres r hr
    -- 0x1c: ld t0, 0(a7)
    have hea10 : s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + buildersOffset .minimal) := by
      rw [h0_zero, BitVec.add_zero, hs10_17]
    obtain ⟨m11, hst11, hb11, hag11⟩ :=
      step_i_ld_off .minimal m10 s10 e.base 0x1c (by decide) (by decide) 0x0008b283#32 nw_1c nh_1c
        0#12 17#5 5#5 (dec_ld17_5 m10 hb10) hb10 hag10 hs10_pl him0' hs10_pc
        (a.state + buildersOffset .minimal) hea10 (hp ▸ hfit_ptr) (hp ▸ hal_ptr) (hp ▸ hwin_ptr) (hp ▸ hspan_ptr)
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 (iLd17 5#5) := ⟨_, rfl⟩
    rw [← hs11] at hag11
    have hs11_pl : CodePlaced .minimal e.base s11.mem := by rw [hs11, cpuStep_ld]; exact hs10_pl
    have hs11_mem : s11.mem = store64Mem m (addr a.result) 0#64 := by rw [hs11, cpuStep_ld]; exact hs10_mem
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x20 := by
      rw [hs11, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs10_pc]; exact pc_step e.base 0x1c 4
    have hs11_5 : s11.reg 5#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs11, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea10, hs10_mem,
        read64Mem_eq_ofNat_u64At _ _ (hp ▸ hfit_ptr),
        u64At_store64Mem_apart m a.result 0#64 _ hfit_res (hp ▸ hfit_ptr) (hp ▸ hap_res_ptr)]
      simp [buildersPartOffset, hp]
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_1
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_2
    have hs11_6 : s11.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_6
    have hs11_10 : s11.reg 10#5 = addr a.state := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_10
    have hs11_11 : s11.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_11
    have hs11_13 : s11.reg 13#5 = addr a.result := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_13
    have hs11_14 : s11.reg 14#5 = addr a.config := by rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_14
    have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs11, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs10_pres r hr
    -- 0x20: c.add t0, a0
    obtain ⟨m12, hst12, hb12, hag12⟩ :=
      step_c_add .minimal m11 s11 e.base 0x20 (by decide) (by decide) 0x92aa#16 nh_20 (by decide)
        5#5 10#5 (dec_cadd5_10 m11 hb11) hb11 hag11 hs11_pl him0' hs11_pc
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cpuStep s11 (iCadd 5#5 10#5) := ⟨_, rfl⟩
    rw [← hs12] at hag12
    have hs12_pl : CodePlaced .minimal e.base s12.mem := by rw [hs12, cpuStep_cadd]; exact hs11_pl
    have hs12_mem : s12.mem = store64Mem m (addr a.result) 0#64 := by rw [hs12, cpuStep_cadd]; exact hs11_mem
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x22 := by
      rw [hs12, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs11_pc]; exact pc_step e.base 0x20 2
    have hs12_5 : s12.reg 5#5 = addr (a.state + buildersPartOffset m a) := by
      rw [hs12, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs11_5, hs11_10, BitVec.add_comm]
      simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hs12_1 : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_1
    have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_2
    have hs12_6 : s12.reg 6#5 = BitVec.ofNat 64 (buildersCount m a) := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_6
    have hs12_10 : s12.reg 10#5 = addr a.state := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_10
    have hs12_11 : s12.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_11
    have hs12_13 : s12.reg 13#5 = addr a.result := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_13
    have hs12_14 : s12.reg 14#5 = addr a.config := by rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_14
    have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs12, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs11_pres r hr
    -- 0x22: bgeu a1, t1, pc+50
    obtain ⟨m13, hst13, hb13, hag13⟩ :=
      step_bgeu_gen .minimal m12 s12 e.base 0x22 (by decide) (by decide) 0x0265f963#32 nw_22 nh_22
        50#13 6#5 11#5 (by decide) (dec_bgeu50 m12 hb12) hb12 hag12 hs12_pl him0' hs12_pc
    obtain ⟨s13, hs13⟩ : ∃ s13, s13 = cpuStep s12 iBgeu50 := ⟨_, rfl⟩
    rw [← hs13] at hag13
    have hs13_pl : CodePlaced .minimal e.base s13.mem := by rw [hs13, cpuStep_bgeu]; exact hs12_pl
    have hs13_mem : s13.mem = store64Mem m (addr a.result) 0#64 := by rw [hs13, cpuStep_bgeu]; exact hs12_mem
    have hs13_pc : s13.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (tailFailBase .minimal)
        else e.base + BitVec.ofNat 64 (midBase .minimal)) := by
      rw [hs13, cpuStep_bgeu, hs12_6, hs12_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt hidx_lt]
      by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp only [hge, ↓reduceIte, hs12_pc, tailFailBase,
          show (50#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 50 from by decide]
        exact pc_step e.base 0x22 50
      · simp only [hge, ↓reduceIte, midBase, cpuAdvance, hs12_pc]
        exact pc_step e.base 0x22 4
    have hs13_1 : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13, cpuStep_bgeu]; exact hs12_1
    have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13, cpuStep_bgeu]; exact hs12_2
    have hs13_5 : s13.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs13, cpuStep_bgeu]; exact hs12_5
    have hs13_10 : s13.reg 10#5 = addr a.state := by rw [hs13, cpuStep_bgeu]; exact hs12_10
    have hs13_11 : s13.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs13, cpuStep_bgeu]; exact hs12_11
    have hs13_13 : s13.reg 13#5 = addr a.result := by rw [hs13, cpuStep_bgeu]; exact hs12_13
    have hs13_14 : s13.reg 14#5 = addr a.config := by rw [hs13, cpuStep_bgeu]; exact hs12_14
    have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs13, cpuStep_bgeu]; exact hs12_pres r hr
    let evsPre : List Event := [
      ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iSdZero, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCmv14, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCld11, none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCluiN, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iAddi17 0x980#12), none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iCadd 17#5 10#5), none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iLd17 6#5), none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCluiN, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iAddi17 0x978#12), none⟩,
      ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iCadd 17#5 10#5), none⟩,
      ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iLd17 5#5), none⟩,
      ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iCadd 5#5 10#5), none⟩,
      ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 iBgeu50, none⟩]
    refine ⟨m13, s13, evsPre, hb13, hag13, hs13_pl, hs13_mem, hs13_pc,
      hs13_1, hs13_2, hs13_5, hs13_10, hs13_11, hs13_13, hs13_14, hs13_pres,
      ?_, rfl, ?_, ?_, ?_⟩
    · intro mF sF evsRest hrest
      exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
        (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
          (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 (.step rfl hst9 hs9 hag9
            (.step rfl hst10 hs10 hag10 (.step rfl hst11 hs11 hag11 (.step rfl hst12 hs12 hag12
              (.step rfl hst13 hs13 hag13 hrest))))))))))))
    · simp only [evsPre, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, dataAccessesAt]
      rw [hea0, hs2_11, hea6, hea10]; rfl
    · intro ev hev
      simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs6_2, hs7_2, hs8_2, hs9_2, hs10_2, hs11_2, hs12_2]
    · simp [evsPre, Contract.calls]

private theorem eval_mid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hlt : builderIndexVal m a < buildersCount m a)
    (hram0 : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (mPre : SailMachine) (sPre : CPU)
    (hbPre : ScalarBoard mPre) (hagPre : StateAgrees e.canRead mPre sPre)
    (hplPre : CodePlaced a.preset e.base sPre.mem)
    (hmemPre : sPre.mem = store64Mem m (addr a.result) 0#64)
    (hpcPre : sPre.pc = e.base + BitVec.ofNat 64 (midBase a.preset))
    (hs1Pre : sPre.reg 1#5 = e.cpu.reg 1#5)
    (hs2Pre : sPre.reg 2#5 = e.cpu.reg 2#5)
    (hs5Pre : sPre.reg 5#5 = addr (a.state + buildersPartOffset m a))
    (hs10Pre : sPre.reg 10#5 = addr a.state)
    (hs11Pre : sPre.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a))
    (hs13Pre : sPre.reg 13#5 = addr a.result)
    (hs14Pre : sPre.reg 14#5 = addr a.config)
    (hpresPre : ∀ r ∈ lp64dPreservedRegs, sPre.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mMid sMid evsMid,
      ScalarBoard mMid ∧
      StateAgrees e.canRead mMid sMid ∧
      CodePlaced a.preset e.base sMid.mem ∧
      sMid.mem = store64Mem m (addr a.result) 0#64 ∧
      sMid.pc = (if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
        then e.base + BitVec.ofNat 64 (tailOvBase a.preset)
        else e.base + BitVec.ofNat 64 (tailOkBase a.preset)) ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      sMid.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) ∧
      sMid.reg 7#5 = BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) ∧
      sMid.reg 13#5 = addr a.result ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ mF sF evsRest, SailWalk e.canRead mMid sMid mF sF evsRest →
        SailWalk e.canRead mPre sPre mF sF (evsMid ++ evsRest)) ∧
      evsMid.length = 8 ∧
      evsMid.flatMap Event.accesses =
        [⟨false, addr (a.state + stateSlotOffset), 8⟩,
         ⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩] ∧
      (∀ ev ∈ evsMid, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evsMid = [] := by
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hpart_ge : beaconStateMinBytes a.preset ≤ buildersPartOffset m a := hent.2.2.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_cfg : Fits a.config CONFIG_SIZE := hent.2.2.2.2.2.2.2.2.1
  have hfit_res : Fits a.result 8 := hent.2.2.2.2.2.2.2.2.2.2.1
  have hfit_slot : Fits (a.state + stateSlotOffset) 8 :=
    fits_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset)
  have hfit_del : Fits (a.config + configMinBuilderWithdrawabilityDelayOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := delay_offset_fits; omega
  have hal_slot : (a.state + stateSlotOffset) % 8 = 0 := by
    have h8 := hent.1; have ha := state_slot_offset_aligned; omega
  have hal_del : (a.config + configMinBuilderWithdrawabilityDelayOffset) % 8 = 0 := by
    have h8 := hent.2.2.2.2.2.2.2.1; have ha := delay_offset_aligned; omega
  have hap_res_st : Apart a.result 8 a.state (beaconStateMinBytes a.preset) := hent.2.2.2.2.2.2.2.2.2.2.2.1
  have hap_res_cfg : Apart a.result 8 a.config CONFIG_SIZE := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hap_res_slot : Apart a.result 8 (a.state + stateSlotOffset) 8 := by
    have hfs := state_slot_offset_fits a.preset
    unfold Apart at hap_res_st ⊢; omega
  have hap_res_del : Apart a.result 8 (a.config + configMinBuilderWithdrawabilityDelayOffset) 8 := by
    have hfd := delay_offset_fits
    unfold Apart at hap_res_cfg ⊢; omega
  have hcan_read := hadm.readPerm
  have hspan_slot : canReadSpan e.canRead (addr (a.state + stateSlotOffset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj))
  have hspan_del : canReadSpan e.canRead (addr (a.config + configMinBuilderWithdrawabilityDelayOffset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj =>
      hcan_read _ (Or.inr (Or.inr (Or.inr (by
        have h1 : a.config + configMinBuilderWithdrawabilityDelayOffset + j < 2 ^ 64 := by
          unfold Fits at hfit_del; omega
        rw [addr_add_nat _ j h1]
        simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
        have := delay_offset_fits; omega))))
  have hwin_slot : RAMWindow (addr (a.state + stateSlotOffset)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.state + stateSlotOffset) hfit_slot fun j hj =>
      hcan_read _ (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj))
  have hwin_del : RAMWindow (addr (a.config + configMinBuilderWithdrawabilityDelayOffset)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.config + configMinBuilderWithdrawabilityDelayOffset) hfit_del fun j hj =>
      hcan_read _ (Or.inr (Or.inr (Or.inr (by
        have h1 : a.config + configMinBuilderWithdrawabilityDelayOffset + j < 2 ^ 64 := by
          unfold Fits at hfit_del; omega
        rw [addr_add_nat _ j h1]
        simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
        have := delay_offset_fits; omega))))
  have hbm : builderMemBytes = 96 := rfl
  have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    have : builderIndexVal m a + 1 ≤ buildersCount m a := hlt
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ this
  have hmul_lt : builderMemBytes * builderIndexVal m a < 2 ^ 64 := by
    unfold Fits at hfit_part; omega
  have hba_lt : builderAddr m a (builderIndexVal m a) < 2 ^ 64 := by
    unfold Fits at hfit_part; unfold builderAddr; omega
  have hpart_lt : a.state + buildersPartOffset m a < 2 ^ 64 := by
    unfold Fits at hfit_part; omega
  have hoff0 : midBase a.preset + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev0 : midBase a.preset % 2 = 0 := by cases a.preset <;> decide
  have hoff4 : (midBase a.preset + 4) + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev4 : (midBase a.preset + 4) % 2 = 0 := by cases a.preset <;> decide
  have hoff8 : (midBase a.preset + 8) + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev8 : (midBase a.preset + 8) % 2 = 0 := by cases a.preset <;> decide
  have hoff10 : (midBase a.preset + 10) + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev10 : (midBase a.preset + 10) % 2 = 0 := by cases a.preset <;> decide
  have hoff14 : (midBase a.preset + 14) + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev14 : (midBase a.preset + 14) % 2 = 0 := by cases a.preset <;> decide
  have hoff18 : (midBase a.preset + 18) + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev18 : (midBase a.preset + 18) % 2 = 0 := by cases a.preset <;> decide
  have hoff22 : (midBase a.preset + 22) + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev22 : (midBase a.preset + 22) % 2 = 0 := by cases a.preset <;> decide
  have hoff24 : (midBase a.preset + 24) + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev24 : (midBase a.preset + 24) % 2 = 0 := by cases a.preset <;> decide
  -- +0: addi t1, zero, 0x60
  obtain ⟨m1, hst1, hb1, hag1⟩ :=
    step_i_addi a.preset mPre sPre e.base (midBase a.preset) hoff0 hev0 0x06000313#32 (w_mid0 a.preset) (h_mid0 a.preset)
      0x60#12 0#5 6#5 (dec_addi6_96 mPre hbPre) hbPre hagPre hplPre him0 hpcPre
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sPre iAddi6_96 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1, cpuStep_addi]; exact hplPre
  have hs1_mem : s1.mem = store64Mem m (addr a.result) 0#64 := by rw [hs1, cpuStep_addi]; exact hmemPre
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 4) := by
    rw [hs1, cpuStep_addi]; dsimp [cpuAdvance]; rw [hpcPre]; exact pc_step e.base _ 4
  have hs1_6 : s1.reg 6#5 = BitVec.ofNat 64 builderMemBytes := by
    rw [hs1, cpuStep_addi, cpuPut_reg_eq _ (by decide)]
    have h0 : sPre.reg 0#5 = 0#64 := rfl
    rw [h0]; decide
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1Pre
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2Pre
  have hs1_5 : s1.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5Pre
  have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10Pre
  have hs1_11 : s1.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11Pre
  have hs1_13 : s1.reg 13#5 = addr a.result := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13Pre
  have hs1_14 : s1.reg 14#5 = addr a.config := by rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs14Pre
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1, cpuStep_addi, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hpresPre r hr
  -- +4: mul t1, a1, t1
  obtain ⟨m2, hst2, hb2, hag2⟩ :=
    step_mul a.preset m1 s1 e.base (midBase a.preset + 4) hoff4 hev4 (w_mid4 a.preset) (h_mid4 a.preset)
      hb1 hag1 hs1_pl him0 hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iMul := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hs2, cpuStep_mul]; exact hs1_pl
  have hs2_mem : s2.mem = store64Mem m (addr a.result) 0#64 := by rw [hs2, cpuStep_mul]; exact hs1_mem
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 8) := by
    rw [hs2, cpuStep_mul]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base _ 4
  have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
    rw [hs2, cpuStep_mul, cpuPut_reg_eq _ (by decide), hs1_11, hs1_6]
    have hidx_lt : builderIndexVal m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
    have hbm_lt : builderMemBytes < 2 ^ 64 := by decide
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hbm_lt,
      Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hmul_lt), Nat.mul_comm]
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
  have hs2_5 : s2.reg 5#5 = addr (a.state + buildersPartOffset m a) := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_5
  have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
  have hs2_13 : s2.reg 13#5 = addr a.result := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_13
  have hs2_14 : s2.reg 14#5 = addr a.config := by rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_14
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2, cpuStep_mul, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs1_pres r hr
  -- +8: c.add t0, t1
  obtain ⟨m3, hst3, hb3, hag3⟩ :=
    step_c_add a.preset m2 s2 e.base (midBase a.preset + 8) hoff8 hev8 0x929a#16 (h_mid8 a.preset) (by decide)
      5#5 6#5 (dec_cadd5_6 m2 hb2) hb2 hag2 hs2_pl him0 hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 5#5 6#5) := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_pl : CodePlaced a.preset e.base s3.mem := by rw [hs3, cpuStep_cadd]; exact hs2_pl
  have hs3_mem : s3.mem = store64Mem m (addr a.result) 0#64 := by rw [hs3, cpuStep_cadd]; exact hs2_mem
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 10) := by
    rw [hs3, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base _ 2
  have hs3_5 : s3.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by
    rw [hs3, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs2_5, hs2_6]
    apply BitVec.eq_of_toNat_eq
    unfold builderAddr at hba_lt
    simp only [builderAddr, addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hpart_lt, Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hba_lt]
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
  have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_10
  have hs3_13 : s3.reg 13#5 = addr a.result := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_13
  have hs3_14 : s3.reg 14#5 = addr a.config := by rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_14
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hs2_pres r hr
  -- +10: ld t1, 0x30(a0)
  have hea3 : s3.reg 10#5 + (0x30#12 : BitVec 12).signExtend 64 = addr (a.state + stateSlotOffset) := by
    rw [hs3_10, show (0x30#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 stateSlotOffset from by decide]
    exact addr_add_nat a.state stateSlotOffset (by unfold Fits at hfit_slot; omega)
  obtain ⟨m4, hst4, hb4, hag4⟩ :=
    step_i_ld_off a.preset m3 s3 e.base (midBase a.preset + 10) hoff10 hev10 0x03053303#32 (w_mid10 a.preset) (h_mid10 a.preset)
      0x30#12 10#5 6#5 (dec_ld_slot m3 hb3) hb3 hag3 hs3_pl him0 hs3_pc
      (a.state + stateSlotOffset) hea3 hfit_slot hal_slot hwin_slot hspan_slot
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLdSlot := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_pl : CodePlaced a.preset e.base s4.mem := by rw [hs4, cpuStep_ld]; exact hs3_pl
  have hs4_mem : s4.mem = store64Mem m (addr a.result) 0#64 := by rw [hs4, cpuStep_ld]; exact hs3_mem
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 14) := by
    rw [hs4, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs3_pc]; exact pc_step e.base _ 4
  have hs4_6 : s4.reg 6#5 = BitVec.ofNat 64 (stateSlot m a) := by
    rw [hs4, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea3, hs3_mem,
      read64Mem_eq_ofNat_u64At _ _ hfit_slot,
      u64At_store64Mem_apart m a.result 0#64 _ hfit_res hfit_slot hap_res_slot]; rfl
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_1
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_2
  have hs4_5 : s4.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs4, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_5
  have hs4_13 : s4.reg 13#5 = addr a.result := by rw [hs4, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_13
  have hs4_14 : s4.reg 14#5 = addr a.config := by rw [hs4, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_14
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs3_pres r hr
  -- +14: srli t1, t1, {5|3}
  have hslot_lt : stateSlot m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
  have hsh_eq : (match a.preset with | .mainnet => 5#6 | .minimal => 3#6).toNat = log2SlotsPerEpoch a.preset := by
    cases a.preset <;> rfl
  have hstep_srli : ∃ m5, stepScalar.run m4 = .ok (some (iSrli (match a.preset with | .mainnet => 5#6 | .minimal => 3#6))) m5 ∧
      ScalarBoard m5 ∧ StateAgrees e.canRead m5 (cpuStep s4 (iSrli (match a.preset with | .mainnet => 5#6 | .minimal => 3#6))) := by
    cases hp : a.preset
    · exact step_srli .mainnet m4 s4 e.base (midBase .mainnet + 14) (hp ▸ hoff14) (hp ▸ hev14)
        0x00535313#32 w_mid14_m (hp ▸ h_mid14 .mainnet) 5#6 (dec_srli5 m4 hb4) hb4 hag4 (hp ▸ hs4_pl) (hp ▸ him0) (hp ▸ hs4_pc)
    · exact step_srli .minimal m4 s4 e.base (midBase .minimal + 14) (hp ▸ hoff14) (hp ▸ hev14)
        0x00335313#32 w_mid14_n (hp ▸ h_mid14 .minimal) 3#6 (dec_srli3 m4 hb4) hb4 hag4 (hp ▸ hs4_pl) (hp ▸ him0) (hp ▸ hs4_pc)
  obtain ⟨m5, hst5, hb5, hag5⟩ := hstep_srli
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 (iSrli (match a.preset with | .mainnet => 5#6 | .minimal => 3#6)) := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_pl : CodePlaced a.preset e.base s5.mem := by rw [hs5, cpuStep_srli]; exact hs4_pl
  have hs5_mem : s5.mem = store64Mem m (addr a.result) 0#64 := by rw [hs5, cpuStep_srli]; exact hs4_mem
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 18) := by
    rw [hs5, cpuStep_srli]; dsimp [cpuAdvance]; rw [hs4_pc]; exact pc_step e.base _ 4
  have hs5_6 : s5.reg 6#5 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hs5, cpuStep_srli, cpuPut_reg_eq _ (by decide), hs4_6, hsh_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hslot_lt, ← currentEpoch_eq_shiftRight, Nat.mod_eq_of_lt (currentEpoch_lt m a)]
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_srli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_1
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_srli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
  have hs5_5 : s5.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs5, cpuStep_srli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_5
  have hs5_13 : s5.reg 13#5 = addr a.result := by rw [hs5, cpuStep_srli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_13
  have hs5_14 : s5.reg 14#5 = addr a.config := by rw [hs5, cpuStep_srli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_14
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs5, cpuStep_srli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1]; exact hs4_pres r hr
  -- +18: ld t2, 0x520(a4)
  have hea5 : s5.reg 14#5 + (0x520#12 : BitVec 12).signExtend 64 =
      addr (a.config + configMinBuilderWithdrawabilityDelayOffset) := by
    rw [hs5_14, show (0x520#12 : BitVec 12).signExtend 64 =
      BitVec.ofNat 64 configMinBuilderWithdrawabilityDelayOffset from by decide]
    exact addr_add_nat a.config configMinBuilderWithdrawabilityDelayOffset (by unfold Fits at hfit_del; omega)
  obtain ⟨m6, hst6, hb6, hag6⟩ :=
    step_i_ld_off a.preset m5 s5 e.base (midBase a.preset + 18) hoff18 hev18 0x52073383#32 (w_mid18 a.preset) (h_mid18 a.preset)
      0x520#12 14#5 7#5 (dec_ld_delay m5 hb5) hb5 hag5 hs5_pl him0 hs5_pc
      (a.config + configMinBuilderWithdrawabilityDelayOffset) hea5 hfit_del hal_del hwin_del hspan_del
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLdDelay := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_pl : CodePlaced a.preset e.base s6.mem := by rw [hs6, cpuStep_ld]; exact hs5_pl
  have hs6_mem : s6.mem = store64Mem m (addr a.result) 0#64 := by rw [hs6, cpuStep_ld]; exact hs5_mem
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 22) := by
    rw [hs6, cpuStep_ld]; dsimp [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base _ 4
  have hs6_7 : s6.reg 7#5 = BitVec.ofNat 64 (minBuilderWithdrawabilityDelay m a) := by
    rw [hs6, cpuStep_ld, cpuPut_reg_eq _ (by decide), hea5, hs5_mem,
      read64Mem_eq_ofNat_u64At _ _ hfit_del,
      u64At_store64Mem_apart m a.result 0#64 _ hfit_res hfit_del hap_res_del]; rfl
  have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
  have hs6_5 : s6.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs6, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_5
  have hs6_6 : s6.reg 6#5 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs6, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_6
  have hs6_13 : s6.reg 13#5 = addr a.result := by rw [hs6, cpuStep_ld, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_13
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs6, cpuStep_ld, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1]; exact hs5_pres r hr
  -- +22: c.add t2, t1
  obtain ⟨m7, hst7, hb7, hag7⟩ :=
    step_c_add a.preset m6 s6 e.base (midBase a.preset + 22) hoff22 hev22 0x939a#16 (h_mid22 a.preset) (by decide)
      7#5 6#5 (dec_cadd7_6 m6 hb6) hb6 hag6 hs6_pl him0 hs6_pc
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iCadd 7#5 6#5) := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_pl : CodePlaced a.preset e.base s7.mem := by rw [hs7, cpuStep_cadd]; exact hs6_pl
  have hs7_mem : s7.mem = store64Mem m (addr a.result) 0#64 := by rw [hs7, cpuStep_cadd]; exact hs6_mem
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (midBase a.preset + 24) := by
    rw [hs7, cpuStep_cadd]; dsimp [cpuAdvance]; rw [hs6_pc]; exact pc_step e.base _ 2
  have hs7_7 : s7.reg 7#5 = BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
    rw [hs7, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs6_7, hs6_6]
    apply BitVec.eq_of_toNat_eq
    have hdel_lt : minBuilderWithdrawabilityDelay m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hdel_lt, Nat.mod_eq_of_lt (currentEpoch_lt m a),
      Nat.add_comm]
  have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_1
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
  have hs7_5 : s7.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs7, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_5
  have hs7_6 : s7.reg 6#5 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs7, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_6
  have hs7_13 : s7.reg 13#5 = addr a.result := by rw [hs7, cpuStep_cadd, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_13
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs7, cpuStep_cadd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1]; exact hs6_pres r hr
  -- +24: bltu t2, t1, pc+12
  obtain ⟨m8, hst8, hb8, hag8⟩ :=
    step_bltu_gen a.preset m7 s7 e.base (midBase a.preset + 24) hoff24 hev24 0x0063e663#32 (w_mid24 a.preset) (h_mid24 a.preset)
      12#13 6#5 7#5 (by decide) (dec_bltu12 m7 hb7) hb7 hag7 hs7_pl him0 hs7_pc
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iBltu12 := ⟨_, rfl⟩
  rw [← hs8] at hag8
  have hs8_pl : CodePlaced a.preset e.base s8.mem := by rw [hs8, cpuStep_bltu]; exact hs7_pl
  have hs8_mem : s8.mem = store64Mem m (addr a.result) 0#64 := by rw [hs8, cpuStep_bltu]; exact hs7_mem
  have hs8_pc : s8.pc = (if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
      then e.base + BitVec.ofNat 64 (tailOvBase a.preset)
      else e.base + BitVec.ofNat 64 (tailOkBase a.preset)) := by
    have hov_iff : (s7.reg 7#5).toNat < (s7.reg 6#5).toNat ↔
        2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a := by
      have hsum : s7.reg 7#5 = s6.reg 6#5 + s6.reg 7#5 := by
        rw [hs7, cpuStep_cadd, cpuPut_reg_eq _ (by decide), BitVec.add_comm]
      have h6_eq : s7.reg 6#5 = s6.reg 6#5 := hs7_6.trans hs6_6.symm
      have hdel_lt : minBuilderWithdrawabilityDelay m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
      rw [hsum, h6_eq, u64_add_lt_iff_overflow, hs6_6, hs6_7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (currentEpoch_lt m a), Nat.mod_eq_of_lt hdel_lt]
    rw [hs8, cpuStep_bltu]
    by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
    · have hblt : (s7.reg 7#5).toNat < (s7.reg 6#5).toNat := hov_iff.mpr hov
      simp only [hov, hblt, ↓reduceIte, hs7_pc, show (12#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 12 from by decide]
      have hto : tailOvBase a.preset = (midBase a.preset + 24) + 12 := by cases a.preset <;> decide
      rw [hto]; exact pc_step e.base _ 12
    · have hnblt : ¬((s7.reg 7#5).toNat < (s7.reg 6#5).toNat) := fun h => hov (hov_iff.mp h)
      simp only [hov, hnblt, ↓reduceIte, cpuAdvance, hs7_pc]
      have hok : tailOkBase a.preset = (midBase a.preset + 24) + 4 := by cases a.preset <;> decide
      rw [hok]; exact pc_step e.base _ 4
  have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_bltu]; exact hs7_1
  have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_bltu]; exact hs7_2
  have hs8_5 : s8.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)) := by rw [hs8, cpuStep_bltu]; exact hs7_5
  have hs8_7 : s8.reg 7#5 = BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
    rw [hs8, cpuStep_bltu]; exact hs7_7
  have hs8_13 : s8.reg 13#5 = addr a.result := by rw [hs8, cpuStep_bltu]; exact hs7_13
  have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs8, cpuStep_bltu]; exact hs7_pres r hr
  let evsMid : List Event := [
    ⟨sPre.pc, sPre.reg 2#5, dataAccessesAt sPre iAddi6_96, none⟩,
    ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iMul, none⟩,
    ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCadd 5#5 6#5), none⟩,
    ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLdSlot, none⟩,
    ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iSrli (match a.preset with | .mainnet => 5#6 | .minimal => 3#6)), none⟩,
    ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLdDelay, none⟩,
    ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iCadd 7#5 6#5), none⟩,
    ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iBltu12, none⟩]
  refine ⟨m8, s8, evsMid, hb8, hag8, hs8_pl, hs8_mem, hs8_pc,
    hs8_1, hs8_2, hs8_5, hs8_7, hs8_13, hs8_pres, ?_, rfl, ?_, ?_, ?_⟩
  · intro mF sF evsRest hrest
    exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
      (.step rfl hst4 hs4 hag4 (.step rfl hst5 hs5 hag5 (.step rfl hst6 hs6 hag6
        (.step rfl hst7 hs7 hag7 (.step rfl hst8 hs8 hag8 hrest)))))))
  · simp only [evsMid, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, dataAccessesAt]
    rw [hea3, hea5]; rfl
  · intro ev hev
    simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hs2Pre, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs6_2, hs7_2]
  · simp [evsMid, Contract.calls]

private theorem eval_tail_err (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (isFail : Bool)
    (hram0 : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (htxt : e.textBytes = fetchTextBytes a.preset)
    (mS : SailMachine) (sS : CPU)
    (hbS : ScalarBoard mS) (hagS : StateAgrees e.canRead mS sS)
    (hplS : CodePlaced a.preset e.base sS.mem)
    (hmemS : sS.mem = store64Mem m (addr a.result) 0#64)
    (hpcS : sS.pc = e.base + BitVec.ofNat 64 (if isFail then tailFailBase a.preset else tailOvBase a.preset))
    (hs1S : sS.reg 1#5 = e.cpu.reg 1#5)
    (hs2S : sS.reg 2#5 = e.cpu.reg 2#5)
    (hs13S : sS.reg 13#5 = addr a.result)
    (hpresS : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    let code : BitVec 6 := if isFail then 31#6 else 4#6
    ∃ mF sF evsTail,
      SailWalk e.canRead mS sS mF sF evsTail ∧
      sF.mem = store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (code.signExtend 64) ∧
      sF.reg 10#5 = 0#64 ∧
      sF.reg 2#5 = e.cpu.reg 2#5 ∧
      sF.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sF.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evsTail.length = 4 ∧
      evsTail.flatMap Event.accesses = [⟨true, addr a.result, 8⟩] ∧
      (∀ ev ∈ evsTail, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evsTail = [] := by
  intro code
  let baseOff := if isFail then tailFailBase a.preset else tailOvBase a.preset
  have hfit_res : Fits a.result 8 := hent.2.2.2.2.2.2.2.2.2.2.1
  have hal_res : a.result % 8 = 0 := hent.2.2.2.2.2.2.2.2.2.1
  have hwin_res : RAMWindow (addr a.result) 8 :=
    ramWindow_8_of_pointwise hram0 a.result hfit_res fun j hj =>
      (hadm.writePerm _ (Or.inl (within_of_add hfit_res hj))).1
  have hdisj_res : ∀ i < presetTextBytes a.preset, ¬Within a.result 8 (e.base + BitVec.ofNat 64 i) :=
    codePlaced_disj_writable e m a hadm htxt (fun j hj => Or.inl (within_of_add hfit_res hj)) hfit_res hplS.1.noWrap
  have hoff0 : baseOff + 2 ≤ presetTextBytes a.preset := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hev0 : baseOff % 2 = 0 := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hoff2 : (baseOff + 2) + 4 ≤ presetTextBytes a.preset := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hev2 : (baseOff + 2) % 2 = 0 := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hoff6 : (baseOff + 6) + 2 ≤ presetTextBytes a.preset := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hev6 : (baseOff + 6) % 2 = 0 := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hoff8 : (baseOff + 8) + 2 ≤ presetTextBytes a.preset := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  have hev8 : (baseOff + 8) % 2 = 0 := by dsimp only [baseOff]; cases isFail <;> cases a.preset <;> decide
  -- +0: c.li t0, {31|4}
  have hstep_li : ∃ m1, stepScalar.run mS = .ok (some (iCli5 code)) m1 ∧
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 (cpuStep sS (iCli5 code)) := by
    cases hfail : isFail
    · simp only [code, baseOff, hfail, Bool.false_eq_true, ↓reduceIte] at hoff0 hev0 hpcS ⊢
      exact step_c_li a.preset mS sS e.base (tailOvBase a.preset) hoff0 hev0 0x4291#16 (h_ov0 a.preset) (by decide)
        4#6 5#5 (dec_cli5_4 mS hbS) hbS hagS hplS him0 hpcS
    · simp only [code, baseOff, hfail, ↓reduceIte] at hoff0 hev0 hpcS ⊢
      exact step_c_li a.preset mS sS e.base (tailFailBase a.preset) hoff0 hev0 0x42fd#16 (h_fail0 a.preset) (by decide)
        31#6 5#5 (dec_cli5_31 mS hbS) hbS hagS hplS him0 hpcS
  obtain ⟨m1, hst1, hb1, hag1⟩ := hstep_li
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sS (iCli5 code) := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1, cpuStep_cli]; exact hplS
  have hs1_mem : s1.mem = store64Mem m (addr a.result) 0#64 := by rw [hs1, cpuStep_cli]; exact hmemS
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (baseOff + 2) := by
    rw [hs1, cpuStep_cli]; dsimp [cpuAdvance]; rw [hpcS]; exact pc_step e.base _ 2
  have hs1_5 : s1.reg 5#5 = code.signExtend 64 := by rw [hs1, cpuStep_cli, cpuPut_reg_eq _ (by decide)]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1S
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2S
  have hs1_13 : s1.reg 13#5 = addr a.result := by rw [hs1, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13S
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1, cpuStep_cli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1]; exact hpresS r hr
  -- +2: sd t0, 0(a3)
  have h0_zero : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hea1 : s1.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = addr a.result := by
    rw [h0_zero, BitVec.add_zero, hs1_13]
  have hw2 : lWord a.preset (baseOff + 2) = 0x0056b023#32 := by
    cases isFail <;> simp [baseOff, w_ov2, w_fail2]
  have hrvc2 : isRVC (lHalf a.preset (baseOff + 2)) = false := by
    cases isFail <;> simp [baseOff, h_ov2, h_fail2]
  obtain ⟨m2, hst2, hb2, hag2⟩ :=
    step_sd_off a.preset m1 s1 e.base (baseOff + 2) hoff2 hev2 0x0056b023#32 hw2 hrvc2
      0#12 5#5 13#5 (dec_sd5 m1 hb1) hb1 hag1 hs1_pl him0 hs1_pc
      a.result hea1 hfit_res hal_res hwin_res
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iSd5 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by
    rw [hs2, cpuStep_sd, hea1]; exact codePlaced_store64Mem hs1_pl a.result (s1.reg 5#5) hfit_res hdisj_res
  have hs2_mem : s2.mem = store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (code.signExtend 64) := by
    rw [hs2, cpuStep_sd, hea1, hs1_mem, hs1_5]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (baseOff + 6) := by
    rw [hs2, cpuStep_sd]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base _ 4
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_sd]; exact hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_sd]; exact hs1_2
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2, cpuStep_sd]; exact hs1_pres r hr
  -- +6: c.li a0, 0
  have hh6 : lHalf a.preset (baseOff + 6) = 0x4501#16 := by
    cases isFail <;> simp [baseOff, h_ov6, h_fail6]
  obtain ⟨m3, hst3, hb3, hag3⟩ :=
    step_c_li a.preset m2 s2 e.base (baseOff + 6) hoff6 hev6 0x4501#16 hh6 (by decide)
      0#6 10#5 (dec_li0 m2 hb2) hb2 hag2 hs2_pl him0 hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLi0 := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_pl : CodePlaced a.preset e.base s3.mem := by rw [hs3, cpuStep_cli]; exact hs2_pl
  have hs3_mem : s3.mem = store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (code.signExtend 64) := by
    rw [hs3, cpuStep_cli]; exact hs2_mem
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (baseOff + 8) := by
    rw [hs3, cpuStep_cli]; dsimp [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base _ 2
  have hs3_10 : s3.reg 10#5 = 0#64 := by rw [hs3, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3, cpuStep_cli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.1]; exact hs2_pres r hr
  -- +8: c.jr ra
  have hh8 : lHalf a.preset (baseOff + 8) = 0x8082#16 := by
    cases isFail <;> simp [baseOff, h_ov8, h_fail8]
  have hra_even : (s3.reg 1#5).toNat % 2 = 0 := by rw [hs3_1]; exact hadm.raEven
  obtain ⟨m4, hst4, hb4, hag4⟩ :=
    step_ret a.preset m3 s3 e.base (baseOff + 8) hoff8 hev8 hh8 hb3 hag3 hs3_pl him0 hs3_pc hra_even
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iRet := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_mem : s4.mem = store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (code.signExtend 64) := by
    rw [hs4, cpuStep_ret]; exact hs3_mem
  have hs4_10 : s4.reg 10#5 = 0#64 := by rw [hs4, cpuStep_ret]; exact hs3_10
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_ret]; exact hs3_2
  have hs4_pc : s4.pc = e.cpu.reg 1#5 := by
    rw [hs4, cpuStep_ret, hs3_1]; exact mask1_eq_of_even _ hadm.raEven
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4, cpuStep_ret]; exact hs3_pres r hr
  let evsTail : List Event := [
    ⟨sS.pc, sS.reg 2#5, dataAccessesAt sS (iCli5 code), none⟩,
    ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iSd5, none⟩,
    ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLi0, none⟩,
    ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iRet, none⟩]
  refine ⟨m4, s4, evsTail, ?_, hs4_mem, hs4_10, hs4_2, hs4_pc, hs4_pres, rfl, ?_, ?_, ?_⟩
  · exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.step rfl hst3 hs3 hag3
      (.last rfl hst4 hs4 hag4)))
  · simp only [evsTail, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, dataAccessesAt]
    rw [hea1]
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> simp [hs2S, hs1_2, hs2_2, hs3_2]
  · simp [evsTail, Contract.calls]

private theorem eval_tail_ok (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hlt : builderIndexVal m a < buildersCount m a)
    (hram0 : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (htxt : e.textBytes = fetchTextBytes a.preset)
    (mS : SailMachine) (sS : CPU)
    (hbS : ScalarBoard mS) (hagS : StateAgrees e.canRead mS sS)
    (hplS : CodePlaced a.preset e.base sS.mem)
    (hmemS : sS.mem = store64Mem m (addr a.result) 0#64)
    (hpcS : sS.pc = e.base + BitVec.ofNat 64 (tailOkBase a.preset))
    (hs1S : sS.reg 1#5 = e.cpu.reg 1#5)
    (hs2S : sS.reg 2#5 = e.cpu.reg 2#5)
    (hs5S : sS.reg 5#5 = addr (builderAddr m a (builderIndexVal m a)))
    (hs7S : sS.reg 7#5 = BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a))
    (hpresS : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mF sF evsTail,
      SailWalk e.canRead mS sS mF sF evsTail ∧
      sF.mem = store64Mem (store64Mem m (addr a.result) 0#64)
        (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
        (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) ∧
      sF.reg 10#5 = 0#64 ∧
      sF.reg 2#5 = e.cpu.reg 2#5 ∧
      sF.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sF.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evsTail.length = 3 ∧
      evsTail.flatMap Event.accesses =
        [⟨true, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩] ∧
      (∀ ev ∈ evsTail, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evsTail = [] := by
  have hpart_ge : beaconStateMinBytes a.preset ≤ buildersPartOffset m a := hent.2.2.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hwe_fits_m : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
  have hfit_we : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 :=
    fits_builder_field m a hfit_part hlt builderWithdrawableEpochOffset hwe_fits_m
  have hal_we : (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) % 8 = 0 := by
    have hbm : builderMemBytes = 8 * 12 := rfl
    have hwo : builderWithdrawableEpochOffset = 8 * 11 := rfl
    have hst8 : a.state % 8 = 0 := hent.1
    have hp8 : buildersPartOffset m a % 8 = 0 := hent.2.2.1
    unfold builderAddr
    rw [hbm, hwo]
    omega
  have hwin_we : RAMWindow (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) 8 :=
    ramWindow_8_of_pointwise hram0 _ hfit_we fun j hj =>
      (hadm.writePerm _ (Or.inr ⟨hlt, within_of_add hfit_we hj⟩)).1
  have hdisj_we : ∀ i < presetTextBytes a.preset,
      ¬Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 (e.base + BitVec.ofNat 64 i) :=
    codePlaced_disj_writable e m a hadm htxt
      (fun j hj => Or.inr ⟨hlt, within_of_add hfit_we hj⟩)
      hfit_we hplS.1.noWrap
  have hoff0 : tailOkBase a.preset + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev0 : tailOkBase a.preset % 2 = 0 := by cases a.preset <;> decide
  have hoff4 : (tailOkBase a.preset + 4) + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev4 : (tailOkBase a.preset + 4) % 2 = 0 := by cases a.preset <;> decide
  have hoff6 : (tailOkBase a.preset + 6) + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev6 : (tailOkBase a.preset + 6) % 2 = 0 := by cases a.preset <;> decide
  -- +0: sd t2, 0x58(t0)
  have hea0 : sS.reg 5#5 + (0x58#12 : BitVec 12).signExtend 64 =
      addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
    rw [hs5S, show (0x58#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 builderWithdrawableEpochOffset from by decide]
    exact addr_add_nat (builderAddr m a (builderIndexVal m a)) builderWithdrawableEpochOffset (by unfold Fits at hfit_we; omega)
  obtain ⟨m1, hst1, hb1, hag1⟩ :=
    step_sd_off a.preset mS sS e.base (tailOkBase a.preset) hoff0 hev0 0x0472bc23#32 (w_ok0 a.preset) (h_ok0 a.preset)
      0x58#12 7#5 5#5 (dec_sd_we mS hbS) hbS hagS hplS him0 hpcS
      (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) hea0 hfit_we hal_we hwin_we
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sS iSdWe := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by
    rw [hs1, cpuStep_sd, hea0]
    exact codePlaced_store64Mem hplS _ (sS.reg 7#5) hfit_we hdisj_we
  have hs1_mem : s1.mem = store64Mem (store64Mem m (addr a.result) 0#64)
      (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
      (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) := by
    rw [hs1, cpuStep_sd, hea0, hmemS, hs7S]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOkBase a.preset + 4) := by
    rw [hs1, cpuStep_sd]; dsimp [cpuAdvance]; rw [hpcS]; exact pc_step e.base _ 4
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_sd]; exact hs1S
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_sd]; exact hs2S
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1, cpuStep_sd]; exact hpresS r hr
  -- +4: c.li a0, 0
  obtain ⟨m2, hst2, hb2, hag2⟩ :=
    step_c_li a.preset m1 s1 e.base (tailOkBase a.preset + 4) hoff4 hev4 0x4501#16 (h_ok4 a.preset) (by decide)
      0#6 10#5 (dec_li0 m1 hb1) hb1 hag1 hs1_pl him0 hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLi0 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hs2, cpuStep_cli]; exact hs1_pl
  have hs2_mem : s2.mem = store64Mem (store64Mem m (addr a.result) 0#64)
      (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
      (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) := by
    rw [hs2, cpuStep_cli]; exact hs1_mem
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOkBase a.preset + 6) := by
    rw [hs2, cpuStep_cli]; dsimp [cpuAdvance]; rw [hs1_pc]; exact pc_step e.base _ 2
  have hs2_10 : s2.reg 10#5 = 0#64 := by rw [hs2, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_cli, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_2
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2, cpuStep_cli, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2.1]; exact hs1_pres r hr
  -- +6: c.jr ra
  have hra_even : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_1]; exact hadm.raEven
  obtain ⟨m3, hst3, hb3, hag3⟩ :=
    step_ret a.preset m2 s2 e.base (tailOkBase a.preset + 6) hoff6 hev6 (h_ok6 a.preset) hb2 hag2 hs2_pl him0 hs2_pc hra_even
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iRet := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_mem : s3.mem = store64Mem (store64Mem m (addr a.result) 0#64)
      (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
      (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) := by
    rw [hs3, cpuStep_ret]; exact hs2_mem
  have hs3_10 : s3.reg 10#5 = 0#64 := by rw [hs3, cpuStep_ret]; exact hs2_10
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_ret]; exact hs2_2
  have hs3_pc : s3.pc = e.cpu.reg 1#5 := by
    rw [hs3, cpuStep_ret, hs2_1]; exact mask1_eq_of_even _ hadm.raEven
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3, cpuStep_ret]; exact hs2_pres r hr
  let evsTail : List Event := [
    ⟨sS.pc, sS.reg 2#5, dataAccessesAt sS iSdWe, none⟩,
    ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLi0, none⟩,
    ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iRet, none⟩]
  refine ⟨m3, s3, evsTail, ?_, hs3_mem, hs3_10, hs3_2, hs3_pc, hs3_pres, rfl, ?_, ?_, ?_⟩
  · exact .step rfl hst1 hs1 hag1 (.step rfl hst2 hs2 hag2 (.last rfl hst3 hs3 hag3))
  · simp only [evsTail, List.flatMap_cons, List.flatMap_nil, List.append_nil, dataAccessesAt]
    rw [hea0]
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> simp [hs2S, hs1_2, hs2_2]
  · simp [evsTail, Contract.calls]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvm : VariantMatch e a.preset) :
    ∃ f evs,
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      evs.flatMap Event.accesses = runAccesses m a ∧
      evs.length = runSteps m a ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Returned e f ∧
      f.cpu.reg 10#5 = 0#64 ∧
      f.cpu.mem =
        (if buildersCount m a ≤ builderIndexVal m a then
          store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (BitVec.ofNat 64 Status.INVALID_VALIDATOR_INDEX)
        else if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then
          store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (BitVec.ofNat 64 Status.INVALID_OVERFLOW)
        else
          store64Mem (store64Mem m (addr a.result) 0#64)
            (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
            (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a))) := by
  obtain ⟨v, _, hvPreset, htxt, hentry, hview, hboard_v, hplaced_v, himgRead_v, _⟩ := hvm
  rw [hvPreset] at htxt hplaced_v himgRead_v
  have hboard : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := by
    rw [← hboard_v]; exact hadm.board
  have hview' : StateAgrees e.canRead e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hplaced : CodePlaced a.preset e.base e.cpu.mem := by rw [← hplaced_v]; exact hadm.placed
  have himgRead : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← himgRead_v]; exact hadm.imageRead
  obtain ⟨mPre, sPre, evsPre, hbPre, hagPre, hplPre, hmemPre, hpcPre,
    hs1Pre, hs2Pre, hs5Pre, hs10Pre, hs11Pre, hs13Pre, hs14Pre, hpresPre,
    hPreWalk, hPreLen, hPreAcc, hPreSp, hPreCalls⟩ :=
    eval_prefix e m a hent hboard.1 hboard.2 hview' hplaced himgRead hadm htxt hentry
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · have hpcPre' : sPre.pc = e.base + BitVec.ofNat 64 (if true then tailFailBase a.preset else tailOvBase a.preset) := by
      simp [hpcPre, hge]
    obtain ⟨mF, sF, evsTail, hTailWalk, hFmem, hF10, hF2, hFpc, hFpres, hTailLen, hTailAcc, hTailSp, hTailCalls⟩ :=
      eval_tail_err e m a hent true hboard.2 himgRead hadm htxt mPre sPre hbPre hagPre hplPre hmemPre hpcPre'
        hs1Pre hs2Pre hs13Pre hpresPre
    refine ⟨⟨mF, sF⟩, evsPre ++ evsTail, hPreWalk mF sF evsTail hTailWalk, ?_, ?_, ?_, ?_,
      ⟨hFpc, hFpres⟩, hF10, ?_⟩
    · simp only [runAccesses, hge, ↓reduceIte, List.flatMap_append, hPreAcc, hTailAcc]; rfl
    · simp [runSteps, hge, hPreLen, hTailLen]
    · rw [calls_append, hPreCalls, hTailCalls]; rfl
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hPreSp ev h1
      · exact hTailSp ev h2
    · simp only [hge, ↓reduceIte, hFmem]
      congr 1
  · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    have hpcPre' : sPre.pc = e.base + BitVec.ofNat 64 (midBase a.preset) := by simp [hpcPre, hge]
    obtain ⟨mMid, sMid, evsMid, hbMid, hagMid, hplMid, hmemMid, hpcMid,
      hs1Mid, hs2Mid, hs5Mid, hs7Mid, hs13Mid, hpresMid,
      hMidWalk, hMidLen, hMidAcc, hMidSp, hMidCalls⟩ :=
      eval_mid e m a hent hlt hboard.2 himgRead hadm mPre sPre hbPre hagPre hplPre hmemPre hpcPre'
        hs1Pre hs2Pre hs5Pre hs10Pre hs11Pre hs13Pre hs14Pre hpresPre
    by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
    · have hpcMid' : sMid.pc = e.base + BitVec.ofNat 64 (if false then tailFailBase a.preset else tailOvBase a.preset) := by
        simp [hpcMid, hov]
      obtain ⟨mF, sF, evsTail, hTailWalk, hFmem, hF10, hF2, hFpc, hFpres, hTailLen, hTailAcc, hTailSp, hTailCalls⟩ :=
        eval_tail_err e m a hent false hboard.2 himgRead hadm htxt mMid sMid hbMid hagMid hplMid hmemMid hpcMid'
          hs1Mid hs2Mid hs13Mid hpresMid
      refine ⟨⟨mF, sF⟩, evsPre ++ (evsMid ++ evsTail),
        hPreWalk mF sF (evsMid ++ evsTail) (hMidWalk mF sF evsTail hTailWalk),
        ?_, ?_, ?_, ?_, ⟨hFpc, hFpres⟩, hF10, ?_⟩
      · simp only [runAccesses, hge, hov, ↓reduceIte,
          List.flatMap_append, hPreAcc, hMidAcc, hTailAcc]; rfl
      · simp [runSteps, hge, hov, hPreLen, hMidLen, hTailLen]
      · rw [calls_append, hPreCalls, calls_append, hMidCalls, hTailCalls]; rfl
      · intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · exact hPreSp ev h1
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact hMidSp ev h2a
          · exact hTailSp ev h2b
      · simp only [hge, hov, ↓reduceIte, hFmem]
        congr 1
    · have hpcMid' : sMid.pc = e.base + BitVec.ofNat 64 (tailOkBase a.preset) := by simp [hpcMid, hov]
      obtain ⟨mF, sF, evsTail, hTailWalk, hFmem, hF10, hF2, hFpc, hFpres, hTailLen, hTailAcc, hTailSp, hTailCalls⟩ :=
        eval_tail_ok e m a hent hlt hboard.2 himgRead hadm htxt mMid sMid hbMid hagMid hplMid hmemMid hpcMid'
          hs1Mid hs2Mid hs5Mid hs7Mid hpresMid
      refine ⟨⟨mF, sF⟩, evsPre ++ (evsMid ++ evsTail),
        hPreWalk mF sF (evsMid ++ evsTail) (hMidWalk mF sF evsTail hTailWalk),
        ?_, ?_, ?_, ?_, ⟨hFpc, hFpres⟩, hF10, ?_⟩
      · simp only [runAccesses, hge, hov, ↓reduceIte,
          List.flatMap_append, hPreAcc, hMidAcc, hTailAcc]; rfl
      · simp [runSteps, hge, hov, hPreLen, hMidLen, hTailLen]
      · rw [calls_append, hPreCalls, calls_append, hMidCalls, hTailCalls]; rfl
      · intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · exact hPreSp ev h1
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact hMidSp ev h2a
          · exact hTailSp ev h2b
      · simp only [hge, hov, ↓reduceIte, hFmem]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

private theorem mem_writes_of_accesses (e : Env) (evs : List Event) (acc : List DataAccess)
    (hacc : evs.flatMap Event.accesses = acc) :
    (dataBytes e true evs) = ((acc.filter (·.write == true)).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
  simp [dataBytes, hacc]

private theorem mem_reads_of_accesses (e : Env) (evs : List Event) (acc : List DataAccess)
    (hacc : evs.flatMap Event.accesses = acc) :
    (dataBytes e false evs) = ((acc.filter (·.write == false)).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
  simp [dataBytes, hacc]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hwalk, hacc_all, hlen_all, hcalls_all, hstack_all, hret, ha0, hafter⟩ :=
    eval_fn e m a hent hfix hadm hvm
  obtain ⟨v, _, hpv, _, _, _, _, _, _, hexecEq⟩ := hvm
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hpart_ge : beaconStateMinBytes a.preset ≤ buildersPartOffset m a := hent.2.2.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_cfg : Fits a.config CONFIG_SIZE := hent.2.2.2.2.2.2.2.2.1
  have hfit_res : Fits a.result 8 := hent.2.2.2.2.2.2.2.2.2.2.1
  have hap_res_st : Apart a.result 8 a.state (beaconStateMinBytes a.preset) := hent.2.2.2.2.2.2.2.2.2.2.2.1
  have hap_res_part : Apart a.result 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hguar_result : spec.result m a (project e f.cpu evs).status (project e f.cpu evs).after := by
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · have hst : (project e f.cpu evs).status = Status.OK := by simp [project, ha0]; rfl
      have haft : (project e f.cpu evs).after =
          store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (BitVec.ofNat 64 Status.INVALID_VALIDATOR_INDEX) := by
        simp [project, hafter, hge]
      have haft_res : HoldsU64 (project e f.cpu evs).after a.result Status.INVALID_VALIDATOR_INDEX := by
        refine ⟨by decide, ?_⟩
        rw [haft]; change u64At (store64Mem _ (addr a.result) _) a.result = _
        rw [u64At_store64Mem _ a.result _ hfit_res]; decide
      have haft_unchanged : ∀ p, ¬Within a.result 8 p → (project e f.cpu evs).after p = m p := by
        intro p hnr
        rw [haft, store64Mem_outside _ a.result _ hfit_res p hnr, store64Mem_outside _ a.result _ hfit_res p hnr]
      rw [spec_result_eq_outOfRange hge]
      refine ⟨hst, haft_res, ?_, ?_⟩
      · intro i hi; apply haft_unchanged
        have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
        intro hwr; unfold Within Lantern.Reference.addr at hwr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hwr
        rcases hap_res_st with h | h <;> omega
      · intro i hi; apply haft_unchanged
        have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
        intro hwr; unfold Within Lantern.Reference.addr at hwr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hwr
        rcases hap_res_part with h | h <;> omega
    · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
      by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
      · have hst : (project e f.cpu evs).status = Status.OK := by simp [project, ha0]; rfl
        have haft : (project e f.cpu evs).after =
            store64Mem (store64Mem m (addr a.result) 0#64) (addr a.result) (BitVec.ofNat 64 Status.INVALID_OVERFLOW) := by
          simp [project, hafter, hge, hov]
        have haft_res : HoldsU64 (project e f.cpu evs).after a.result Status.INVALID_OVERFLOW := by
          refine ⟨by decide, ?_⟩
          rw [haft]; change u64At (store64Mem _ (addr a.result) _) a.result = _
          rw [u64At_store64Mem _ a.result _ hfit_res]; decide
        have haft_unchanged : ∀ p, ¬Within a.result 8 p → (project e f.cpu evs).after p = m p := by
          intro p hnr
          rw [haft, store64Mem_outside _ a.result _ hfit_res p hnr, store64Mem_outside _ a.result _ hfit_res p hnr]
        rw [spec_result_eq_overflow hlt hov]
        refine ⟨hst, haft_res, ?_, ?_⟩
        · intro i hi; apply haft_unchanged
          have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
          intro hwr; unfold Within Lantern.Reference.addr at hwr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hwr
          rcases hap_res_st with h | h <;> omega
        · intro i hi; apply haft_unchanged
          have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
          intro hwr; unfold Within Lantern.Reference.addr at hwr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hwr
          rcases hap_res_part with h | h <;> omega
      · have hok : currentEpoch m a + minBuilderWithdrawabilityDelay m a < 2 ^ 64 := Nat.lt_of_not_le hov
        have hst : (project e f.cpu evs).status = Status.OK := by simp [project, ha0]; rfl
        have hwe_fits_m : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
        have hfit_we : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 :=
          fits_builder_field m a hfit_part hlt builderWithdrawableEpochOffset hwe_fits_m
        have hap_res_we : Apart a.result 8 (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
          have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
            have : builderIndexVal m a + 1 ≤ buildersCount m a := hlt
            calc builderMemBytes * builderIndexVal m a + builderMemBytes
                = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ this
          unfold Apart at hap_res_part ⊢; unfold builderAddr; omega
        have haft : (project e f.cpu evs).after =
            store64Mem (store64Mem m (addr a.result) 0#64)
              (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
              (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) := by
          simp [project, hafter, hge, hov]
        have haft_res : HoldsU64 (project e f.cpu evs).after a.result validResult := by
          refine ⟨by decide, ?_⟩
          rw [haft]
          change u64At (store64Mem (store64Mem m (addr a.result) 0#64) _ _) a.result = validResult
          have hap_we_res : Apart (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 a.result 8 := by
            unfold Apart at hap_res_we ⊢; omega
          rw [u64At_store64Mem_apart _ _ _ a.result hfit_we hfit_res hap_we_res,
            u64At_store64Mem m a.result 0#64 hfit_res]; decide
        have haft_we : HoldsU64 (project e f.cpu evs).after
            (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)
            (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
          refine ⟨hok, ?_⟩
          rw [haft]
          change u64At (store64Mem _ _ _) _ = _
          rw [u64At_store64Mem _ _ _ hfit_we, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok]
        have haft_unchanged : ∀ p, ¬Within a.result 8 p →
            ¬Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 p →
            (project e f.cpu evs).after p = m p := by
          intro p hnr hnw
          rw [haft, store64Mem_outside _ _ _ hfit_we p hnw, store64Mem_outside _ a.result _ hfit_res p hnr]
        rw [spec_result_eq_ok hlt hok]
        refine ⟨hst, haft_res, haft_we, ?_, ?_⟩
        · intro i hi; apply haft_unchanged
          · have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
            intro hwr; unfold Within Lantern.Reference.addr at hwr
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hwr
            rcases hap_res_st with h | h <;> omega
          · have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
            intro hww; unfold Within Lantern.Reference.addr at hww
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hww
            unfold builderAddr at hww; omega
        · intro i hi hnot; apply haft_unchanged
          · have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
            intro hwr; unfold Within Lantern.Reference.addr at hwr
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hwr
            rcases hap_res_part with h | h <;> omega
          · have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
            intro hww; apply hnot
            unfold Within Lantern.Reference.addr at hww
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hww
            unfold builderAddr at hww; omega
  have hguar_writes : ∀ p ∈ (project e f.cpu evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · simp only [runAccesses, hge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with rfl | rfl | rfl | rfl | rfl
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inl (within_of_add hfit_res hj))
      · simp at hacc_w
      · simp at hacc_w
      · simp at hacc_w
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inl (within_of_add hfit_res hj))
    · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
      by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
      · simp only [runAccesses, hge, hov, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inl (within_of_add hfit_res hj))
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inl (within_of_add hfit_res hj))
      · simp only [runAccesses, hge, hov, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inl (within_of_add hfit_res hj))
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr ⟨hlt, within_of_add (fits_builder_field m a hfit_part hlt builderWithdrawableEpochOffset (by decide)) hj⟩)
  have hguar_reads : ∀ p ∈ (project e f.cpu evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · simp only [runAccesses, hge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with rfl | rfl | rfl | rfl | rfl
      · simp at hacc_r
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
      · simp at hacc_r
    · have h_del_within : ∀ j < 8, Within a.config CONFIG_SIZE
          (addr (a.config + configMinBuilderWithdrawabilityDelayOffset) + BitVec.ofNat 64 j) := by
        intro j hj
        have h1 : a.config + configMinBuilderWithdrawabilityDelayOffset + j < 2 ^ 64 := by
          unfold Fits at hfit_cfg; have := delay_offset_fits; omega
        rw [addr_add_nat _ j h1]
        simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
        have := delay_offset_fits; omega
      by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
      · simp only [runAccesses, hge, hov, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hacc_r
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inr (Or.inr (Or.inr (h_del_within j hj))))
        · simp at hacc_r
      · simp only [runAccesses, hge, hov, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
        rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hacc_r
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩; exact Or.inl (Or.inr (Or.inr (Or.inr (h_del_within j hj))))
        · simp at hacc_r
  have hguar_stack : (project e f.cpu evs).stack ≤ spec.stackBound .riscv64 m a := by
    change stackUse e evs ≤ 0
    rw [stackUse_eq_zero_of_sp e evs hstack_all]; exact Nat.zero_le _
  have hguar_steps : (project e f.cpu evs).steps ≤ stepBound m a := by
    change evs.length ≤ stepBound m a
    rw [hlen_all]; exact runSteps_le m a
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p →
      (project e f.cpu evs).after p = m p := by
    intro p hnw _ _
    dsimp only [project]
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · simp only [hafter, hge, ↓reduceIte]
      exact (store64Mem_outside _ a.result _ hfit_res p fun h => hnw (Or.inl h)).trans
        (store64Mem_outside m a.result 0#64 hfit_res p fun h => hnw (Or.inl h))
    · by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
      · simp only [hafter, hge, hov, ↓reduceIte]
        exact (store64Mem_outside _ a.result _ hfit_res p fun h => hnw (Or.inl h)).trans
          (store64Mem_outside m a.result 0#64 hfit_res p fun h => hnw (Or.inl h))
      · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
        have hfit_we : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 :=
          fits_builder_field m a hfit_part hlt builderWithdrawableEpochOffset (by decide)
        simp only [hafter, hge, hov, ↓reduceIte]
        rw [store64Mem_outside _ _ _ hfit_we p (fun h => hnw (Or.inr ⟨hlt, h⟩)),
          store64Mem_outside m a.result 0#64 hfit_res p (fun h => hnw (Or.inl h))]
  have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e f.cpu evs) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun hnz => False.elim (hnz (by simp [project, ha0]))
      noFailedEffects := fun hnz => False.elim (hnz (by simp [project, ha0]))
      calls := fun c hc => by simp [project, hcalls_all] at hc
      stack := hguar_stack
      steps := hguar_steps
      effects := rfl }
  refine ⟨⟨f, project e f.cpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hexecEq]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hexecEq] at hw'
    obtain ⟨_, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj]
    refine ⟨?_, ?_⟩
    · change spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e f'.cpu evs)
      simpa [hcpu] using hguar
    · change Returned e f'
      rcases hret with ⟨hrc1, hrc2⟩
      exact ⟨by simpa [hcpu] using hrc1, fun r hr => by simpa [hcpu] using hrc2 r hr⟩

private theorem pubFilter_eq_of_public_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) (p : Addr) :
    (!decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (!decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  have hbase : e₁.base = e₂.base := hpub.1
  have htxt : e₁.textBytes = e₂.textBytes := hpub.2.1
  have hsp : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hbnd : e₁.bound = e₂.bound := hpub.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by simp [Contract.stack, hbnd, hsp]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by simp [Contract.image, hbase, htxt]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hvm1⟩ ⟨⟨hfix2, hadm2⟩, hvm2⟩ hpub hmem_agree hex1 hex2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  obtain ⟨evs1', hw1', hproj1⟩ := hex1
  obtain ⟨evs2', hw2', hproj2⟩ := hex2
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec1⟩ := hvm1
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec2⟩ := hvm2
  change SailWalk e₁.canRead e₁.sail e₁.cpu f₁'.sail f₁'.cpu evs1 at hwalk1
  change SailWalk e₂.canRead e₂.sail e₂.cpu f₂'.sail f₂'.cpu evs2 at hwalk2
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk2 hw2'
  obtain ⟨_, hfit_st, _, _, _, _, hfit_idx, _, hfit_cfg, _⟩ := hent1
  have hidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj)))) id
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
    · have hslot_eq : stateSlot m₁ a = stateSlot m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj)) id
      have hepoch_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
        unfold currentEpoch; rw [hslot_eq]
      have hdel_eq : minBuilderWithdrawabilityDelay m₁ a = minBuilderWithdrawabilityDelay m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        have h1 : a.config + configMinBuilderWithdrawabilityDelayOffset + j < 2 ^ 64 := by
          unfold Fits at hfit_cfg; have := delay_offset_fits; omega
        exact hmem_agree _ (Or.inr (Or.inr (Or.inr (by
          rw [addr_add_nat _ j h1]
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
          have := delay_offset_fits; omega)))) id
      simp only [hge, ↓reduceIte, hepoch_eq, hdel_eq, hba_eq]
  have hsteps_eq : runSteps m₁ a = runSteps m₂ a := by
    unfold runSteps
    rw [hidx_eq, hcnt_eq]
    by_cases hge : buildersCount m₂ a ≤ builderIndexVal m₂ a
    · simp only [hge, ↓reduceIte]
    · have hslot_eq : stateSlot m₁ a = stateSlot m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj)) id
      have hepoch_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
        unfold currentEpoch; rw [hslot_eq]
      have hdel_eq : minBuilderWithdrawabilityDelay m₁ a = minBuilderWithdrawabilityDelay m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        have h1 : a.config + configMinBuilderWithdrawabilityDelayOffset + j < 2 ^ 64 := by
          unfold Fits at hfit_cfg; have := delay_offset_fits; omega
        exact hmem_agree _ (Or.inr (Or.inr (Or.inr (by
          rw [addr_add_nat _ j h1]
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
          have := delay_offset_fits; omega)))) id
      simp only [hge, ↓reduceIte, hepoch_eq, hdel_eq]
  have hpf := funext (pubFilter_eq_of_public_eq (e₁ := e₁) (e₂ := e₂) hpub)
  have hwr_eq : dataBytes e₁ true evs1 = dataBytes e₂ true evs2 := by
    rw [mem_writes_of_accesses e₁ evs1 (runAccesses m₁ a) hacc1,
      mem_writes_of_accesses e₂ evs2 (runAccesses m₂ a) hacc2, hacc_eq, hpf]
  have hrd_eq : dataBytes e₁ false evs1 = dataBytes e₂ false evs2 := by
    rw [mem_reads_of_accesses e₁ evs1 (runAccesses m₁ a) hacc1,
      mem_reads_of_accesses e₂ evs2 (runAccesses m₂ a) hacc2, hacc_eq, hpf]
  have hcl_eq : Contract.calls e₁ evs1 = Contract.calls e₂ evs2 := by
    rw [hcalls1, hcalls2]
  have hst_eq : evs1.length = evs2.length := by rw [hlen1, hlen2, hsteps_eq]
  rw [hproj1, hproj2]
  exact ⟨hrd_eq, hwr_eq, hcl_eq, rfl, hst_eq⟩

/-! ## Non-Vacuity Witness -/

section Witness

private def wBase : Addr := BitVec.ofNat 64 0x80001000
private def wSp   : Addr := BitVec.ofNat 64 0x80010000
private def wRa   : Addr := BitVec.ofNat 64 0x80002000

private def wArgs : Args where
  preset := .minimal
  state := 0x80020000
  builderIndex := 0x80030000
  config := 0x80040000
  result := 0x80050000

private def wRefMem (p : Addr) : BitVec 8 :=
  if p.toNat = wArgs.state + buildersOffset .minimal + 1 then 0x30#8
  else if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (p.toNat - 0x80001000)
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
  (insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal))
    0x80030000 8)
    0x80040000 CONFIG_SIZE)
    0x80050000 8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x30#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.builderIndex
  else if r = 12#5 then addr wArgs.config
  else if r = 13#5 then addr wArgs.result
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
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + CONFIG_SIZE) ||
     (0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change ((insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal))
    0x80030000 8)
    0x80040000 CONFIG_SIZE)
    0x80050000 8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x30#8)[p.toNat]? = some (wRefMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  change (if wArgs.state + buildersOffset .minimal + 1 == p.toNat then some 0x30#8
    else (insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
      (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
      (0x80001000 + presetTextBytes .minimal) 2)
      0x80020000 (beaconStateMinBytes .minimal))
      0x80030000 8)
      0x80040000 CONFIG_SIZE)
      0x80050000 8).get? p.toNat) = some (wRefMem p)
  by_cases hbyte : p.toNat = wArgs.state + buildersOffset .minimal + 1
  · dsimp only [wRefMem]
    simp [hbyte]
  · have hbeqF : (wArgs.state + buildersOffset .minimal + 1 == p.toNat) = false :=
      beq_false_of_ne (Ne.symm hbyte)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
    simp only [insertZeros_get, insertCode_get]
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
    have hsz1 : presetTextBytes .minimal = 94 := by decide
    have hsz2 : fetchTextBytes .minimal = 96 := by decide
    have hmin : beaconStateMinBytes .minimal = 0x2988 := by decide
    have hcs : CONFIG_SIZE = 1928 := by decide
    dsimp only [wRefMem]
    rcases hp with (((hCode | hS) | hIdx) | hCfg) | hRes
    · by_cases hlt : p.toNat < 0x80001000 + presetTextBytes .minimal
      · have hnot : ¬(0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8) ∧
            ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + CONFIG_SIZE) ∧
            ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ∧
            ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) ∧
            ¬(0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal + 2) := by
          rw [hsz1, hmin, hcs] at *; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        simp [hnot, hCode.1, hlt, hbyte]
      · have htail : 0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2 := by
          rw [hsz1]; rw [hsz2] at hCode; omega
        have hnot : ¬(0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8) ∧
            ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + CONFIG_SIZE) ∧
            ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ∧
            ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
          rw [hsz2] at hCode; rw [hmin, hcs]; exact ⟨by omega, by omega, by omega, by omega⟩
        simp [hnot, htail, hlt, hCode.1, hbyte]
    · rw [hsz1, hmin, hcs] at *
      simp [show ¬(0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8) by omega,
        show ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 1928) by omega,
        show ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) by omega,
        hS.1, hS.2, hbyte, show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 94) by omega]
    · rw [hsz1, hmin, hcs] at *
      simp [show ¬(0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8) by omega,
        show ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 1928) by omega,
        hIdx.1, hIdx.2, hbyte, show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 94) by omega]
    · rw [hsz1, hmin, hcs] at *
      simp [show ¬(0x80050000 ≤ p.toNat ∧ p.toNat < 0x80050000 + 8) by omega,
        hCfg.1, hCfg.2, hbyte, show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 94) by omega]
    · rw [hsz1, hmin, hcs] at *
      simp [hRes.1, hRes.2, hbyte, show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 94) by omega]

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
    rcases hq with ⟨_, (((hq | hq) | hq) | hq) | hq⟩
    · have hsz : fetchTextBytes .minimal = 96 := by decide
      rw [hsz] at hq; exact ⟨by omega, by omega⟩
    · have hmin : beaconStateMinBytes .minimal = 0x2988 := by decide
      rw [hmin] at hq; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · have hcs : CONFIG_SIZE = 1928 := by decide
      rw [hcs] at hq; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hsz : presetTextBytes .minimal = 94 := by decide
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + presetTextBytes .minimal :=
      ⟨by omega, by omega⟩
    have hnot : 0x80001000 + i ≠ wArgs.state + buildersOffset .minimal + 1 := by
      dsimp only [wArgs, buildersOffset]; rw [hsz] at hi; omega
    simp only [hBaseN, hRange, hnot, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hq.1, hq.2⟩)))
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
        have hsz : presetTextBytes .minimal = 94 := by decide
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
        have hsz : presetTextBytes .minimal = 94 := by decide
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
    refine ⟨by simp [wArgs],
      by unfold Fits; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset],
      by rw [hpart_eq], by rw [hpart_eq]; decide,
      by rw [hpart_eq, hcnt_eq]; unfold Fits; simp [wArgs],
      by simp [wArgs], by unfold Fits; simp [wArgs],
      by simp [wArgs], by unfold Fits CONFIG_SIZE; simp [wArgs],
      by simp [wArgs], by unfold Fits; simp [wArgs],
      by unfold Apart; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset],
      by rw [hpart_eq, hcnt_eq]; unfold Apart; simp [wArgs],
      by unfold Apart; simp [wArgs],
      by unfold Apart CONFIG_SIZE; simp [wArgs],
      by unfold Apart; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset],
      by unfold Apart CONFIG_SIZE; simp [wArgs, beaconStateMinBytes, buildersCountOffset, buildersOffset],
      by rw [hpart_eq, hcnt_eq]; unfold Apart; simp [wArgs],
      by rw [hpart_eq, hcnt_eq]; unfold Apart CONFIG_SIZE; simp [wArgs]⟩
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, InitiateBuilderExit.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, InitiateBuilderExit.argsList, wArgs]
  · intro x hx
    simp only [argsList, InitiateBuilderExit.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.result 8 p ∨
      (builderIndexVal wRefMem wArgs < buildersCount wRefMem wArgs ∧
        Within (builderAddr wRefMem wArgs (builderIndexVal wRefMem wArgs) + builderWithdrawableEpochOffset) 8 p) at hp
    rcases hp with hp | ⟨hlt, _⟩
    · unfold Within at hp; simp only [wArgs] at hp
      unfold Contract.image Within at hImg
      have hwb : wBase.toNat = 0x80001000 := by decide
      have hsz : fetchTextBytes .minimal = 96 := by decide
      simp only [wEnv] at hImg
      rw [hwb, hsz] at hImg
      omega
    · rw [hcnt_eq] at hlt; omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes wArgs.preset) p ∨
      Within (wArgs.state + buildersPartOffset wRefMem wArgs) (builderMemBytes * buildersCount wRefMem wArgs) p ∨
      Within wArgs.builderIndex 8 p ∨
      Within wArgs.config CONFIG_SIZE p at hp
    rcases hp with hp | hp | hp | hp
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
    · rw [hcnt_eq] at hp; unfold Within at hp; omega
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inl (Or.inr hp))
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inr hp)
  · intro p hp
    change Within wArgs.result 8 p ∨
      (builderIndexVal wRefMem wArgs < buildersCount wRefMem wArgs ∧
        Within (builderAddr wRefMem wArgs (builderIndexVal wRefMem wArgs) + builderWithdrawableEpochOffset) 8 p) at hp
    rcases hp with hp | ⟨hlt, _⟩
    · unfold Within at hp; simp only [wArgs] at hp
      refine ⟨?_, ?_⟩
      · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr hp
      · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
        exact hp
    · rw [hcnt_eq] at hlt; omega

end Witness

end Lantern.RISCV64.lantern_initiate_builder_exit

end
