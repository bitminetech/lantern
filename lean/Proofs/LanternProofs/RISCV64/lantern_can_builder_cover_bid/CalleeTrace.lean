import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_pending_balance_to_withdraw_for_builderImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.Equal

/-!
# RISC-V Formal Verification of `lantern_get_pending_balance_to_withdraw_for_builder`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec` (backed by
`EthLib.Consensus.Builders.getPendingBalanceToWithdrawForBuilder`)
across `.mainnet` and `.minimal` presets (`gloas` fork) on RISC-V (`linux` and `macos`).
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.CalleeTrace

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder
open Lantern.Reference
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec
abbrev argsList := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.argsList

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 122
  | .minimal => 114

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
      if i = 0x22 then 0x85 else if i = 0x23 then 0xc3
      else if i = 0x28 then 0x63 else if i = 0x29 then 0x99 else if i = 0x2a then 0xb2 else if i = 0x2b then 0x00
      else if i = 0x34 then 0x63 else if i = 0x35 then 0x61 else if i = 0x36 then 0xd3 else if i = 0x37 then 0x04
      else if i = 0x40 then 0xcd else if i = 0x41 then 0xb7
      else if i = 0x56 then 0x63 else if i = 0x57 then 0x99 else if i = 0x58 then 0xb2 else if i = 0x59 then 0x00
      else if i = 0x62 then 0x63 else if i = 0x63 then 0x6a else if i = 0x64 then 0xd3 else if i = 0x65 then 0x00
      else if i = 0x6e then 0xf5 else if i = 0x6f then 0xf3
      else raw
    | .minimal =>
      if i = 0x1e then 0x85 else if i = 0x1f then 0xc3
      else if i = 0x24 then 0x63 else if i = 0x25 then 0x99 else if i = 0x26 then 0xb2 else if i = 0x27 then 0x00
      else if i = 0x30 then 0x63 else if i = 0x31 then 0x6f else if i = 0x32 then 0xd3 else if i = 0x33 then 0x02
      else if i = 0x3c then 0xcd else if i = 0x3d then 0xb7
      else if i = 0x4e then 0x63 else if i = 0x4f then 0x99 else if i = 0x50 then 0xb2 else if i = 0x51 then 0x00
      else if i = 0x5a then 0x63 else if i = 0x5b then 0x6a else if i = 0x5c then 0xd3 else if i = 0x5d then 0x00
      else if i = 0x66 then 0xf5 else if i = 0x67 then 0xf3
      else raw
  BitVec.ofNat 8 patched.toNat

set_option maxRecDepth 20000 in
private theorem relocs_check :
    relocations0 = [
      ⟨0x22, ".local+0x42", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x28, ".local+0x3a", "R_RISCV_BRANCH"⟩,
      ⟨0x34, ".local+0x76", "R_RISCV_BRANCH"⟩,
      ⟨0x40, ".local+0x22", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x56, ".local+0x68", "R_RISCV_BRANCH"⟩,
      ⟨0x62, ".local+0x76", "R_RISCV_BRANCH"⟩,
      ⟨0x6e, ".local+0x52", "R_RISCV_RVC_JUMP"⟩
    ] ∧
    relocations1 = [
      ⟨0x1e, ".local+0x3e", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x24, ".local+0x36", "R_RISCV_BRANCH"⟩,
      ⟨0x30, ".local+0x6e", "R_RISCV_BRANCH"⟩,
      ⟨0x3c, ".local+0x1e", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x4e, ".local+0x60", "R_RISCV_BRANCH"⟩,
      ⟨0x5a, ".local+0x6e", "R_RISCV_BRANCH"⟩,
      ⟨0x66, ".local+0x4a", "R_RISCV_RVC_JUMP"⟩
    ] ∧
    bytes0.size = 122 ∧ bytes1.size = 114 :=
  ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private def loop1Off : Preset → Nat
  | .mainnet => 0x22
  | .minimal => 0x1e

private def midOff (p : Preset) : Nat := loop1Off p + 0x20

private def loop2Off : Preset → Nat
  | .mainnet => 0x52
  | .minimal => 0x4a

private def tailOkOff (p : Preset) : Nat := loop2Off p + 0x1e
private def tailOvOff (p : Preset) : Nat := loop2Off p + 0x24

/-! ### Exact Byte Checks -/
section ExactByteChecks
set_option maxRecDepth 20000

-- Shared prefix (0x00, 0x02)
private theorem ch_00 (p : Preset) : lHalf p 0x00 = 0x618c#16 := by cases p <;> decide
private theorem ch_02 (p : Preset) : lHalf p 0x02 = 0x4681#16 := by cases p <;> decide

-- Mainnet prefix (0x04..0x20)
private theorem mw_04 : lWord .mainnet 0x04 = 0x0029d8b7#32 := by decide
private theorem mw_08 : lWord .mainnet 0x08 = 0x71888893#32 := by decide
private theorem mh_0c : lHalf .mainnet 0x0c = 0x98aa#16     := by decide
private theorem mw_0e : lWord .mainnet 0x0e = 0x0008b783#32 := by decide
private theorem mw_12 : lWord .mainnet 0x12 = 0x0029d8b7#32 := by decide
private theorem mw_16 : lWord .mainnet 0x16 = 0x71088893#32 := by decide
private theorem mh_1a : lHalf .mainnet 0x1a = 0x98aa#16     := by decide
private theorem mw_1c : lWord .mainnet 0x1c = 0x0008b703#32 := by decide
private theorem mh_20 : lHalf .mainnet 0x20 = 0x972a#16     := by decide

-- Minimal prefix (0x04..0x1c)
private theorem nh_04 : lHalf .minimal 0x04 = 0x688d#16     := by decide
private theorem nw_06 : lWord .minimal 0x06 = 0xd2088893#32 := by decide
private theorem nh_0a : lHalf .minimal 0x0a = 0x98aa#16     := by decide
private theorem nw_0c : lWord .minimal 0x0c = 0x0008b783#32 := by decide
private theorem nh_10 : lHalf .minimal 0x10 = 0x688d#16     := by decide
private theorem nw_12 : lWord .minimal 0x12 = 0xd1888893#32 := by decide
private theorem nh_16 : lHalf .minimal 0x16 = 0x98aa#16     := by decide
private theorem nw_18 : lWord .minimal 0x18 = 0x0008b703#32 := by decide
private theorem nh_1c : lHalf .minimal 0x1c = 0x972a#16     := by decide

-- Loop 1 (from `loop1Off p`)
private theorem ch_l1_00 (p : Preset) : lHalf p (loop1Off p)        = 0xc385#16     := by cases p <;> decide
private theorem cw_l1_02 (p : Preset) : lWord p (loop1Off p + 0x02) = 0x02073283#32 := by cases p <;> decide
private theorem cw_l1_06 (p : Preset) : lWord p (loop1Off p + 0x06) = 0x00b29963#32 := by cases p <;> decide
private theorem cw_l1_0a (p : Preset) : lWord p (loop1Off p + 0x0a) = 0x01873283#32 := by cases p <;> decide
private theorem cw_l1_0e (p : Preset) : lWord p (loop1Off p + 0x0e) = 0x00568333#32 := by cases p <;> decide
private theorem mw_l1_12 : lWord .mainnet (loop1Off .mainnet + 0x12) = 0x04d36163#32 := by decide
private theorem nw_l1_12 : lWord .minimal (loop1Off .minimal + 0x12) = 0x02d36f63#32 := by decide
private theorem ch_l1_16 (p : Preset) : lHalf p (loop1Off p + 0x16) = 0x869a#16     := by cases p <;> decide
private theorem cw_l1_18 (p : Preset) : lWord p (loop1Off p + 0x18) = 0x02870713#32 := by cases p <;> decide
private theorem ch_l1_1c (p : Preset) : lHalf p (loop1Off p + 0x1c) = 0x17fd#16     := by cases p <;> decide
private theorem ch_l1_1e (p : Preset) : lHalf p (loop1Off p + 0x1e) = 0xb7cd#16     := by cases p <;> decide

-- Mid section (from `midOff p`)
private theorem mw_mid0 : lWord .mainnet (midOff .mainnet)        = 0x0029d8b7#32 := by decide
private theorem mw_mid1 : lWord .mainnet (midOff .mainnet + 0x04) = 0x91088893#32 := by decide
private theorem mw_mid2 : lWord .mainnet (midOff .mainnet + 0x08) = 0x01150733#32 := by decide
private theorem mw_mid3 : lWord .mainnet (midOff .mainnet + 0x0c) = 0x04000793#32 := by decide

private theorem nh_mid0 : lHalf .minimal (midOff .minimal)        = 0x688d#16     := by decide
private theorem nw_mid1 : lWord .minimal (midOff .minimal + 0x02) = 0x99888893#32 := by decide
private theorem nw_mid2 : lWord .minimal (midOff .minimal + 0x06) = 0x01150733#32 := by decide
private theorem nh_mid3 : lHalf .minimal (midOff .minimal + 0x0a) = 0x47c1#16     := by decide

-- Loop 2 (from `loop2Off p`)
private theorem cw_l2_00 (p : Preset) : lWord p (loop2Off p)        = 0x02873283#32 := by cases p <;> decide
private theorem cw_l2_04 (p : Preset) : lWord p (loop2Off p + 0x04) = 0x00b29963#32 := by cases p <;> decide
private theorem cw_l2_08 (p : Preset) : lWord p (loop2Off p + 0x08) = 0x02073283#32 := by cases p <;> decide
private theorem cw_l2_0c (p : Preset) : lWord p (loop2Off p + 0x0c) = 0x00568333#32 := by cases p <;> decide
private theorem cw_l2_10 (p : Preset) : lWord p (loop2Off p + 0x10) = 0x00d36a63#32 := by cases p <;> decide
private theorem ch_l2_14 (p : Preset) : lHalf p (loop2Off p + 0x14) = 0x869a#16     := by cases p <;> decide
private theorem cw_l2_16 (p : Preset) : lWord p (loop2Off p + 0x16) = 0x03870713#32 := by cases p <;> decide
private theorem ch_l2_1a (p : Preset) : lHalf p (loop2Off p + 0x1a) = 0x17fd#16     := by cases p <;> decide
private theorem ch_l2_1c (p : Preset) : lHalf p (loop2Off p + 0x1c) = 0xf3f5#16     := by cases p <;> decide

-- Tail OK & Tail OV
private theorem ch_tok0 (p : Preset) : lHalf p (tailOkOff p)     = 0xe214#16 := by cases p <;> decide
private theorem ch_tok2 (p : Preset) : lHalf p (tailOkOff p + 2) = 0x4501#16 := by cases p <;> decide
private theorem ch_tok4 (p : Preset) : lHalf p (tailOkOff p + 4) = 0x8082#16 := by cases p <;> decide
private theorem ch_tov0 (p : Preset) : lHalf p (tailOvOff p)     = 0x4511#16 := by cases p <;> decide
private theorem ch_tov2 (p : Preset) : lHalf p (tailOvOff p + 2) = 0x8082#16 := by cases p <;> decide

-- `isRVC` checks for 32-bit instructions
private theorem nrvc_m04 : isRVC (lHalf .mainnet 0x04) = false := by decide
private theorem nrvc_m08 : isRVC (lHalf .mainnet 0x08) = false := by decide
private theorem nrvc_m0e : isRVC (lHalf .mainnet 0x0e) = false := by decide
private theorem nrvc_m12 : isRVC (lHalf .mainnet 0x12) = false := by decide
private theorem nrvc_m16 : isRVC (lHalf .mainnet 0x16) = false := by decide
private theorem nrvc_m1c : isRVC (lHalf .mainnet 0x1c) = false := by decide
private theorem nrvc_n06 : isRVC (lHalf .minimal 0x06) = false := by decide
private theorem nrvc_n0c : isRVC (lHalf .minimal 0x0c) = false := by decide
private theorem nrvc_n12 : isRVC (lHalf .minimal 0x12) = false := by decide
private theorem nrvc_n18 : isRVC (lHalf .minimal 0x18) = false := by decide

private theorem nrvc_l1_02 (p : Preset) : isRVC (lHalf p (loop1Off p + 0x02)) = false := by cases p <;> decide
private theorem nrvc_l1_06 (p : Preset) : isRVC (lHalf p (loop1Off p + 0x06)) = false := by cases p <;> decide
private theorem nrvc_l1_0a (p : Preset) : isRVC (lHalf p (loop1Off p + 0x0a)) = false := by cases p <;> decide
private theorem nrvc_l1_0e (p : Preset) : isRVC (lHalf p (loop1Off p + 0x0e)) = false := by cases p <;> decide
private theorem nrvc_l1_12 (p : Preset) : isRVC (lHalf p (loop1Off p + 0x12)) = false := by cases p <;> decide
private theorem nrvc_l1_18 (p : Preset) : isRVC (lHalf p (loop1Off p + 0x18)) = false := by cases p <;> decide

private theorem nrvc_mid_m0 : isRVC (lHalf .mainnet (midOff .mainnet))        = false := by decide
private theorem nrvc_mid_m1 : isRVC (lHalf .mainnet (midOff .mainnet + 0x04)) = false := by decide
private theorem nrvc_mid_m2 : isRVC (lHalf .mainnet (midOff .mainnet + 0x08)) = false := by decide
private theorem nrvc_mid_m3 : isRVC (lHalf .mainnet (midOff .mainnet + 0x0c)) = false := by decide
private theorem nrvc_mid_n1 : isRVC (lHalf .minimal (midOff .minimal + 0x02)) = false := by decide
private theorem nrvc_mid_n2 : isRVC (lHalf .minimal (midOff .minimal + 0x06)) = false := by decide

private theorem nrvc_l2_00 (p : Preset) : isRVC (lHalf p (loop2Off p))        = false := by cases p <;> decide
private theorem nrvc_l2_04 (p : Preset) : isRVC (lHalf p (loop2Off p + 0x04)) = false := by cases p <;> decide
private theorem nrvc_l2_08 (p : Preset) : isRVC (lHalf p (loop2Off p + 0x08)) = false := by cases p <;> decide
private theorem nrvc_l2_0c (p : Preset) : isRVC (lHalf p (loop2Off p + 0x0c)) = false := by cases p <;> decide
private theorem nrvc_l2_10 (p : Preset) : isRVC (lHalf p (loop2Off p + 0x10)) = false := by cases p <;> decide
private theorem nrvc_l2_16 (p : Preset) : isRVC (lHalf p (loop2Off p + 0x16)) = false := by cases p <;> decide

end ExactByteChecks

/-! ## Decoded Instructions -/

private abbrev iCldA1      : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3))
private abbrev iCli13_0    : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 13#5))
private abbrev iLui17_29d  : instruction := .Make_instruction_U (.UTYPE (0x29d#20, .Regidx 17#5, .LUI))
private abbrev iClui17_3   : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iAddi17 (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17_10  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd15_17    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))
private abbrev iLd14_17    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev iCadd14_10  : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))

private abbrev iCbeqz15    : instruction := .Make_instruction_C (.C_BEQZ (0x10#8, .Cregidx 7#3))
private abbrev iLd5_14_32  : instruction := .Make_instruction_L (.LOAD (0x20#12, .Regidx 14#5, .Regidx 5#5, false, 8))
private abbrev iBne5_11    : instruction := .Make_instruction_B (.BTYPE (0x12#13, .Regidx 11#5, .Regidx 5#5, .BNE))
private abbrev iLd5_14_24  : instruction := .Make_instruction_L (.LOAD (0x18#12, .Regidx 14#5, .Regidx 5#5, false, 8))
private abbrev iAdd6_13_5  : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 13#5, .Regidx 6#5, .ADD))
private abbrev iBltuOv1 (imm13 : BitVec 13) : instruction :=
  .Make_instruction_B (.BTYPE (imm13, .Regidx 13#5, .Regidx 6#5, .BLTU))
private abbrev iCmv13_6    : instruction := .Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 6#5))
private abbrev iAddi14_40  : instruction := .Make_instruction_I (.ITYPE (0x28#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
private abbrev iCaddi15_m1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev iCjLoop1    : instruction := .Make_instruction_C (.C_J (0x7f1#11))

private abbrev iAdd14_10_17 : instruction := .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 10#5, .Regidx 14#5, .ADD))
private abbrev iAddi15_64  : instruction := .Make_instruction_I (.ITYPE (0x40#12, .Regidx 0#5, .Regidx 15#5, .ADDI))
private abbrev iCli15_16   : instruction := .Make_instruction_C (.C_LI (0x10#6, .Regidx 15#5))

private abbrev iLd5_14_40  : instruction := .Make_instruction_L (.LOAD (0x28#12, .Regidx 14#5, .Regidx 5#5, false, 8))
private abbrev iBltuOv2    : instruction := .Make_instruction_B (.BTYPE (0x14#13, .Regidx 13#5, .Regidx 6#5, .BLTU))
private abbrev iAddi14_56  : instruction := .Make_instruction_I (.ITYPE (0x38#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
private abbrev iCbnez15    : instruction := .Make_instruction_C (.C_BNEZ (0xf2#8, .Cregidx 7#3))

private abbrev iCsd13_12   : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3))
private abbrev iCli10_0    : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iCli10_4    : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iRet        : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Sail Decode Proofs -/

private theorem dec_cldA1 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x618c#16).run m = .ok iCldA1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldA1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli13_0 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4681#16).run m = .ok iCli13_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli13_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui17_29d (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029d8b7#32).run m = .ok iLui17_29d m := by
  unfold ext_decode encdec_backwards iLui17_29d
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui17_3 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok iClui17_3 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui17_3
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_718 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x71888893#32).run m = .ok (iAddi17 0x718#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_710 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x71088893#32).run m = .ok (iAddi17 0x710#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_d20 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xd2088893#32).run m = .ok (iAddi17 0xd20#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_d18 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xd1888893#32).run m = .ok (iAddi17 0xd18#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_910 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x91088893#32).run m = .ok (iAddi17 0x910#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_998 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x99888893#32).run m = .ok (iAddi17 0x998#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd17_10 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd17_10 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd17_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd14_10 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x972a#16).run m = .ok iCadd14_10 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd14_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld15_17 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b783#32).run m = .ok iLd15_17 m := by
  unfold ext_decode encdec_backwards iLd15_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld14_17 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok iLd14_17 m := by
  unfold ext_decode encdec_backwards iLd14_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cbeqz15 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc385#16).run m = .ok iCbeqz15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCbeqz15
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld5_14_32 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02073283#32).run m = .ok iLd5_14_32 m := by
  unfold ext_decode encdec_backwards iLd5_14_32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne5_11 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00b29963#32).run m = .ok iBne5_11 m := by
  unfold ext_decode encdec_backwards iBne5_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld5_14_24 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01873283#32).run m = .ok iLd5_14_24 m := by
  unfold ext_decode encdec_backwards iLd5_14_24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add6_13_5 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00568333#32).run m = .ok iAdd6_13_5 m := by
  unfold ext_decode encdec_backwards iAdd6_13_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_ov1_m (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04d36163#32).run m = .ok (iBltuOv1 0x42#13) m := by
  unfold ext_decode encdec_backwards iBltuOv1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_ov1_n (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d36f63#32).run m = .ok (iBltuOv1 0x3e#13) m := by
  unfold ext_decode encdec_backwards iBltuOv1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmv13_6 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x869a#16).run m = .ok iCmv13_6 m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv13_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi14_40 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02870713#32).run m = .ok iAddi14_40 m := by
  unfold ext_decode encdec_backwards iAddi14_40
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi15_m1 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok iCaddi15_m1 m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi15_m1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj_loop1 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7cd#16).run m = .ok iCjLoop1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCjLoop1
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add14_10_17 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01150733#32).run m = .ok iAdd14_10_17 m := by
  unfold ext_decode encdec_backwards iAdd14_10_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi15_64 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04000793#32).run m = .ok iAddi15_64 m := by
  unfold ext_decode encdec_backwards iAddi15_64
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli15_16 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x47c1#16).run m = .ok iCli15_16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli15_16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld5_14_40 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02873283#32).run m = .ok iLd5_14_40 m := by
  unfold ext_decode encdec_backwards iLd5_14_40
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_ov2 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d36a63#32).run m = .ok iBltuOv2 m := by
  unfold ext_decode encdec_backwards iBltuOv2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi14_56 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03870713#32).run m = .ok iAddi14_56 m := by
  unfold ext_decode encdec_backwards iAddi14_56
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cbnez15 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf3f5#16).run m = .ok iCbnez15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCbnez15
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csd13_12 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe214#16).run m = .ok iCsd13_12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsd13_12
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli10_0 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli10_4 (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok iCli10_4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : Lantern.Models.RISCV64.SailMachine) (b : ScalarBoard m) :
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
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      [{ write := false, address := s.reg 11#5, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | .Make_instruction_C (.C_SDSP (imm, .Regidx _)) =>
      [{ write := true, address := s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (imm, .Regidx _)) =>
      [{ write := false, address := s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (imm12, .Regidx _, .Regidx rs1, 8)) =>
      [{ write := true, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx rs1, .Regidx rd)) =>
      { cpuPut s rd (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg rs1 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_C (.C_ADDI16SP nzimm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (nzimm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_S (.STORE (imm12, .Regidx rs2, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm12.signExtend 64) (s.reg rs2) }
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
  | .Make_instruction_C (.C_BEQZ (0x10#8, .Cregidx 7#3)) =>
      { s with pc := if s.reg 15#5 = 0#64 then s.pc + 0x20#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx 11#5, .Regidx 5#5, .BNE)) =>
      { s with pc := if s.reg 5#5 ≠ s.reg 11#5 then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs1).toNat < (s.reg rs2).toNat then 1#64 else 0#64)
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg rs2).toNat) % 2 ^ 64))
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J (0x7f1#11)) =>
      { s with pc := s.pc + (-0x1e#64 : Addr) }
  | .Make_instruction_C (.C_BNEZ (imm8, .Cregidx cr)) =>
      { s with pc := if s.reg (8#5 + cr.zeroExtend 5) ≠ 0#64
          then s.pc + (imm8 +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cldA1 (s : CPU) :
    cpuStep s iCldA1 = cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_lui17 (s : CPU) :
    cpuStep s iLui17_29d = cpuPut (cpuAdvance s 4) 17#5 0x29d000#64 := rfl
private theorem cpuStep_clui17 (s : CPU) :
    cpuStep s iClui17_3 = cpuPut (cpuAdvance s 2) 17#5 0x3000#64 := rfl
private theorem cpuStep_addi (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64) := rfl
private theorem cpuStep_cadd (rsd rs2 : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2) := rfl
private theorem cpuStep_ld (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) := rfl
private theorem cpuStep_cli (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_LI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64) := rfl
private theorem cpuStep_cbeqz15 (s : CPU) :
    cpuStep s iCbeqz15 =
      { s with pc := if s.reg 15#5 = 0#64 then s.pc + 0x20#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_bne5_11 (s : CPU) :
    cpuStep s iBne5_11 =
      { s with pc := if s.reg 5#5 ≠ s.reg 11#5 then s.pc + 0x12#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_add (rs2 rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2) := rfl
private theorem cpuStep_bltuOv1 (imm13 : BitVec 13) (s : CPU) :
    cpuStep s (iBltuOv1 imm13) =
      { s with pc := if (s.reg 6#5).toNat < (s.reg 13#5).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cmv13_6 (s : CPU) :
    cpuStep s iCmv13_6 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 6#5) := rfl
private theorem cpuStep_caddi (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64) := rfl
private theorem cpuStep_cjLoop1 (s : CPU) :
    cpuStep s iCjLoop1 = { s with pc := s.pc + (-0x1e#64 : Addr) } := rfl
private theorem cpuStep_cbnez15 (s : CPU) :
    cpuStep s iCbnez15 =
      { s with pc := if s.reg 15#5 ≠ 0#64 then s.pc + (-0x1c#64 : Addr) else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_csd13_12 (s : CPU) :
    cpuStep s iCsd13_12 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) } := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

private theorem dataAccessesAt_ld (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    dataAccessesAt s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }] := rfl

private theorem cpuStep_cbeqz15_reg (s : CPU) (r : Reg) :
    (cpuStep s iCbeqz15).reg r = s.reg r := by
  rw [cpuStep_cbeqz15]; dsimp only [CPU.reg]
private theorem cpuStep_bne5_11_reg (s : CPU) (r : Reg) :
    (cpuStep s iBne5_11).reg r = s.reg r := by
  rw [cpuStep_bne5_11]; dsimp only [CPU.reg]
private theorem cpuStep_bltuOv1_reg (imm13 : BitVec 13) (s : CPU) (r : Reg) :
    (cpuStep s (iBltuOv1 imm13)).reg r = s.reg r := by
  rw [cpuStep_bltuOv1]; dsimp only [CPU.reg]
private theorem cpuStep_cjLoop1_reg (s : CPU) (r : Reg) :
    (cpuStep s iCjLoop1).reg r = s.reg r := by
  rw [cpuStep_cjLoop1]; dsimp only [CPU.reg]
private theorem cpuStep_cbnez15_reg (s : CPU) (r : Reg) :
    (cpuStep s iCbnez15).reg r = s.reg r := by
  rw [cpuStep_cbnez15]; dsimp only [CPU.reg]

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def isRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def isCall (i : instruction) : Bool :=
  match i with
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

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

theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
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
      unfold isRet at hRet₁; split at hRet₁ <;> cases hRet₁; simp [isCall] at hCall₂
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
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂; exact ⟨rfl, rfl, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      unfold isRet at hRet₁; split at hRet₁ <;> cases hRet₁; simp [isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      unfold isRet at hRet₂; split at hRet₂ <;> cases hRet₂; simp [isCall] at hCall₁
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      unfold isRet at hRet₂; split at hRet₂ <;> cases hRet₂; simp [isCall] at hCall₁
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂; exact ⟨rfl, rfl, rfl⟩
    | step hNC₂ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNC₂; cases hNC₂
  | step hNC₁ hNR₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₂] at hNR₁; cases hNR₁
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₂] at hNR₁; cases hNR₁
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₂] at hNC₁; cases hNC₁
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂; exact ⟨rfl, rfl, rfl⟩

inductive CalleeWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      ScalarBoard m' →
      Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.cpuStep s i = cpuStep s i →
      CalleeWalk canRead m s m' s' [mkEvent s i]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = false →
      isRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      CalleeWalk canRead m1 s1 m' s' evs →
      Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.cpuStep s i = cpuStep s i →
      CalleeWalk canRead m s m' s' (mkEvent s i :: evs)

private theorem cw_last {canRead : Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU} {i : instruction}
    (_hret0 : instRet i = true)
    (hstep : stepScalar.run m = .ok (some i) m')
    (hs : s' = cpuStep s i)
    (hag : StateAgrees canRead m' s') (hb : ScalarBoard m')
    (hret : isRet i = true := by rfl)
    (htgt : targetAt s i = none := by rfl)
    (hcpu : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.cpuStep s i = cpuStep s i := by rfl) :
    CalleeWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩] := by
  have hmk : mkEvent s i = ⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ := by
    simp [mkEvent, htgt]
  rw [← hmk]
  exact CalleeWalk.last hret hstep hs hag hb hcpu

private theorem cw_step {canRead : Addr → Nat → Bool} {m m1 m' : SailMachine} {s s1 s' : CPU}
    {i : instruction} {evs : List Event}
    (_hnret0 : instRet i = false)
    (hstep : stepScalar.run m = .ok (some i) m1)
    (hs : s1 = cpuStep s i)
    (hag : StateAgrees canRead m1 s1)
    (rest : CalleeWalk canRead m1 s1 m' s' evs)
    (hnc : isCall i = false := by rfl)
    (hnret : isRet i = false := by rfl)
    (htgt : targetAt s i = none := by rfl)
    (hcpu : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.cpuStep s i = cpuStep s i := by rfl) :
    CalleeWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs) := by
  have hmk : mkEvent s i = ⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ := by
    simp [mkEvent, htgt]
  rw [← hmk]
  exact CalleeWalk.step hnc hnret hstep hs hag rest hcpu

theorem CalleeWalk.toSailDWalk {canRead : Addr → Nat → Bool} :
    ∀ {m fm : SailMachine} {s fs : CPU} {evs : List Event},
      CalleeWalk canRead m s fm fs evs →
      ∀ pm ps evsTail, SailDWalk canRead 0 fm fs pm ps evsTail →
        SailDWalk canRead 1 m s pm ps (evs ++ evsTail)
  | _, _, _, _, _, .last hret hstep hs hag _ _, _pm, _ps, _evsTail, hTail =>
    .ret hret hstep hs hag hTail
  | _, _, _, _, _, .step hnc hnr hstep hs hag rest _, pm, ps, evsTail, hTail =>
    .step hnc hnr hstep hs hag (rest.toSailDWalk pm ps evsTail hTail)

theorem CalleeWalk.finalState {canRead : Addr → Nat → Bool}
    {m fm : SailMachine} {s fs : CPU} {evs : List Event}
    (walk : CalleeWalk canRead m s fm fs evs) : ScalarBoard fm ∧ StateAgrees canRead fm fs := by
  induction walk with
  | last _ _ _ ha hb _ => exact ⟨hb, ha⟩
  | step _ _ _ _ _ _ _ ih => exact ih

theorem dwalk_final_eq_of_generic {canRead : Addr → Nat → Bool}
    {m m1 m2 : SailMachine} {s s1 s2 : CPU} {evs1 evs2 : List Event}
    (wg : Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.SailWalk canRead m s m1 s1 evs1)
    (wc : CalleeWalk canRead m s m2 s2 evs2) :
    m1 = m2 ∧ s1 = s2 := by
  induction wg generalizing m2 s2 evs2 with
  | last hret1 hstep1 hs1 _ =>
    cases wc with
    | last _ hstep2 hs2 _ _ hcpu =>
      rw [hstep1] at hstep2
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hstep2).1
      obtain rfl := (EStateM.Result.ok.inj hstep2).2
      exact ⟨rfl, hs1.trans (hcpu.trans hs2.symm)⟩
    | step _ hnr2 hstep2 _ _ _ _ =>
      rw [hstep1] at hstep2
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hstep2).1
      have h1 : isRet _ = true := hret1
      rw [h1] at hnr2; cases hnr2
  | step hnr1 hstep1 hs1 _ _ ih =>
    cases wc with
    | last hret2 hstep2 _ _ _ =>
      rw [hstep1] at hstep2
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hstep2).1
      have h1 : isRet _ = false := hnr1
      rw [h1] at hret2; cases hret2
    | step _ _ hstep2 hs2 _ rest2 hcpu =>
      rw [hstep1] at hstep2
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hstep2).1
      obtain rfl := (EStateM.Result.ok.inj hstep2).2
      have hseq := hs1.trans (hcpu.trans hs2.symm)
      cases hseq
      exact ih rest2

def HasImage (e : Env) (v : Variant) : Prop :=
  v.fork = some .gloas ∧
  e.textBytes = fetchTextBytes v.preset ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced v.preset e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes v.preset) q → e.canRead q 1 = true) ∧
  e.execRun = CalleeWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  19 + 10 * partCount m a + 9 * paymentsCount a.preset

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
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧
    BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧
    BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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

private theorem signExtend_idem_le {w1 w2 w3 : Nat} (h12 : w1 ≤ w2) (_hpos : 0 < w1) (x : BitVec w1) :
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

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have ha : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    rw [ha]; exact h (j + 1) (by omega)

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, h0, h1]; rfl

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

private theorem fetch_map {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    (off size : Nat) (hoff : off + size ≤ fetchTextBytes p) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) size = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hno := hwin.noWrap
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pc_mod2_off {base : Addr} (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base n) {off : Nat} (hoff : off < n) (hev : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem state_off_fits (p : Preset) :
    builderPendingWithdrawalsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem state_cnt_fits (p : Preset) :
    builderPendingWithdrawalsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem payments_end_le (p : Preset) :
    builderPendingPaymentsOffset p + paymentMemBytes * paymentsCount p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub (base := a.state) (off := off) (j := j) (len := beaconStateMinBytes a.preset)
    hfit hoff hj

private theorem within_builder_idx (a : Args) (hfit : Fits a.builderIndex 8) (j : Nat) (hj : j < 8) :
    Within a.builderIndex 8 (addr a.builderIndex + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.builderIndex = a.builderIndex + 0 from (Nat.add_zero _).symm]
  exact addr_within_sub (base := a.builderIndex) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem fits_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx off : Nat} (hidx : idx < partCount m a) (hoff : off + 8 ≤ withdrawalMemBytes) :
    Fits (withdrawalAddr m a idx + off) 8 := by
  unfold Fits at hpart ⊢; unfold withdrawalAddr withdrawalMemBytes at *
  have hm : 40 * (idx + 1) ≤ 40 * partCount m a := Nat.mul_le_mul_left 40 hidx
  rw [Nat.mul_succ] at hm; omega

private theorem within_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx off : Nat} (hidx : idx < partCount m a) (hoff : off + 8 ≤ withdrawalMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
      (addr (withdrawalAddr m a idx + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hpart; unfold withdrawalAddr withdrawalMemBytes at *
  have hm : 40 * (idx + 1) ≤ 40 * partCount m a := Nat.mul_le_mul_left 40 hidx
  rw [Nat.mul_succ] at hm
  rw [show a.state + partOffset m a + 40 * idx + off =
    (a.state + partOffset m a) + (40 * idx + off) from by omega]
  exact addr_within_sub (base := a.state + partOffset m a) (off := 40 * idx + off) (j := j)
    (len := 40 * partCount m a) hpart (by omega) hj

private theorem fits_payment_field (a : Args) (hstate : Fits a.state (beaconStateMinBytes a.preset))
    {idx off : Nat} (hidx : idx < paymentsCount a.preset) (hoff : off + 8 ≤ paymentMemBytes) :
    Fits (paymentAddr a idx + off) 8 := by
  have hp := payments_end_le a.preset
  unfold Fits at hstate ⊢; unfold paymentAddr paymentMemBytes at *
  have hm : 56 * (idx + 1) ≤ 56 * paymentsCount a.preset := Nat.mul_le_mul_left 56 hidx
  rw [Nat.mul_succ] at hm; omega

private theorem within_payment_field (a : Args) (hstate : Fits a.state (beaconStateMinBytes a.preset))
    {idx off : Nat} (hidx : idx < paymentsCount a.preset) (hoff : off + 8 ≤ paymentMemBytes)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (paymentAddr a idx + off) + BitVec.ofNat 64 j) := by
  have hp := payments_end_le a.preset
  unfold Fits at hstate; unfold paymentAddr paymentMemBytes at *
  have hm : 56 * (idx + 1) ≤ 56 * paymentsCount a.preset := Nat.mul_le_mul_left 56 hidx
  rw [Nat.mul_succ] at hm
  rw [show a.state + builderPendingPaymentsOffset a.preset + 56 * idx + off =
    a.state + (builderPendingPaymentsOffset a.preset + 56 * idx + off) from by omega]
  exact addr_within_sub (base := a.state)
    (off := builderPendingPaymentsOffset a.preset + 56 * idx + off) (j := j)
    (len := beaconStateMinBytes a.preset) hstate (by omega) hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.out = a.out + 0 from (Nat.add_zero _).symm]
  exact addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Nat} (hfit : Fits a 8)
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hperm : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  unfold Fits at hfit
  have h0 := hram (addr a) (by simpa [BitVec.add_zero] using hperm 0 (by decide))
  have h7 := hram (addr a + 7#64) (hperm 7 (by decide))
  have hlt : a < 2 ^ 64 := by omega
  have ha0 : (addr a).toNat = a := by simp [addr, Lantern.Reference.addr, Nat.mod_eq_of_lt hlt]
  have ha7 : (addr a + 7#64).toNat = a + 7 := by
    rw [BitVec.toNat_add, ha0, show (7#64 : Addr).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at h0 h7 ⊢
  rw [ha0]; rw [ha0] at h0; rw [ha7] at h7
  omega

private theorem canReadSpan8_of {canRead : Addr → Nat → Bool} {a : Nat}
    (hperm : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead (addr a) 8 = true :=
  canReadSpan_of_all (addr a) 8 hperm

private theorem aligned8_of {a : Nat} (hal : a % 8 = 0) (hfit : Fits a 8) :
    (addr a).toNat % 8 = 0 := by
  unfold Fits at hfit
  simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), hal]

private theorem mod8_add_off {a off : Nat} (ha : a % 8 = 0) (hoff : off % 8 = 0) :
    (a + off) % 8 = 0 := by omega

private theorem read64Mem_eq_u64At (m : Lantern.Reference.Memory) {a : Nat} (hfit : Fits a 8) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) :=
  SailData.Mem.read64Mem_eq_ofNat_u64At m a hfit

private theorem fits_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) :
    Fits (a.state + off) 8 := by
  unfold Fits at hfit ⊢; omega

private theorem readLE_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a n : Nat)
    (h : ∀ j < n, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    Lantern.Reference.readLE m₁ a n = Lantern.Reference.readLE m₂ a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Lantern.Reference.readLE, Lantern.Reference.byteAt]
    have h0 : m₁ (addr a) = m₂ (addr a) := by simpa using h 0 (by omega)
    rw [h0, ih (a + 1) (fun j hj => by rw [Nat.add_assoc]; exact h (1 + j) (by omega))]

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_eq_of_agree m₁ m₂ a 8 h

private theorem u64At_eq_of_agree_within (m₁ m₂ : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8)
    (h : ∀ j < 8, m₁ (addr a + BitVec.ofNat 64 j) = m₂ (addr a + BitVec.ofNat 64 j)) :
    u64At m₁ a = u64At m₂ a := by
  apply u64At_eq_of_agree; intro j hj
  rw [← addr_add_nat a j (by unfold Fits at hfit; omega)]
  exact h j hj

private theorem bitvec_sub_one_eq (n : Nat) (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + (0x3f#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 n := by
  have hm1 : ((0x3f#6 : BitVec 6).signExtend 64).toNat = 2 ^ 64 - 1 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem bitvec_ofNat_lt_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat < (BitVec.ofNat 64 y).toNat ↔ x < y := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem add_carry_lt_iff (acc amt : Nat) (ha : acc < 2 ^ 64) (hm : amt < 2 ^ 64) :
    (BitVec.ofNat 64 acc + BitVec.ofNat 64 amt).toNat < acc ↔ 2 ^ 64 ≤ acc + amt := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm]
  by_cases h : acc + amt < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; constructor <;> omega
  · have hsub : (acc + amt) % 2 ^ 64 = acc + amt - 2 ^ 64 := by
      have : acc + amt < 2 * 2 ^ 64 := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; constructor <;> omega

private theorem add_ofNat_eq (acc amt : Nat) (h : acc + amt < 2 ^ 64) :
    BitVec.ofNat 64 acc + BitVec.ofNat 64 amt = BitVec.ofNat 64 (acc + amt) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : amt < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem codePlaced_store64Mem (p : Preset) (e : Env) (hpl : CodePlaced p e.base m)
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

/-! ## Single-Instruction Step Theorems -/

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
  have hle : presetTextBytes p + 2 ≤ fetchTextBytes p := by cases p <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; exact pc_mod2_off hpl.2.1 hpl.1 (by omega) hev
  · rw [hpc]; exact hpl.1.offset (k := off) (size := 2) (by omega)
  · intro _; rw [hpc]; exact hpl.1.offset (k := off) (size := 4) (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 2 (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 4 (by omega)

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; exact pc_mod2_off hpl.2.1 hpl.1 (by omega) hev
  · rw [hpc]; exact hpl.1.offset (k := off) (size := 4) (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 4 (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 2 (by omega)
  · intro _; rw [hpc]
    have ha : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]; exact fetch_map him hpl.1 (off + 2) 2 (by omega)

private theorem exec_UTYPE_LUI (m : Lantern.Models.RISCV64.SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem step_cldA1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x618c#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 11#5) 8)
    (hal : (s.reg 11#5).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 11#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldA1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldA1) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x618c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 11#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldA1).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have himm0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 11#5 (read64Mem s.mem (s.reg 11#5))) := by
    have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa [himm0] using hwin
    have hal' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa [himm0] using hal
    have hspan' : canReadSpan canRead (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
      simpa [himm0] using hspan
    have he := execute_LOAD8_RAM next s 11#5 11#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin' hal' hspan'
    simpa [exp, himm0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCldA1 exp 11#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x618c#16 hread2 (by decide) iCldA1 (dec_cldA1 m hboard) hret, hb', hag'⟩

private theorem step_lui17 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0029d8b7#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iLui17_29d) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui17_29d) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0029d8b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iLui17_29d).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x29d000#64) := by
    simpa [iLui17_29d] using exec_UTYPE_LUI next 0x29d#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iLui17_29d 17#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0029d8b7#32 hread4 hnrvc' iLui17_29d (dec_lui17_29d m hboard) hret, hb', hag'⟩

private theorem step_clui17 {canRead : Addr → Nat → Bool}
    (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes .minimal) (hev : off % 2 = 0)
    (hw : lHalf .minimal off = 0x688d#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iClui17_3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iClui17_3) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x688d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm20 : BitVec 20 := (3#6 : BitVec 6).signExtend 20
  let exp : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui17_3).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iClui17_3, exp, imm20]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : (imm20 +++ 0#12).signExtend 64 = 0x3000#64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x3000#64) := by
    simpa [exp, himm] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui17_3 exp 17#5 0x3000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x688d#16 hread2 (by decide) iClui17_3 (dec_clui17_3 m hboard) hret, hb', hag'⟩

private theorem step_i_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rsd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_r_add {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (rs2 rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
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
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + s.reg rs2)) := by
    simpa [ins] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_ld_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, zreg, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) 0#5 rd .ADDI
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, hz, h0, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) rd rd .ADDI
    have himm : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm6
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_cbeqz15 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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
  let exp : instruction := .Make_instruction_B (.BTYPE (0x20#13, zreg, .Regidx 15#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hcr : creg2reg_idx (.Cregidx 7#3) = .Regidx 15#5 := rfl
  have hexp : (executeSupported iCbeqz15).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iCbeqz15, exp]
    simp [hcr, sign_extend, Sail.BitVec.signExtend]
  have himm : (0x20#13 : BitVec 13).signExtend 64 = 0x20#64 := by decide
  have himm2 : ((0x20#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 = 0#64) = true then setNextPC next (s.pc + 0x20#64) else next) := by
    have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 15#5 0#5 0x20#13 himm2 hm2
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp]
    rw [hz]; rw [h0] at he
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

private theorem step_bne5_11 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00b29963#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBne5_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBne5_11) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00b29963#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (0x12#13 : BitVec 13).signExtend 64 = 0x12#64 := by decide
  have himm2 : ((0x12#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBne5_11).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 5#5 ≠ s.reg 11#5) = true then setNextPC next (s.pc + 0x12#64) else next) := by
    have he := run_BTYPE_BNE next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 5#5 11#5 0x12#13 himm2 hm2
    rw [himm] at he
    by_cases hc : s.reg 5#5 ≠ s.reg 11#5
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBne5_11 (decide (s.reg 5#5 ≠ s.reg 11#5)) (s.pc + 0x12#64) hexec
  have hcpu : { s with pc := if decide (s.reg 5#5 ≠ s.reg 11#5) = true then s.pc + 0x12#64 else pc' } = cpuStep s iBne5_11 := by
    rw [cpuStep_bne5_11]
    by_cases hc : s.reg 5#5 ≠ s.reg 11#5 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00b29963#32 hread4 hnrvc' iBne5_11 (dec_bne5_11 m hboard) hret, hb', hag'⟩

private theorem step_bltu_ov {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm13 : BitVec 13)
    (himm_even : (imm13.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (iBltuOv1 imm13) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iBltuOv1 imm13)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBltuOv1 imm13)) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have haligned : Sail.BitVec.access (s.pc + imm13.signExtend 64) 0 = 0#1 := by
    have hsum2 : (s.pc + imm13.signExtend 64).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    have hb : (s.pc + imm13.signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hsum2]; rfl
    exact congrArg BitVec.ofBool hb
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare imm13 13#5 6#5 haligned
  have hexec : (executeSupported (iBltuOv1 imm13)).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 13#5).toNat) = true then setNextPC next (s.pc + imm13.signExtend 64) else next) := by
    simpa [iBltuOv1, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 (iBltuOv1 imm13) (decide ((s.reg 6#5).toNat < (s.reg 13#5).toNat))
      (s.pc + imm13.signExtend 64) hexec
  have hcpu : { s with pc := if decide ((s.reg 6#5).toNat < (s.reg 13#5).toNat) = true
      then s.pc + imm13.signExtend 64 else pc' } = cpuStep s (iBltuOv1 imm13) := by
    rw [cpuStep_bltuOv1]
    by_cases hc : (s.reg 6#5).toNat < (s.reg 13#5).toNat <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' (iBltuOv1 imm13) hdec hret, hb', hag'⟩

private theorem step_cmv13_6 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x869a#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCmv13_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv13_6) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x869a#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 0#5, .Regidx 13#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv13_6).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 6#5)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') 6#5 0#5 13#5 .ADD
    have h0 : s.reg 0#5 = 0#64 := rfl
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCmv13_6 exp 13#5 (s.reg 6#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x869a#16 hread2 (by decide) iCmv13_6 (dec_cmv13_6 m hboard) hret, hb', hag'⟩

private theorem step_cjLoop1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xb7cd#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCjLoop1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCjLoop1) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7cd#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f1#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCjLoop1).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-0x1e#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc' (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCjLoop1 exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7cd#16 hread2 (by decide) iCjLoop1 (dec_cj_loop1 m hboard) hret, hb', hag'⟩

private theorem step_cbnez15 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xf3f5#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCbnez15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCbnez15) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xf3f5#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_B (.BTYPE (0x1fe4#13, zreg, .Regidx 15#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hcr : creg2reg_idx (.Cregidx 7#3) = .Regidx 15#5 := rfl
  have hexp : (executeSupported iCbnez15).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iCbnez15, exp]
    simp [hcr, sign_extend, Sail.BitVec.signExtend]
  have himm : (0x1fe4#13 : BitVec 13).signExtend 64 = (-0x1c#64 : Addr) := by decide
  have himm2 : ((0x1fe4#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 ≠ 0#64) = true then setNextPC next (s.pc + (-0x1c#64 : Addr)) else next) := by
    have he := run_BTYPE_BNE next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 15#5 0#5 0x1fe4#13 himm2 hm2
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp]
    rw [hz]; rw [h0] at he
    by_cases hc : s.reg 15#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 iCbnez15 exp (decide (s.reg 15#5 ≠ 0#64)) (s.pc + (-0x1c#64 : Addr)) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 15#5 ≠ 0#64) = true then s.pc + (-0x1c#64 : Addr) else pc' } = cpuStep s iCbnez15 := by
    rw [cpuStep_cbnez15]
    by_cases hc : s.reg 15#5 ≠ 0#64 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xf3f5#16 hread2 (by decide) iCbnez15 (dec_cbnez15 m hboard) hret, hb', hag'⟩

private theorem step_csd13_12 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xe214#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 12#5) 8)
    (hal : (s.reg 12#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iCsd13_12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCsd13_12) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xe214#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let pcNext := (cpuAdvance s 2).pc
  let next := setNextPC m pcNext
  have hbdNext := hboard.of_system (SystemRegistersAgree.setNextPC m pcNext)
  have hrgNext := hagree.regs.next pcNext
  have hrmNext := hagree.ram.of_mem_eq (after := next) rfl
  have himm0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hwin' : RAMWindow (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa [himm0] using hwin
  have hal' : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa [himm0] using hal
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 13#5 12#5 0#12 hbdNext hrgNext hrmNext hwin' hal'
  have hret : (retireScalar 2 iCsd13_12).run m = .ok true (setPC written pcNext) := by
    have hexp : (executeSupported iCsd13_12).run next =
        .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 8)))) next := by
      dsimp only [executeSupported, executeScalar, iCsd13_12]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
    dsimp only [next, pcNext] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexp, run_bind, hexec, run_pure]
    dsimp only [pcNext]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  have hb' : ScalarBoard (setPC written pcNext) :=
    (hbdNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pcNext)
  have hag' : StateAgrees canRead (setPC written pcNext) (cpuStep s iCsd13_12) := by
    have hr := (SailData.RegistersAgree.of_regs_eq hrgNext hregs).setPC pcNext
    refine ⟨⟨hr.pc, hr.gprs⟩, ?_⟩
    rw [cpuStep_csd13_12]; unfold store64Mem
    simpa [himm0, BitVec.add_zero] using hram'.of_mem_eq (after := setPC written pcNext) rfl
  exact ⟨setPC written pcNext, stepScalar_rvc m _ s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xe214#16 hread2 (by decide) iCsd13_12 (dec_csd13_12 m hboard) hret, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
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
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s iRet := by
    rw [cpuStep_ret, mask1_eq_of_even _ hra_even]
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag'⟩

/-! ## Expected Accesses, Step Counts, and Trace Predicates -/

def loop1Accesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loop1Accesses m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loop1Accesses m a acc (idx + 1) rem

def loop2Accesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess := ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩
      [rdIdx, rdAmt]
    else
      [rdIdx]
  | acc, idx, rem' + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩
      if acc + paymentAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loop2Accesses m a (acc + paymentAmount m a idx) (idx + 1) rem'
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loop2Accesses m a acc (idx + 1) rem'

def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr a.builderIndex, 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsOffset a.preset), 8⟩] ++
    loop1Accesses m a 0 0 (partCount m a) ++
    match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
    | none => []
    | some acc1 =>
      loop2Accesses m a acc1 0 (paymentsCount a.preset - 1) ++
        match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
        | some _ => [⟨true, addr a.out, 8⟩]
        | none => []

def loop1Steps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        10 + loop1Steps m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        6
    else
      6 + loop1Steps m a acc (idx + 1) rem

def loop2Steps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → Nat
  | acc, idx, 0 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then 9 else 5
    else 5
  | acc, idx, rem' + 1 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        9 + loop2Steps m a (acc + paymentAmount m a idx) (idx + 1) rem'
      else 5
    else
      5 + loop2Steps m a acc (idx + 1) rem'

def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  11 +
    loop1Steps m a 0 0 (partCount m a) +
    match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
    | none => 2
    | some acc1 =>
      4 +
        loop2Steps m a acc1 0 (paymentsCount a.preset - 1) +
        match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
        | some _ => 3
        | none => 2

private theorem loop1Steps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      loop1Steps m a acc idx rem ≤
        match withdrawalsLoopOutcome m a acc idx rem with
        | some _ => 1 + 10 * rem
        | none => 10 * rem
  | 0, _, _ => by simp [loop1Steps, withdrawalsLoopOutcome]
  | rem + 1, acc, idx => by
    simp only [loop1Steps, withdrawalsLoopOutcome]
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte]
        have ih := loop1Steps_le m a rem (acc + withdrawalAmount m a idx) (idx + 1)
        cases hres : withdrawalsLoopOutcome m a (acc + withdrawalAmount m a idx) (idx + 1) rem with
        | some _ =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + (1 + 10 * rem) = 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
        | none =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + 10 * rem = 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
      · simp only [hstep, ↓reduceIte]; rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [hmatch, ↓reduceIte]
      have ih := loop1Steps_le m a rem acc (idx + 1)
      cases hres : withdrawalsLoopOutcome m a acc (idx + 1) rem with
      | some _ =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h6 : 6 + (1 + 10 * rem) ≤ 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 6) h6
      | none =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h6 : 6 + 10 * rem ≤ 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 6) h6

private theorem loop2Steps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      loop2Steps m a acc idx rem ≤ 9 * (rem + 1)
  | 0, _, _ => by
    simp only [loop2Steps]; split
    · split <;> omega
    · omega
  | rem' + 1, acc, idx => by
    simp only [loop2Steps]
    have ih1 := loop2Steps_le m a rem' (acc + paymentAmount m a idx) (idx + 1)
    have ih2 := loop2Steps_le m a rem' acc (idx + 1)
    have h9 : 9 + 9 * (rem' + 1) = 9 * (rem' + 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    split
    · split
      · exact Nat.le_trans (Nat.add_le_add_left ih1 9) (Nat.le_of_eq h9)
      · rw [Nat.mul_add, Nat.mul_one]; omega
    · have h5 : 5 + 9 * (rem' + 1) ≤ 9 * (rem' + 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.le_trans (Nat.add_le_add_left ih2 5) h5

theorem expectedSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hl1 := loop1Steps_le m a (partCount m a) 0 0
  unfold expectedSteps stepBound
  cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | none =>
    rw [h1] at hl1
    have hl1' : loop1Steps m a 0 0 (partCount m a) ≤ 10 * partCount m a := hl1
    dsimp only
    omega
  | some acc1 =>
    rw [h1] at hl1
    have hl1' : loop1Steps m a 0 0 (partCount m a) ≤ 1 + 10 * partCount m a := hl1
    have hl2 := loop2Steps_le m a (paymentsCount a.preset - 1) acc1 0
    rw [Nat.sub_add_cancel hpc] at hl2
    dsimp only
    cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
    | some _ =>
      dsimp only
      have : 11 + loop1Steps m a 0 0 (partCount m a) + (4 + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) + 3) =
          18 + loop1Steps m a 0 0 (partCount m a) + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) := by omega
      rw [this]; omega
    | none =>
      dsimp only
      have : 11 + loop1Steps m a 0 0 (partCount m a) + (4 + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) + 2) =
          17 + loop1Steps m a 0 0 (partCount m a) + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) := by omega
      rw [this]; omega

private theorem paymentsLoopOutcome_succ (m : Lantern.Reference.Memory) (a : Args) (acc idx rem : Nat) :
    paymentsLoopOutcome m a acc idx (rem + 1) =
      if paymentBuilderIndex m a idx = builderIndexVal m a then
        if acc + paymentAmount m a idx < 2 ^ 64 then
          paymentsLoopOutcome m a (acc + paymentAmount m a idx) (idx + 1) rem
        else none
      else paymentsLoopOutcome m a acc (idx + 1) rem := rfl

private theorem loop1Accesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc da, idx + rem = partCount m a →
      Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) →
      da ∈ loop1Accesses m a acc idx rem →
      da.write = false ∧ ∀ p ∈ da.addresses, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p
  | 0, _, _, _, _, _, hda => by simp [loop1Accesses] at hda
  | rem + 1, idx, acc, da, hsum, hfit, hda => by
    have hidx : idx < partCount m a := by omega
    simp only [loop1Accesses] at hda
    split at hda
    · split at hda
      · simp only [List.mem_cons] at hda
        rcases hda with rfl | rfl | hrest
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide) j hj
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx (by unfold withdrawalAmountOffset withdrawalMemBytes; decide) j hj
        · exact loop1Accesses_reads_subset m a rem (idx + 1) (acc + withdrawalAmount m a idx) da (by omega) hfit hrest
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with rfl | rfl
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide) j hj
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx (by unfold withdrawalAmountOffset withdrawalMemBytes; decide) j hj
    · simp only [List.mem_cons] at hda
      rcases hda with rfl | hrest
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_withdrawal_field m a hfit hidx (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide) j hj
      · exact loop1Accesses_reads_subset m a rem (idx + 1) acc da (by omega) hfit hrest

private theorem loop2Accesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx da, idx + (rem + 1) ≤ paymentsCount a.preset →
      Fits a.state (beaconStateMinBytes a.preset) →
      da ∈ loop2Accesses m a acc idx rem →
      da.write = false ∧ ∀ p ∈ da.addresses, Within a.state (beaconStateMinBytes a.preset) p
  | 0, acc, idx, da, hsum, hfit, hda => by
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses] at hda
    split at hda
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_payment_field a hfit hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_payment_field a hfit hidx (by unfold paymentAmountOffset paymentMemBytes; decide) j hj
    · simp only [List.mem_singleton] at hda; subst hda
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact within_payment_field a hfit hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj
  | rem' + 1, acc, idx, da, hsum, hfit, hda => by
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses] at hda
    split at hda
    · split at hda
      · simp only [List.mem_cons] at hda
        rcases hda with rfl | rfl | hrest
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_payment_field a hfit hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_payment_field a hfit hidx (by unfold paymentAmountOffset paymentMemBytes; decide) j hj
        · exact loop2Accesses_reads_subset m a rem' (acc + paymentAmount m a idx) (idx + 1) da (by omega) hfit hrest
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with rfl | rfl
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_payment_field a hfit hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj
        · refine ⟨rfl, fun p hp => ?_⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_payment_field a hfit hidx (by unfold paymentAmountOffset paymentMemBytes; decide) j hj
    · simp only [List.mem_cons] at hda
      rcases hda with rfl | hrest
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_payment_field a hfit hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj
      · exact loop2Accesses_reads_subset m a rem' acc (idx + 1) da (by omega) hfit hrest

theorem expectedAccesses_perms (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) :
    ∀ da ∈ expectedAccesses m a,
      (da.write = false → ∀ p ∈ da.addresses, spec.readable m a p) ∧
      (da.write = true → ∀ p ∈ da.addresses, spec.writable m a p) := by
  intro da hda
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) := hent.2.2.2.2.1
  have hfit_bi : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  unfold expectedAccesses at hda
  rw [List.append_assoc, List.mem_append] at hda
  rcases hda with hpre | hrest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
    rcases hpre with rfl | rfl | rfl
    · refine ⟨fun _ p hp => ?_, fun hw => by cases hw⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inr (within_builder_idx a hfit_bi j hj))
    · refine ⟨fun _ p hp => ?_, fun hw => by cases hw⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inl (within_state_field a hfit_st _ (state_cnt_fits a.preset) j hj)
    · refine ⟨fun _ p hp => ?_, fun hw => by cases hw⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inl (within_state_field a hfit_st _ (state_off_fits a.preset) j hj)
  · rw [List.mem_append] at hrest
    rcases hrest with hl1 | htail
    · obtain ⟨hw, hsub⟩ := loop1Accesses_reads_subset m a (partCount m a) 0 0 da (Nat.zero_add _) hfit_part hl1
      exact ⟨fun _ p hp => Or.inr (Or.inl (hsub p hp)), fun h => by rw [hw] at h; cases h⟩
    · cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
      | none => rw [h1] at htail; simp at htail
      | some acc1 =>
        rw [h1] at htail; dsimp only at htail
        rw [List.mem_append] at htail
        rcases htail with hl2 | hout
        · have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
          have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc
          obtain ⟨hw, hsub⟩ := loop2Accesses_reads_subset m a (paymentsCount a.preset - 1) acc1 0 da (by omega) hfit_st hl2
          exact ⟨fun _ p hp => Or.inl (hsub p hp), fun h => by rw [hw] at h; cases h⟩
        · cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
          | none => rw [h2] at hout; simp at hout
          | some _ =>
            rw [h2] at hout; simp only [List.mem_singleton] at hout
            subst hout
            refine ⟨(fun hr => by cases hr), fun _ p hp => ?_⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_out a hfit_out j hj

/-! ## Phase-by-Phase Execution Proofs -/

private theorem eval_tail_ok (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hfit_out : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat (fetchTextBytes a.preset) p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (total : Nat)
    (sail0 : Lantern.Models.RISCV64.SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees e.canRead sail0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem)
    (hx1 : s0.reg 1#5 = e.cpu.reg 1#5)
    (hx2 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hx12 : s0.reg 12#5 = addr a.out)
    (hx13 : s0.reg 13#5 = BitVec.ofNat 64 total)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hwin_o : RAMWindow (addr a.out) 8) :
    ∃ fSail fCpu evs, CalleeWalk e.canRead sail0 s0 fSail fCpu evs ∧
      (fCpu.reg 10#5).toNat = Status.OK ∧
      fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total) ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
  have hoff0 : tailOkOff a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev0 : tailOkOff a.preset % 2 = 0 := by cases a.preset <;> decide
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_csd13_12 a.preset sail0 s0 e.base (tailOkOff a.preset)
    hoff0 hev0 (ch_tok0 a.preset) hb0 hag0 hpl0 him hpc0 (hx12 ▸ hwin_o) (hx12 ▸ aligned8_of ho_al hfit_out)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iCsd13_12 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
  have ha0 : dataAccessesAt s0 iCsd13_12 = [⟨true, addr a.out, 8⟩] := by simp [dataAccessesAt, hx12]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset + 2) := by
    rw [hs1, cpuStep_csd13_12, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total) := by
    rw [hs1, cpuStep_csd13_12, hmem0, hx12, hx13]
  have hs1_reg : ∀ r, s1.reg r = s0.reg r := fun r => by rw [hs1, cpuStep_csd13_12]; rfl
  have hApart_w : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := fun q hq hw =>
    hdataApart q hw hq
  have hpl1 : CodePlaced a.preset e.base s1.mem := by
    rw [hs1_mem]; exact codePlaced_store64Mem a.preset e hpl a.out _ hApart_w hfit_out
  have hoff1 : tailOkOff a.preset + 2 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev1 : (tailOkOff a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
  obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_c_li a.preset sail1 s1 e.base (tailOkOff a.preset + 2)
    hoff1 hev1 0x4501#16 (ch_tok2 a.preset) (by decide) 0#6 10#5 (dec_cli10_0 sail1 hb1) hb1 hag1' hpl1 him hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCli10_0 := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
  have ha1 : dataAccessesAt s1 iCli10_0 = [] := rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset + 4) := by
    rw [hs2, cpuStep_cli, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2, cpuStep_cli, cpuPut_mem, cpuAdvance_mem]
  have hs2_x10 : s2.reg 10#5 = 0#64 := by rw [hs2, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
  have hs2_other : ∀ {r : Reg}, r ≠ 10#5 → s2.reg r = s1.reg r := by
    intro r hr; by_cases hr0 : r = 0#5
    · subst hr0; rw [hs2, cpuStep_cli]; rfl
    · rw [hs2, cpuStep_cli, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
  have hpl2 : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hpl1
  have hoff2 : tailOkOff a.preset + 4 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev2 : (tailOkOff a.preset + 4) % 2 = 0 := by cases a.preset <;> decide
  have hs2_x1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_other (by decide), hs1_reg, hx1]
  obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_ret a.preset sail2 s2 e.base (tailOkOff a.preset + 4)
    hoff2 hev2 (ch_tok4 a.preset) hb2 hag2' hpl2 him hs2_pc (hs2_x1 ▸ hra_even)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iRet := ⟨_, rfl⟩
  have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
  have ha2 : dataAccessesAt s2 iRet = [] := rfl
  have hret_ev : instRet iRet = true := rfl
  have hw2 : CalleeWalk e.canRead sail2 s2 sail3 s3 [⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iRet, none⟩] :=
    cw_last hret_ev hstep2 hs3 hag3' hb3
  have hw1 := cw_step (by rfl : instRet iCli10_0 = false) hstep1 hs2 hag2' hw2
  have hw0 := cw_step (by rfl : instRet iCsd13_12 = false) hstep0 hs1 hag1' hw1
  refine ⟨sail3, s3, _, hw0, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hs3, cpuStep_ret]; change (s2.reg 10#5).toNat = Status.OK; rw [hs2_x10]; rfl
  · rw [hs3, cpuStep_ret]; exact hs2_mem.trans hs1_mem
  · simp [ha0, ha1, ha2]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨rfl, hx2⟩
    · exact ⟨rfl, by rw [hs1_reg, hx2]⟩
    · exact ⟨rfl, by rw [hs2_other (by decide), hs1_reg, hx2]⟩
  · refine ⟨?_, ?_⟩
    · rw [hs3, cpuStep_ret]; change (s2.reg 1#5 &&& ~~~(1 : Addr)) = e.cpu.reg 1#5
      rw [mask1_eq_of_even _ (hs2_x1 ▸ hra_even), hs2_x1]
    · intro r hr
      have hne := lp64d_preserved_ne hr
      rw [hs3, cpuStep_ret]; change s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs2_other hne.2.2.2.2.1, hs1_reg]; exact hpres0 r hr

private theorem eval_tail_ov (e : Env) (a : Args)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (sail0 : Lantern.Models.RISCV64.SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees e.canRead sail0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (tailOvOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem)
    (hx1 : s0.reg 1#5 = e.cpu.reg 1#5)
    (hx2 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu evs, CalleeWalk e.canRead sail0 s0 fSail fCpu evs ∧
      (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
      fCpu.mem = e.cpu.mem ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
  have hoff0 : tailOvOff a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev0 : tailOvOff a.preset % 2 = 0 := by cases a.preset <;> decide
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_c_li a.preset sail0 s0 e.base (tailOvOff a.preset)
    hoff0 hev0 0x4511#16 (ch_tov0 a.preset) (by decide) 4#6 10#5 (dec_cli10_4 sail0 hb0) hb0 hag0 hpl0 him hpc0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iCli10_4 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
  have ha0 : dataAccessesAt s0 iCli10_4 = [] := rfl
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOvOff a.preset + 2) := by
    rw [hs1, cpuStep_cli, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_cli, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_x10 : s1.reg 10#5 = 4#64 := by rw [hs1, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
  have hs1_other : ∀ {r : Reg}, r ≠ 10#5 → s1.reg r = s0.reg r := by
    intro r hr; by_cases hr0 : r = 0#5
    · subst hr0; rw [hs1, cpuStep_cli]; rfl
    · rw [hs1, cpuStep_cli, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
  have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
  have hoff1 : tailOvOff a.preset + 2 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev1 : (tailOvOff a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
  have hs1_x1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_other (by decide), hx1]
  obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_ret a.preset sail1 s1 e.base (tailOvOff a.preset + 2)
    hoff1 hev1 (ch_tov2 a.preset) hb1 hag1' hpl1 him hs1_pc (hs1_x1 ▸ hra_even)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iRet := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
  have ha1 : dataAccessesAt s1 iRet = [] := rfl
  have hw1 : CalleeWalk e.canRead sail1 s1 sail2 s2 [⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iRet, none⟩] :=
    cw_last (by rfl : instRet iRet = true) hstep1 hs2 hag2' hb2
  have hw0 := cw_step (by rfl : instRet iCli10_4 = false) hstep0 hs1 hag1' hw1
  refine ⟨sail2, s2, _, hw0, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hs2, cpuStep_ret]; change (s1.reg 10#5).toNat = Status.INVALID_OVERFLOW; rw [hs1_x10]; rfl
  · rw [hs2, cpuStep_ret]; exact hs1_mem
  · simp [ha0, ha1]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨rfl, hx2⟩
    · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
  · refine ⟨?_, ?_⟩
    · rw [hs2, cpuStep_ret]; change (s1.reg 1#5 &&& ~~~(1 : Addr)) = e.cpu.reg 1#5
      rw [mask1_eq_of_even _ (hs1_x1 ▸ hra_even), hs1_x1]
    · intro r hr
      have hne := lp64d_preserved_ne hr
      rw [hs2, cpuStep_ret]; change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs1_other hne.2.2.2.2.1]; exact hpres0 r hr

private theorem eval_loop2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hmem_eq : e.cpu.mem = m)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hrp : ∀ p, spec.readable m a p → e.canRead p 1 = true)
    (hstate : Fits a.state (beaconStateMinBytes a.preset))
    (hst_al : a.state % 8 = 0)
    (hfit_out : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hwin_o : RAMWindow (addr a.out) 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat (fetchTextBytes a.preset) p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ (rem idx acc : Nat) (sail0 : Lantern.Models.RISCV64.SailMachine) (s0 : CPU),
      idx + (rem + 1) = paymentsCount a.preset →
      acc < 2 ^ 64 →
      ScalarBoard sail0 →
      StateAgrees e.canRead sail0 s0 →
      s0.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset) →
      s0.mem = e.cpu.mem →
      s0.reg 1#5 = e.cpu.reg 1#5 →
      s0.reg 2#5 = e.cpu.reg 2#5 →
      s0.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) →
      s0.reg 12#5 = addr a.out →
      s0.reg 13#5 = BitVec.ofNat 64 acc →
      s0.reg 14#5 = addr (paymentAddr a idx) →
      s0.reg 15#5 = BitVec.ofNat 64 (rem + 1) →
      (∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, CalleeWalk e.canRead sail0 s0 fSail fCpu evs ∧
        evs.flatMap Event.accesses =
          loop2Accesses m a acc idx rem ++
            (match paymentsLoopOutcome m a acc idx (rem + 1) with
             | some _ => [⟨true, addr a.out, 8⟩]
             | none => []) ∧
        evs.length =
          loop2Steps m a acc idx rem +
            (match paymentsLoopOutcome m a acc idx (rem + 1) with
             | some _ => 3
             | none => 2) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
        Returned e ⟨fSail, fCpu⟩ ∧
        match paymentsLoopOutcome m a acc idx (rem + 1) with
        | some total =>
          total < 2 ^ 64 ∧
          (fCpu.reg 10#5).toNat = Status.OK ∧
          fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total)
        | none =>
          (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
          fCpu.mem = e.cpu.mem := by
  have hbidx_lt : builderIndexVal m a < 2 ^ 64 := SailData.Mem.u64At_lt m a.builderIndex
  intro rem
  induction rem with
  | zero =>
    intro idx acc sail0 s0 hsum hacc_lt hb0 hag0 hpc0 hmem0 hx1 hx2 hx11 hx12 hx13 hx14 hx15 hpres0
    have hidx : idx < paymentsCount a.preset := by omega
    have hfit_pi : Fits (paymentAddr a idx + paymentBuilderIndexOffset) 8 :=
      fits_payment_field a hstate hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide)
    have hperm_pi : ∀ j < 8, e.canRead (addr (paymentAddr a idx + paymentBuilderIndexOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hrp _ (Or.inl (within_payment_field a hstate hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj))
    have hea_pi : s0.reg 14#5 + (0x28#12 : BitVec 12).signExtend 64 =
        addr (paymentAddr a idx + paymentBuilderIndexOffset) := by
      have himm : (0x28#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 paymentBuilderIndexOffset := rfl
      rw [hx14, himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
    have hal_pi : (paymentAddr a idx + paymentBuilderIndexOffset) % 8 = 0 := by
      unfold paymentAddr paymentBuilderIndexOffset paymentMemBytes
      have hbo : builderPendingPaymentsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
      omega
    have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
    have hoff0 : loop2Off a.preset + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev0 : loop2Off a.preset % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_i_ld_off a.preset sail0 s0 e.base (loop2Off a.preset)
      hoff0 hev0 _ (cw_l2_00 a.preset) (nrvc_l2_00 a.preset) 0x28#12 14#5 5#5 (dec_ld5_14_40 sail0 hb0)
      hb0 hag0 hpl0 him hpc0 (hea_pi ▸ ramWindow8_of hfit_pi hram hperm_pi)
      (hea_pi ▸ aligned8_of hal_pi hfit_pi) (hea_pi ▸ canReadSpan8_of hperm_pi)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iLd5_14_40 := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
    have ha0 : dataAccessesAt s0 iLd5_14_40 = [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩] := by
      rw [dataAccessesAt_ld, hea_pi]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 4) := by
      rw [hs1, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hmem0]
    have hs1_x5 : s1.reg 5#5 = BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hs1, cpuStep_ld, cpuPut_reg_eq _ (by decide), hmem0, hmem_eq, hea_pi, read64Mem_eq_u64At m hfit_pi]; rfl
    have hs1_other : ∀ {r : Reg}, r ≠ 5#5 → s1.reg r = s0.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs1, cpuStep_ld]; rfl
      · rw [hs1, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
    have hoff1 : loop2Off a.preset + 4 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev1 : (loop2Off a.preset + 4) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_bne5_11 a.preset sail1 s1 e.base (loop2Off a.preset + 4)
      hoff1 hev1 (cw_l2_04 a.preset) (nrvc_l2_04 a.preset) hb1 hag1' hpl1 him hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iBne5_11 := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
    have ha1 : dataAccessesAt s1 iBne5_11 = [] := rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_bne5_11, hs1_mem]
    have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun r => hs2 ▸ cpuStep_bne5_11_reg s1 r
    have hpl2 : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hpl
    have hpi_lt : paymentBuilderIndex m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · have hne_f : ¬(s1.reg 5#5 ≠ s1.reg 11#5) := by
        rw [hs1_x5, hs1_other (by decide), hx11, hmatch]; exact fun h => h rfl
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 8) := by
        rw [hs2, cpuStep_bne5_11, ite_eq_right hne_f, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hfit_pa : Fits (paymentAddr a idx + paymentAmountOffset) 8 :=
        fits_payment_field a hstate hidx (by unfold paymentAmountOffset paymentMemBytes; decide)
      have hperm_pa : ∀ j < 8, e.canRead (addr (paymentAddr a idx + paymentAmountOffset) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hrp _ (Or.inl (within_payment_field a hstate hidx (by unfold paymentAmountOffset paymentMemBytes; decide) j hj))
      have hea_pa : s2.reg 14#5 + (0x20#12 : BitVec 12).signExtend 64 =
          addr (paymentAddr a idx + paymentAmountOffset) := by
        have himm : (0x20#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 paymentAmountOffset := rfl
        rw [hs2_reg, hs1_other (by decide), hx14, himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
      have hal_pa : (paymentAddr a idx + paymentAmountOffset) % 8 = 0 := by
        unfold paymentAddr paymentAmountOffset paymentMemBytes
        have hbo : builderPendingPaymentsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
        omega
      have hoff2 : loop2Off a.preset + 8 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev2 : (loop2Off a.preset + 8) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_i_ld_off a.preset sail2 s2 e.base (loop2Off a.preset + 8)
        hoff2 hev2 _ (cw_l2_08 a.preset) (nrvc_l2_08 a.preset) 0x20#12 14#5 5#5 (dec_ld5_14_32 sail2 hb2)
        hb2 hag2' hpl2 him hs2_pc (hea_pa ▸ ramWindow8_of hfit_pa hram hperm_pa)
        (hea_pa ▸ aligned8_of hal_pa hfit_pa) (hea_pa ▸ canReadSpan8_of hperm_pa)
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLd5_14_32 := ⟨_, rfl⟩
      have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
      have ha2 : dataAccessesAt s2 iLd5_14_32 = [⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩] := by
        rw [dataAccessesAt_ld, hea_pa]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x0c) := by
        rw [hs3, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs2_mem]
      have hs3_x5 : s3.reg 5#5 = BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs3, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs2_mem, hmem_eq, hea_pa, read64Mem_eq_u64At m hfit_pa]; rfl
      have hs3_other : ∀ {r : Reg}, r ≠ 5#5 → s3.reg r = s2.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs3, cpuStep_ld]; rfl
        · rw [hs3, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
      have hoff3 : loop2Off a.preset + 0x0c + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev3 : (loop2Off a.preset + 0x0c) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_r_add a.preset sail3 s3 e.base (loop2Off a.preset + 0x0c)
        hoff3 hev3 _ (cw_l2_0c a.preset) (nrvc_l2_0c a.preset) 5#5 13#5 6#5 (dec_add6_13_5 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iAdd6_13_5 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 iAdd6_13_5 = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x10) := by
        rw [hs4, cpuStep_add, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_add, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x6 : s4.reg 6#5 = BitVec.ofNat 64 acc + BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs4, cpuStep_add, cpuPut_reg_eq _ (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx13, hs3_x5]
      have hs4_other : ∀ {r : Reg}, r ≠ 6#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_add]; rfl
        · rw [hs4, cpuStep_add, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      have hoff4 : loop2Off a.preset + 0x10 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (loop2Off a.preset + 0x10) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_bltu_ov a.preset sail4 s4 e.base (loop2Off a.preset + 0x10)
        hoff4 hev4 _ (cw_l2_10 a.preset) (nrvc_l2_10 a.preset) 0x14#13 (by decide) (dec_bltu_ov2 sail4 hb4)
        hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iBltuOv2 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iBltuOv2 = [] := rfl
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_bltuOv1, hs4_mem]
      have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => hs5 ▸ cpuStep_bltuOv1_reg 0x14#13 s4 r
      have hpl5 : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hpl
      have hpa_lt : paymentAmount m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have hlt_iff : (s4.reg 6#5).toNat < (s4.reg 13#5).toNat ↔ 2 ^ 64 ≤ acc + paymentAmount m a idx := by
        rw [hs4_x6, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx13,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt]
        exact add_carry_lt_iff acc (paymentAmount m a idx) hacc_lt hpa_lt
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · have hcond_f : ¬(s4.reg 6#5).toNat < (s4.reg 13#5).toNat := by rw [hlt_iff]; omega
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x14) := by
          rw [hs5, cpuStep_bltuOv1, ite_eq_right hcond_f, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hoff5 : loop2Off a.preset + 0x14 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev5 : (loop2Off a.preset + 0x14) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_cmv13_6 a.preset sail5 s5 e.base (loop2Off a.preset + 0x14)
          hoff5 hev5 (ch_l2_14 a.preset) hb5 hag5' hpl5 him hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCmv13_6 := ⟨_, rfl⟩
        have hag6' : StateAgrees e.canRead sail6 s6 := hs6 ▸ hag6
        have ha5 : dataAccessesAt s5 iCmv13_6 = [] := rfl
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x16) := by
          rw [hs6, cpuStep_cmv13_6, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_cmv13_6, cpuPut_mem, cpuAdvance_mem, hs5_mem]
        have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
          rw [hs6, cpuStep_cmv13_6, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_x6, add_ofNat_eq _ _ hstep]
        have hs6_other : ∀ {r : Reg}, r ≠ 13#5 → s6.reg r = s5.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs6, cpuStep_cmv13_6]; rfl
          · rw [hs6, cpuStep_cmv13_6, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl6 : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hpl
        have hoff6 : loop2Off a.preset + 0x16 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev6 : (loop2Off a.preset + 0x16) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_i_addi a.preset sail6 s6 e.base (loop2Off a.preset + 0x16)
          hoff6 hev6 _ (cw_l2_16 a.preset) (nrvc_l2_16 a.preset) 0x038#12 14#5 14#5 (dec_addi14_56 sail6 hb6)
          hb6 hag6' hpl6 him hs6_pc
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iAddi14_56 := ⟨_, rfl⟩
        have hag7' : StateAgrees e.canRead sail7 s7 := hs7 ▸ hag7
        have ha6 : dataAccessesAt s6 iAddi14_56 = [] := rfl
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1a) := by
          rw [hs7, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_other : ∀ {r : Reg}, r ≠ 14#5 → s7.reg r = s6.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs7, cpuStep_addi]; rfl
          · rw [hs7, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl7 : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hpl
        have hoff7 : loop2Off a.preset + 0x1a + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev7 : (loop2Off a.preset + 0x1a) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_c_addi a.preset sail7 s7 e.base (loop2Off a.preset + 0x1a)
          hoff7 hev7 0x17fd#16 (ch_l2_1a a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sail7 hb7)
          hb7 hag7' hpl7 him hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCaddi15_m1 := ⟨_, rfl⟩
        have hag8' : StateAgrees e.canRead sail8 s8 := hs8 ▸ hag8
        have ha7 : dataAccessesAt s7 iCaddi15_m1 = [] := rfl
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1c) := by
          rw [hs8, cpuStep_caddi, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_caddi, cpuPut_mem, cpuAdvance_mem, hs7_mem]
        have hs8_x15 : s8.reg 15#5 = 0#64 := by
          rw [hs8, cpuStep_caddi, cpuPut_reg_eq _ (by decide), hs7_other (by decide), hs6_other (by decide),
            hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx15]
          exact bitvec_sub_one_eq 0 (by decide)
        have hs8_other : ∀ {r : Reg}, r ≠ 15#5 → s8.reg r = s7.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs8, cpuStep_caddi]; rfl
          · rw [hs8, cpuStep_caddi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl8 : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hpl
        have hoff8 : loop2Off a.preset + 0x1c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev8 : (loop2Off a.preset + 0x1c) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_cbnez15 a.preset sail8 s8 e.base (loop2Off a.preset + 0x1c)
          hoff8 hev8 (ch_l2_1c a.preset) hb8 hag8' hpl8 him hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCbnez15 := ⟨_, rfl⟩
        have hag9' : StateAgrees e.canRead sail9 s9 := hs9 ▸ hag9
        have ha8 : dataAccessesAt s8 iCbnez15 = [] := rfl
        have hdone : ¬(s8.reg 15#5 ≠ 0#64) := by simp [hs8_x15]
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset) := by
          rw [hs9, cpuStep_cbnez15, ite_eq_right hdone, cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          rfl
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, cpuStep_cbnez15, hs8_mem]
        have hs9_reg : ∀ r, s9.reg r = s8.reg r := fun r => hs9 ▸ cpuStep_cbnez15_reg s8 r
        obtain ⟨fSail, fCpu, tailEvs, hwT, hstT, hmemT, haccT, hlenT, hspT, hretT⟩ :=
          eval_tail_ok e m a hpl him hfit_out ho_al hdataApart hra_even (acc + paymentAmount m a idx)
            sail9 s9 hb9 hag9' hs9_pc hs9_mem
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx1])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx12])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_x13])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hs9_reg, hs8_other hne.2.2.2.2.2.2.2.2.2.1, hs7_other hne.2.2.2.2.2.2.2.2.1,
                hs6_other hne.2.2.2.2.2.2.2.1, hs5_reg, hs4_other hne.2.2.2.1, hs3_other hne.2.2.1,
                hs2_reg, hs1_other hne.2.2.1]
              exact hpres0 r hr)
            hwin_o
        have hw8 := cw_step (by rfl : instRet iCbnez15 = false) hstep8 hs9 hag9' hwT
        have hw7 := cw_step (by rfl : instRet iCaddi15_m1 = false) hstep7 hs8 hag8' hw8
        have hw6 := cw_step (by rfl : instRet iAddi14_56 = false) hstep6 hs7 hag7' hw7
        have hw5 := cw_step (by rfl : instRet iCmv13_6 = false) hstep5 hs6 hag6' hw6
        have hw4 := cw_step (by rfl : instRet iBltuOv2 = false) hstep4 hs5 hag5' hw5
        have hw3 := cw_step (by rfl : instRet iAdd6_13_5 = false) hstep3 hs4 hag4' hw4
        have hw2 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep2 hs3 hag3' hw3
        have hw1 := cw_step (by rfl : instRet iBne5_11 = false) hstep1 hs2 hag2' hw2
        have hw0 := cw_step (by rfl : instRet iLd5_14_40 = false) hstep0 hs1 hag1' hw1
        rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, hstep, ite_true]
        refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hretT, trivial, hstT, hmemT⟩
        · simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, haccT, loop2Accesses, hmatch]
        · simp only [List.length_cons, hlenT, loop2Steps, hmatch, hstep, ↓reduceIte]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨rfl, hx2⟩
          · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs6_other (by decide), hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs7_other (by decide), hs6_other (by decide), hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact hspT ev hrest
      · have hcond_t : (s4.reg 6#5).toNat < (s4.reg 13#5).toNat := by rw [hlt_iff]; omega
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOvOff a.preset) := by
          rw [hs5, cpuStep_bltuOv1, ite_eq_left hcond_t, hs4_pc, BitVec.add_assoc]
          have h14 : BitVec.ofNat 64 (loop2Off a.preset + 0x10) + (0x14#13 : BitVec 13).signExtend 64 =
              BitVec.ofNat 64 (tailOvOff a.preset) := by cases a.preset <;> decide
          rw [h14]
        obtain ⟨fSail, fCpu, tailEvs, hwT, hstT, hmemT, haccT, hlenT, hspT, hretT⟩ :=
          eval_tail_ov e a hpl him hra_even sail5 s5 hb5 hag5' hs5_pc hs5_mem
            (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx1])
            (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hs5_reg, hs4_other hne.2.2.2.1, hs3_other hne.2.2.1, hs2_reg, hs1_other hne.2.2.1]
              exact hpres0 r hr)
        have hw4 := cw_step (by rfl : instRet iBltuOv2 = false) hstep4 hs5 hag5' hwT
        have hw3 := cw_step (by rfl : instRet iAdd6_13_5 = false) hstep3 hs4 hag4' hw4
        have hw2 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep2 hs3 hag3' hw3
        have hw1 := cw_step (by rfl : instRet iBne5_11 = false) hstep1 hs2 hag2' hw2
        have hw0 := cw_step (by rfl : instRet iLd5_14_40 = false) hstep0 hs1 hag1' hw1
        rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, hstep, ite_false]
        refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hretT, hstT, hmemT⟩
        · simp [ha0, ha1, ha2, ha3, ha4, haccT, loop2Accesses, hmatch]
        · simp only [List.length_cons, hlenT, loop2Steps, hmatch, hstep, ↓reduceIte]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨rfl, hx2⟩
          · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact hspT ev hrest
    · have hne_t : s1.reg 5#5 ≠ s1.reg 11#5 := by
        rw [hs1_x5, hs1_other (by decide), hx11]
        intro heq
        have hto : (BitVec.ofNat 64 (paymentBuilderIndex m a idx)).toNat = (BitVec.ofNat 64 (builderIndexVal m a)).toNat :=
          congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpi_lt, Nat.mod_eq_of_lt hbidx_lt] at hto
        exact hmatch hto
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x16) := by
        rw [hs2, cpuStep_bne5_11, ite_eq_left hne_t, hs1_pc, BitVec.add_assoc]
        have h16 : BitVec.ofNat 64 (loop2Off a.preset + 4) + 0x12#64 =
            BitVec.ofNat 64 (loop2Off a.preset + 0x16) := by cases a.preset <;> decide
        rw [h16]
      have hoff2 : loop2Off a.preset + 0x16 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev2 : (loop2Off a.preset + 0x16) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_i_addi a.preset sail2 s2 e.base (loop2Off a.preset + 0x16)
        hoff2 hev2 _ (cw_l2_16 a.preset) (nrvc_l2_16 a.preset) 0x038#12 14#5 14#5 (dec_addi14_56 sail2 hb2)
        hb2 hag2' hpl2 him hs2_pc
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iAddi14_56 := ⟨_, rfl⟩
      have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
      have ha2 : dataAccessesAt s2 iAddi14_56 = [] := rfl
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1a) := by
        rw [hs3, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs2_mem]
      have hs3_other : ∀ {r : Reg}, r ≠ 14#5 → s3.reg r = s2.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs3, cpuStep_addi]; rfl
        · rw [hs3, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
      have hoff3 : loop2Off a.preset + 0x1a + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev3 : (loop2Off a.preset + 0x1a) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_c_addi a.preset sail3 s3 e.base (loop2Off a.preset + 0x1a)
        hoff3 hev3 0x17fd#16 (ch_l2_1a a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCaddi15_m1 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 iCaddi15_m1 = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1c) := by
        rw [hs4, cpuStep_caddi, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_caddi, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x15 : s4.reg 15#5 = 0#64 := by
        rw [hs4, cpuStep_caddi, cpuPut_reg_eq _ (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx15]
        exact bitvec_sub_one_eq 0 (by decide)
      have hs4_other : ∀ {r : Reg}, r ≠ 15#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_caddi]; rfl
        · rw [hs4, cpuStep_caddi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      have hoff4 : loop2Off a.preset + 0x1c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (loop2Off a.preset + 0x1c) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_cbnez15 a.preset sail4 s4 e.base (loop2Off a.preset + 0x1c)
        hoff4 hev4 (ch_l2_1c a.preset) hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCbnez15 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iCbnez15 = [] := rfl
      have hdone : ¬(s4.reg 15#5 ≠ 0#64) := by simp [hs4_x15]
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset) := by
        rw [hs5, cpuStep_cbnez15, ite_eq_right hdone, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        rfl
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_cbnez15, hs4_mem]
      have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => hs5 ▸ cpuStep_cbnez15_reg s4 r
      obtain ⟨fSail, fCpu, tailEvs, hwT, hstT, hmemT, haccT, hlenT, hspT, hretT⟩ :=
        eval_tail_ok e m a hpl him hfit_out ho_al hdataApart hra_even acc
          sail5 s5 hb5 hag5' hs5_pc hs5_mem
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx1])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx12])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx13])
          (fun r hr => by
            have hne := lp64d_preserved_ne hr
            rw [hs5_reg, hs4_other hne.2.2.2.2.2.2.2.2.2.1, hs3_other hne.2.2.2.2.2.2.2.2.1,
              hs2_reg, hs1_other hne.2.2.1]
            exact hpres0 r hr)
          hwin_o
      have hw4 := cw_step (by rfl : instRet iCbnez15 = false) hstep4 hs5 hag5' hwT
      have hw3 := cw_step (by rfl : instRet iCaddi15_m1 = false) hstep3 hs4 hag4' hw4
      have hw2 := cw_step (by rfl : instRet iAddi14_56 = false) hstep2 hs3 hag3' hw3
      have hw1 := cw_step (by rfl : instRet iBne5_11 = false) hstep1 hs2 hag2' hw2
      have hw0 := cw_step (by rfl : instRet iLd5_14_40 = false) hstep0 hs1 hag1' hw1
      rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, ite_false]
      refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hretT, hacc_lt, hstT, hmemT⟩
      · simp [ha0, ha1, ha2, ha3, ha4, haccT, loop2Accesses, hmatch]
      · simp only [List.length_cons, hlenT, loop2Steps, hmatch, ↓reduceIte]
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨rfl, hx2⟩
        · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
        · exact ⟨rfl, by rw [hs2_reg, hs1_other (by decide), hx2]⟩
        · exact ⟨rfl, by rw [hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
        · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
        · exact hspT ev hrest
  | succ rem' ih =>
    intro idx acc sail0 s0 hsum hacc_lt hb0 hag0 hpc0 hmem0 hx1 hx2 hx11 hx12 hx13 hx14 hx15 hpres0
    have hidx : idx < paymentsCount a.preset := by omega
    have hrem_lt : rem' + 1 + 1 < 2 ^ 64 := by
      have : paymentsCount a.preset ≤ 64 := by cases a.preset <;> decide
      omega
    have hfit_pi : Fits (paymentAddr a idx + paymentBuilderIndexOffset) 8 :=
      fits_payment_field a hstate hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide)
    have hperm_pi : ∀ j < 8, e.canRead (addr (paymentAddr a idx + paymentBuilderIndexOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hrp _ (Or.inl (within_payment_field a hstate hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj))
    have hea_pi : s0.reg 14#5 + (0x28#12 : BitVec 12).signExtend 64 =
        addr (paymentAddr a idx + paymentBuilderIndexOffset) := by
      have himm : (0x28#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 paymentBuilderIndexOffset := rfl
      rw [hx14, himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
    have hal_pi : (paymentAddr a idx + paymentBuilderIndexOffset) % 8 = 0 := by
      unfold paymentAddr paymentBuilderIndexOffset paymentMemBytes
      have hbo : builderPendingPaymentsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
      omega
    have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
    have hoff0 : loop2Off a.preset + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev0 : loop2Off a.preset % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_i_ld_off a.preset sail0 s0 e.base (loop2Off a.preset)
      hoff0 hev0 _ (cw_l2_00 a.preset) (nrvc_l2_00 a.preset) 0x28#12 14#5 5#5 (dec_ld5_14_40 sail0 hb0)
      hb0 hag0 hpl0 him hpc0 (hea_pi ▸ ramWindow8_of hfit_pi hram hperm_pi)
      (hea_pi ▸ aligned8_of hal_pi hfit_pi) (hea_pi ▸ canReadSpan8_of hperm_pi)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iLd5_14_40 := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
    have ha0 : dataAccessesAt s0 iLd5_14_40 = [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩] := by
      rw [dataAccessesAt_ld, hea_pi]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 4) := by
      rw [hs1, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hmem0]
    have hs1_x5 : s1.reg 5#5 = BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hs1, cpuStep_ld, cpuPut_reg_eq _ (by decide), hmem0, hmem_eq, hea_pi, read64Mem_eq_u64At m hfit_pi]; rfl
    have hs1_other : ∀ {r : Reg}, r ≠ 5#5 → s1.reg r = s0.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs1, cpuStep_ld]; rfl
      · rw [hs1, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
    have hoff1 : loop2Off a.preset + 4 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev1 : (loop2Off a.preset + 4) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_bne5_11 a.preset sail1 s1 e.base (loop2Off a.preset + 4)
      hoff1 hev1 (cw_l2_04 a.preset) (nrvc_l2_04 a.preset) hb1 hag1' hpl1 him hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iBne5_11 := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
    have ha1 : dataAccessesAt s1 iBne5_11 = [] := rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_bne5_11, hs1_mem]
    have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun r => hs2 ▸ cpuStep_bne5_11_reg s1 r
    have hpl2 : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hpl
    have hpi_lt : paymentBuilderIndex m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · have hne_f : ¬(s1.reg 5#5 ≠ s1.reg 11#5) := by rw [hs1_x5, hs1_other (by decide), hx11, hmatch]; exact fun h => h rfl
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 8) := by
        rw [hs2, cpuStep_bne5_11, ite_eq_right hne_f, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hfit_pa : Fits (paymentAddr a idx + paymentAmountOffset) 8 :=
        fits_payment_field a hstate hidx (by unfold paymentAmountOffset paymentMemBytes; decide)
      have hperm_pa : ∀ j < 8, e.canRead (addr (paymentAddr a idx + paymentAmountOffset) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hrp _ (Or.inl (within_payment_field a hstate hidx (by unfold paymentAmountOffset paymentMemBytes; decide) j hj))
      have hea_pa : s2.reg 14#5 + (0x20#12 : BitVec 12).signExtend 64 =
          addr (paymentAddr a idx + paymentAmountOffset) := by
        have himm : (0x20#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 paymentAmountOffset := rfl
        rw [hs2_reg, hs1_other (by decide), hx14, himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
      have hal_pa : (paymentAddr a idx + paymentAmountOffset) % 8 = 0 := by
        unfold paymentAddr paymentAmountOffset paymentMemBytes
        have hbo : builderPendingPaymentsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
        omega
      have hoff2 : loop2Off a.preset + 8 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev2 : (loop2Off a.preset + 8) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_i_ld_off a.preset sail2 s2 e.base (loop2Off a.preset + 8)
        hoff2 hev2 _ (cw_l2_08 a.preset) (nrvc_l2_08 a.preset) 0x20#12 14#5 5#5 (dec_ld5_14_32 sail2 hb2)
        hb2 hag2' hpl2 him hs2_pc (hea_pa ▸ ramWindow8_of hfit_pa hram hperm_pa)
        (hea_pa ▸ aligned8_of hal_pa hfit_pa) (hea_pa ▸ canReadSpan8_of hperm_pa)
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLd5_14_32 := ⟨_, rfl⟩
      have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
      have ha2 : dataAccessesAt s2 iLd5_14_32 = [⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩] := by
        rw [dataAccessesAt_ld, hea_pa]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x0c) := by
        rw [hs3, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs2_mem]
      have hs3_x5 : s3.reg 5#5 = BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs3, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs2_mem, hmem_eq, hea_pa, read64Mem_eq_u64At m hfit_pa]; rfl
      have hs3_other : ∀ {r : Reg}, r ≠ 5#5 → s3.reg r = s2.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs3, cpuStep_ld]; rfl
        · rw [hs3, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
      have hoff3 : loop2Off a.preset + 0x0c + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev3 : (loop2Off a.preset + 0x0c) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_r_add a.preset sail3 s3 e.base (loop2Off a.preset + 0x0c)
        hoff3 hev3 _ (cw_l2_0c a.preset) (nrvc_l2_0c a.preset) 5#5 13#5 6#5 (dec_add6_13_5 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iAdd6_13_5 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 iAdd6_13_5 = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x10) := by
        rw [hs4, cpuStep_add, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_add, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x6 : s4.reg 6#5 = BitVec.ofNat 64 acc + BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs4, cpuStep_add, cpuPut_reg_eq _ (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx13, hs3_x5]
      have hs4_other : ∀ {r : Reg}, r ≠ 6#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_add]; rfl
        · rw [hs4, cpuStep_add, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      have hoff4 : loop2Off a.preset + 0x10 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (loop2Off a.preset + 0x10) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_bltu_ov a.preset sail4 s4 e.base (loop2Off a.preset + 0x10)
        hoff4 hev4 _ (cw_l2_10 a.preset) (nrvc_l2_10 a.preset) 0x14#13 (by decide) (dec_bltu_ov2 sail4 hb4)
        hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iBltuOv2 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iBltuOv2 = [] := rfl
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_bltuOv1, hs4_mem]
      have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => hs5 ▸ cpuStep_bltuOv1_reg 0x14#13 s4 r
      have hpl5 : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hpl
      have hpa_lt : paymentAmount m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have hlt_iff : (s4.reg 6#5).toNat < (s4.reg 13#5).toNat ↔ 2 ^ 64 ≤ acc + paymentAmount m a idx := by
        rw [hs4_x6, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx13,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt]
        exact add_carry_lt_iff acc (paymentAmount m a idx) hacc_lt hpa_lt
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · have hcond_f : ¬(s4.reg 6#5).toNat < (s4.reg 13#5).toNat := by rw [hlt_iff]; omega
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x14) := by
          rw [hs5, cpuStep_bltuOv1, ite_eq_right hcond_f, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hoff5 : loop2Off a.preset + 0x14 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev5 : (loop2Off a.preset + 0x14) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_cmv13_6 a.preset sail5 s5 e.base (loop2Off a.preset + 0x14)
          hoff5 hev5 (ch_l2_14 a.preset) hb5 hag5' hpl5 him hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCmv13_6 := ⟨_, rfl⟩
        have hag6' : StateAgrees e.canRead sail6 s6 := hs6 ▸ hag6
        have ha5 : dataAccessesAt s5 iCmv13_6 = [] := rfl
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x16) := by
          rw [hs6, cpuStep_cmv13_6, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_cmv13_6, cpuPut_mem, cpuAdvance_mem, hs5_mem]
        have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
          rw [hs6, cpuStep_cmv13_6, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_x6, add_ofNat_eq _ _ hstep]
        have hs6_other : ∀ {r : Reg}, r ≠ 13#5 → s6.reg r = s5.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs6, cpuStep_cmv13_6]; rfl
          · rw [hs6, cpuStep_cmv13_6, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl6 : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hpl
        have hoff6 : loop2Off a.preset + 0x16 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev6 : (loop2Off a.preset + 0x16) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_i_addi a.preset sail6 s6 e.base (loop2Off a.preset + 0x16)
          hoff6 hev6 _ (cw_l2_16 a.preset) (nrvc_l2_16 a.preset) 0x038#12 14#5 14#5 (dec_addi14_56 sail6 hb6)
          hb6 hag6' hpl6 him hs6_pc
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iAddi14_56 := ⟨_, rfl⟩
        have hag7' : StateAgrees e.canRead sail7 s7 := hs7 ▸ hag7
        have ha6 : dataAccessesAt s6 iAddi14_56 = [] := rfl
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1a) := by
          rw [hs7, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_x14 : s7.reg 14#5 = addr (paymentAddr a (idx + 1)) := by
          rw [hs7, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs6_other (by decide), hs5_reg,
            hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx14]
          have himm : (0x038#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 paymentMemBytes := rfl
          have hpn : paymentAddr a idx + paymentMemBytes = paymentAddr a (idx + 1) := by
            unfold paymentAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          rw [himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, hpn]
        have hs7_other : ∀ {r : Reg}, r ≠ 14#5 → s7.reg r = s6.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs7, cpuStep_addi]; rfl
          · rw [hs7, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl7 : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hpl
        have hoff7 : loop2Off a.preset + 0x1a + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev7 : (loop2Off a.preset + 0x1a) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_c_addi a.preset sail7 s7 e.base (loop2Off a.preset + 0x1a)
          hoff7 hev7 0x17fd#16 (ch_l2_1a a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sail7 hb7)
          hb7 hag7' hpl7 him hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCaddi15_m1 := ⟨_, rfl⟩
        have hag8' : StateAgrees e.canRead sail8 s8 := hs8 ▸ hag8
        have ha7 : dataAccessesAt s7 iCaddi15_m1 = [] := rfl
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1c) := by
          rw [hs8, cpuStep_caddi, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_caddi, cpuPut_mem, cpuAdvance_mem, hs7_mem]
        have hs8_x15 : s8.reg 15#5 = BitVec.ofNat 64 (rem' + 1) := by
          rw [hs8, cpuStep_caddi, cpuPut_reg_eq _ (by decide), hs7_other (by decide), hs6_other (by decide),
            hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx15]
          exact bitvec_sub_one_eq (rem' + 1) hrem_lt
        have hs8_other : ∀ {r : Reg}, r ≠ 15#5 → s8.reg r = s7.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs8, cpuStep_caddi]; rfl
          · rw [hs8, cpuStep_caddi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl8 : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hpl
        have hoff8 : loop2Off a.preset + 0x1c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev8 : (loop2Off a.preset + 0x1c) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_cbnez15 a.preset sail8 s8 e.base (loop2Off a.preset + 0x1c)
          hoff8 hev8 (ch_l2_1c a.preset) hb8 hag8' hpl8 him hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCbnez15 := ⟨_, rfl⟩
        have hag9' : StateAgrees e.canRead sail9 s9 := hs9 ▸ hag9
        have ha8 : dataAccessesAt s8 iCbnez15 = [] := rfl
        have hloop_t : s8.reg 15#5 ≠ 0#64 := by
          rw [hs8_x15]
          intro heq
          have hto : (BitVec.ofNat 64 (rem' + 1)).toNat = 0 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
          omega
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset) := by
          rw [hs9, cpuStep_cbnez15, ite_eq_left hloop_t, hs8_pc, BitVec.add_assoc]
          have hback : BitVec.ofNat 64 (loop2Off a.preset + 0x1c) + (-0x1c#64 : Addr) = BitVec.ofNat 64 (loop2Off a.preset) := by
            cases a.preset <;> decide
          rw [hback]
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, cpuStep_cbnez15, hs8_mem]
        have hs9_reg : ∀ r, s9.reg r = s8.reg r := fun r => hs9 ▸ cpuStep_cbnez15_reg s8 r
        obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
          ih (idx + 1) (acc + paymentAmount m a idx) sail9 s9 (by omega) hstep hb9 hag9' hs9_pc hs9_mem
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx1])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx11])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg,
              hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx12])
            (by rw [hs9_reg, hs8_other (by decide), hs7_other (by decide), hs6_x13])
            (by rw [hs9_reg, hs8_other (by decide), hs7_x14])
            (by rw [hs9_reg, hs8_x15])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hs9_reg, hs8_other hne.2.2.2.2.2.2.2.2.2.1, hs7_other hne.2.2.2.2.2.2.2.2.1,
                hs6_other hne.2.2.2.2.2.2.2.1, hs5_reg, hs4_other hne.2.2.2.1, hs3_other hne.2.2.1,
                hs2_reg, hs1_other hne.2.2.1]
              exact hpres0 r hr)
        have hw8 := cw_step (by rfl : instRet iCbnez15 = false) hstep8 hs9 hag9' hw_r
        have hw7 := cw_step (by rfl : instRet iCaddi15_m1 = false) hstep7 hs8 hag8' hw8
        have hw6 := cw_step (by rfl : instRet iAddi14_56 = false) hstep6 hs7 hag7' hw7
        have hw5 := cw_step (by rfl : instRet iCmv13_6 = false) hstep5 hs6 hag6' hw6
        have hw4 := cw_step (by rfl : instRet iBltuOv2 = false) hstep4 hs5 hag5' hw5
        have hw3 := cw_step (by rfl : instRet iAdd6_13_5 = false) hstep3 hs4 hag4' hw4
        have hw2 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep2 hs3 hag3' hw3
        have hw1 := cw_step (by rfl : instRet iBne5_11 = false) hstep1 hs2 hag2' hw2
        have hw0 := cw_step (by rfl : instRet iLd5_14_40 = false) hstep0 hs1 hag1' hw1
        rw [paymentsLoopOutcome_succ]; simp only [hmatch, hstep, ite_true]
        refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, by
          cases hres : paymentsLoopOutcome m a (acc + paymentAmount m a idx) (idx + 1) (rem' + 1) <;>
            rw [hres] at hr_out <;> exact hr_out⟩
        · simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, hr_acc, loop2Accesses, hmatch, hstep]
        · simp [hr_len, loop2Steps, hmatch, hstep]; omega
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨rfl, hx2⟩
          · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs6_other (by decide), hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs7_other (by decide), hs6_other (by decide), hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact hr_evs ev hrest
      · have hcond_t : (s4.reg 6#5).toNat < (s4.reg 13#5).toNat := by rw [hlt_iff]; omega
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOvOff a.preset) := by
          rw [hs5, cpuStep_bltuOv1, ite_eq_left hcond_t, hs4_pc, BitVec.add_assoc]
          have h14 : BitVec.ofNat 64 (loop2Off a.preset + 0x10) + (0x14#13 : BitVec 13).signExtend 64 =
              BitVec.ofNat 64 (tailOvOff a.preset) := by cases a.preset <;> decide
          rw [h14]
        obtain ⟨fSail, fCpu, tailEvs, hwT, hstT, hmemT, haccT, hlenT, hspT, hretT⟩ :=
          eval_tail_ov e a hpl him hra_even sail5 s5 hb5 hag5' hs5_pc hs5_mem
            (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx1])
            (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hs5_reg, hs4_other hne.2.2.2.1, hs3_other hne.2.2.1, hs2_reg, hs1_other hne.2.2.1]
              exact hpres0 r hr)
        have hw4 := cw_step (by rfl : instRet iBltuOv2 = false) hstep4 hs5 hag5' hwT
        have hw3 := cw_step (by rfl : instRet iAdd6_13_5 = false) hstep3 hs4 hag4' hw4
        have hw2 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep2 hs3 hag3' hw3
        have hw1 := cw_step (by rfl : instRet iBne5_11 = false) hstep1 hs2 hag2' hw2
        have hw0 := cw_step (by rfl : instRet iLd5_14_40 = false) hstep0 hs1 hag1' hw1
        rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, hstep, ite_false]
        refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hretT, hstT, hmemT⟩
        · simp [ha0, ha1, ha2, ha3, ha4, haccT, loop2Accesses, hmatch, hstep]
        · simp only [List.length_cons, hlenT, loop2Steps, hmatch, hstep, ↓reduceIte]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨rfl, hx2⟩
          · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
          · exact hspT ev hrest
    · have hne_t : s1.reg 5#5 ≠ s1.reg 11#5 := by
        rw [hs1_x5, hs1_other (by decide), hx11]
        intro heq
        have hto : (BitVec.ofNat 64 (paymentBuilderIndex m a idx)).toNat = (BitVec.ofNat 64 (builderIndexVal m a)).toNat :=
          congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpi_lt, Nat.mod_eq_of_lt hbidx_lt] at hto
        exact hmatch hto
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x16) := by
        rw [hs2, cpuStep_bne5_11, ite_eq_left hne_t, hs1_pc, BitVec.add_assoc]
        have h16 : BitVec.ofNat 64 (loop2Off a.preset + 4) + 0x12#64 =
            BitVec.ofNat 64 (loop2Off a.preset + 0x16) := by cases a.preset <;> decide
        rw [h16]
      have hoff2 : loop2Off a.preset + 0x16 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev2 : (loop2Off a.preset + 0x16) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_i_addi a.preset sail2 s2 e.base (loop2Off a.preset + 0x16)
        hoff2 hev2 _ (cw_l2_16 a.preset) (nrvc_l2_16 a.preset) 0x038#12 14#5 14#5 (dec_addi14_56 sail2 hb2)
        hb2 hag2' hpl2 him hs2_pc
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iAddi14_56 := ⟨_, rfl⟩
      have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
      have ha2 : dataAccessesAt s2 iAddi14_56 = [] := rfl
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1a) := by
        rw [hs3, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs2_mem]
      have hs3_x14 : s3.reg 14#5 = addr (paymentAddr a (idx + 1)) := by
        rw [hs3, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs2_reg, hs1_other (by decide), hx14]
        have himm : (0x038#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 paymentMemBytes := rfl
        have hpn : paymentAddr a idx + paymentMemBytes = paymentAddr a (idx + 1) := by
          unfold paymentAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, hpn]
      have hs3_other : ∀ {r : Reg}, r ≠ 14#5 → s3.reg r = s2.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs3, cpuStep_addi]; rfl
        · rw [hs3, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
      have hoff3 : loop2Off a.preset + 0x1a + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev3 : (loop2Off a.preset + 0x1a) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_c_addi a.preset sail3 s3 e.base (loop2Off a.preset + 0x1a)
        hoff3 hev3 0x17fd#16 (ch_l2_1a a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCaddi15_m1 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 iCaddi15_m1 = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset + 0x1c) := by
        rw [hs4, cpuStep_caddi, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_caddi, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs4, cpuStep_caddi, cpuPut_reg_eq _ (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx15]
        exact bitvec_sub_one_eq (rem' + 1) hrem_lt
      have hs4_other : ∀ {r : Reg}, r ≠ 15#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_caddi]; rfl
        · rw [hs4, cpuStep_caddi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      have hoff4 : loop2Off a.preset + 0x1c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (loop2Off a.preset + 0x1c) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_cbnez15 a.preset sail4 s4 e.base (loop2Off a.preset + 0x1c)
        hoff4 hev4 (ch_l2_1c a.preset) hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCbnez15 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iCbnez15 = [] := rfl
      have hloop_t : s4.reg 15#5 ≠ 0#64 := by
        rw [hs4_x15]
        intro heq
        have hto : (BitVec.ofNat 64 (rem' + 1)).toNat = 0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
        omega
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset) := by
        rw [hs5, cpuStep_cbnez15, ite_eq_left hloop_t, hs4_pc, BitVec.add_assoc]
        have hback : BitVec.ofNat 64 (loop2Off a.preset + 0x1c) + (-0x1c#64 : Addr) = BitVec.ofNat 64 (loop2Off a.preset) := by
          cases a.preset <;> decide
        rw [hback]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_cbnez15, hs4_mem]
      have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => hs5 ▸ cpuStep_cbnez15_reg s4 r
      obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
        ih (idx + 1) acc sail5 s5 (by omega) hacc_lt hb5 hag5' hs5_pc hs5_mem
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx1])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx11])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx12])
          (by rw [hs5_reg, hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx13])
          (by rw [hs5_reg, hs4_other (by decide), hs3_x14])
          (by rw [hs5_reg, hs4_x15])
          (fun r hr => by
            have hne := lp64d_preserved_ne hr
            rw [hs5_reg, hs4_other hne.2.2.2.2.2.2.2.2.2.1, hs3_other hne.2.2.2.2.2.2.2.2.1,
              hs2_reg, hs1_other hne.2.2.1]
            exact hpres0 r hr)
      have hw4 := cw_step (by rfl : instRet iCbnez15 = false) hstep4 hs5 hag5' hw_r
      have hw3 := cw_step (by rfl : instRet iCaddi15_m1 = false) hstep3 hs4 hag4' hw4
      have hw2 := cw_step (by rfl : instRet iAddi14_56 = false) hstep2 hs3 hag3' hw3
      have hw1 := cw_step (by rfl : instRet iBne5_11 = false) hstep1 hs2 hag2' hw2
      have hw0 := cw_step (by rfl : instRet iLd5_14_40 = false) hstep0 hs1 hag1' hw1
      rw [paymentsLoopOutcome_succ]; simp only [hmatch, ite_false]
      refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, by
        cases hres : paymentsLoopOutcome m a acc (idx + 1) (rem' + 1) <;>
          rw [hres] at hr_out <;> exact hr_out⟩
      · simp [ha0, ha1, ha2, ha3, ha4, hr_acc, loop2Accesses, hmatch]
      · simp [hr_len, loop2Steps, hmatch]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨rfl, hx2⟩
        · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
        · exact ⟨rfl, by rw [hs2_reg, hs1_other (by decide), hx2]⟩
        · exact ⟨rfl, by rw [hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
        · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_reg, hs1_other (by decide), hx2]⟩
        · exact hr_evs ev hrest

private theorem eval_mid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hmem_eq : e.cpu.mem = m)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hrp : ∀ p, spec.readable m a p → e.canRead p 1 = true)
    (hstate : Fits a.state (beaconStateMinBytes a.preset))
    (hst_al : a.state % 8 = 0)
    (hfit_out : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hwin_o : RAMWindow (addr a.out) 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat (fetchTextBytes a.preset) p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (acc1 : Nat) (hacc1_lt : acc1 < 2 ^ 64)
    (sail0 : Lantern.Models.RISCV64.SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees e.canRead sail0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (midOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem)
    (hx1 : s0.reg 1#5 = e.cpu.reg 1#5)
    (hx2 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hx10 : s0.reg 10#5 = addr a.state)
    (hx11 : s0.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a))
    (hx12 : s0.reg 12#5 = addr a.out)
    (hx13 : s0.reg 13#5 = BitVec.ofNat 64 acc1)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu evs, CalleeWalk e.canRead sail0 s0 fSail fCpu evs ∧
      evs.flatMap Event.accesses =
        loop2Accesses m a acc1 0 (paymentsCount a.preset - 1) ++
          (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
           | some _ => [⟨true, addr a.out, 8⟩]
           | none => []) ∧
      evs.length =
        4 + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) +
          (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
           | some _ => 3
           | none => 2) ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
      | some total =>
        total < 2 ^ 64 ∧
        (fCpu.reg 10#5).toNat = Status.OK ∧
        fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total)
      | none =>
        (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
        fCpu.mem = e.cpu.mem := by
  have hpc_ge : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc_ge
  cases hp : a.preset
  · -- Mainnet mid (4 instructions starting at 0x42)
    have hpl0 : CodePlaced .mainnet e.base s0.mem := hmem0 ▸ (hp ▸ hpl)
    have him' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him
    have hpc' : s0.pc = e.base + BitVec.ofNat 64 (midOff .mainnet) := hp ▸ hpc0
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_lui17 .mainnet sail0 s0 e.base (midOff .mainnet)
      (by decide) (by decide) mw_mid0 nrvc_mid_m0 hb0 hag0 hpl0 him' hpc'
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iLui17_29d := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
    have ha0 : dataAccessesAt s0 iLui17_29d = [] := rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (midOff .mainnet + 0x04) := by
      rw [hs1, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hpc', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hmem0]
    have hs1_x17 : s1.reg 17#5 = 0x29d000#64 := by rw [hs1, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
    have hs1_other : ∀ {r : Reg}, r ≠ 17#5 → s1.reg r = s0.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs1, cpuStep_lui17]; rfl
      · rw [hs1, cpuStep_lui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl1 : CodePlaced .mainnet e.base s1.mem := hs1_mem ▸ (hp ▸ hpl)
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_i_addi .mainnet sail1 s1 e.base (midOff .mainnet + 0x04)
      (by decide) (by decide) _ mw_mid1 nrvc_mid_m1 0x910#12 17#5 17#5 (dec_addi17_910 sail1 hb1)
      hb1 hag1' hpl1 him' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iAddi17 0x910#12) := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
    have ha1 : dataAccessesAt s1 (iAddi17 0x910#12) = [] := rfl
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (midOff .mainnet + 0x08) := by
      rw [hs2, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_x17 : s2.reg 17#5 = BitVec.ofNat 64 (builderPendingPaymentsOffset .mainnet) := by
      rw [hs2, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs1_x17]; decide
    have hs2_other : ∀ {r : Reg}, r ≠ 17#5 → s2.reg r = s1.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs2, cpuStep_addi]; rfl
      · rw [hs2, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl2 : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ (hp ▸ hpl)
    obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_r_add .mainnet sail2 s2 e.base (midOff .mainnet + 0x08)
      (by decide) (by decide) _ mw_mid2 nrvc_mid_m2 17#5 10#5 14#5 (dec_add14_10_17 sail2 hb2)
      hb2 hag2' hpl2 him' hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iAdd14_10_17 := ⟨_, rfl⟩
    have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
    have ha2 : dataAccessesAt s2 iAdd14_10_17 = [] := rfl
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (midOff .mainnet + 0x0c) := by
      rw [hs3, cpuStep_add, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_add, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_x14 : s3.reg 14#5 = addr (paymentAddr a 0) := by
      rw [hs3, cpuStep_add, cpuPut_reg_eq _ (by decide), hs2_other (by decide), hs1_other (by decide), hx10, hs2_x17]
      unfold paymentAddr Lantern.Reference.addr; rw [Nat.mul_zero, Nat.add_zero, hp, ← BitVec.ofNat_add]
    have hs3_other : ∀ {r : Reg}, r ≠ 14#5 → s3.reg r = s2.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs3, cpuStep_add]; rfl
      · rw [hs3, cpuStep_add, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl3 : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ (hp ▸ hpl)
    obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_i_addi .mainnet sail3 s3 e.base (midOff .mainnet + 0x0c)
      (by decide) (by decide) _ mw_mid3 nrvc_mid_m3 0x040#12 0#5 15#5 (dec_addi15_64 sail3 hb3)
      hb3 hag3' hpl3 him' hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iAddi15_64 := ⟨_, rfl⟩
    have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
    have ha3 : dataAccessesAt s3 iAddi15_64 = [] := rfl
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset) := by
      rw [hs4, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs3_pc, hp, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (paymentsCount a.preset - 1 + 1) := by
      have h0 : s3.reg 0#5 = 0#64 := rfl
      rw [hpc_eq, hp, hs4, cpuStep_addi, cpuPut_reg_eq _ (by decide), h0]; decide
    have hs4_other : ∀ {r : Reg}, r ≠ 15#5 → s4.reg r = s3.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs4, cpuStep_addi]; rfl
      · rw [hs4, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hag4_p : StateAgrees e.canRead sail4 s4 := hag4'
    have hl2 := eval_loop2 e m a hmem_eq hpl him hram hrp hstate hst_al hfit_out ho_al hwin_o hdataApart hra_even
      (paymentsCount a.preset - 1) 0 acc1 sail4 s4 (by omega) hacc1_lt hb4 hag4_p hs4_pc hs4_mem
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx1])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx2])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx11])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx12])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx13])
      (by rw [hs4_other (by decide), hs3_x14])
      hs4_x15
      (fun r hr => by
        have hne := lp64d_preserved_ne hr
        rw [hs4_other hne.2.2.2.2.2.2.2.2.2.1, hs3_other hne.2.2.2.2.2.2.2.2.1,
          hs2_other hne.2.2.2.2.2.2.2.2.2.2, hs1_other hne.2.2.2.2.2.2.2.2.2.2]
        exact hpres0 r hr)
    rw [hpc_eq] at hl2
    obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ := hl2
    rw [hp] at hr_acc hr_len hr_out
    have hw3 := cw_step (by rfl : instRet iAddi15_64 = false) hstep3 hs4 hag4' hw_r
    have hw2 := cw_step (by rfl : instRet iAdd14_10_17 = false) hstep2 hs3 hag3' hw3
    have hw1 := cw_step (by rfl : instRet (iAddi17 0x910#12) = false) hstep1 hs2 hag2' hw2
    have hw0 := cw_step (by rfl : instRet iLui17_29d = false) hstep0 hs1 hag1' hw1
    refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, by
      cases hres : paymentsLoopOutcome m a acc1 0 (paymentsCount .mainnet) <;>
        rw [hres] at hr_out <;> exact hr_out⟩
    · simp [ha0, ha1, ha2, ha3, hr_acc]
    · simp [hr_len]; omega
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hrest
      · exact ⟨rfl, hx2⟩
      · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
      · exact ⟨rfl, by rw [hs2_other (by decide), hs1_other (by decide), hx2]⟩
      · exact ⟨rfl, by rw [hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx2]⟩
      · exact hr_evs ev hrest
  · -- Minimal mid (4 instructions starting at 0x3e)
    have hpl0 : CodePlaced .minimal e.base s0.mem := hmem0 ▸ (hp ▸ hpl)
    have him' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him
    have hpc' : s0.pc = e.base + BitVec.ofNat 64 (midOff .minimal) := hp ▸ hpc0
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_clui17 sail0 s0 e.base (midOff .minimal)
      (by decide) (by decide) nh_mid0 hb0 hag0 hpl0 him' hpc'
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iClui17_3 := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
    have ha0 : dataAccessesAt s0 iClui17_3 = [] := rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (midOff .minimal + 0x02) := by
      rw [hs1, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hpc', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hmem0]
    have hs1_x17 : s1.reg 17#5 = 0x3000#64 := by rw [hs1, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
    have hs1_other : ∀ {r : Reg}, r ≠ 17#5 → s1.reg r = s0.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs1, cpuStep_clui17]; rfl
      · rw [hs1, cpuStep_clui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl1 : CodePlaced .minimal e.base s1.mem := hs1_mem ▸ (hp ▸ hpl)
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_i_addi .minimal sail1 s1 e.base (midOff .minimal + 0x02)
      (by decide) (by decide) _ nw_mid1 nrvc_mid_n1 0x998#12 17#5 17#5 (dec_addi17_998 sail1 hb1)
      hb1 hag1' hpl1 him' hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 (iAddi17 0x998#12) := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
    have ha1 : dataAccessesAt s1 (iAddi17 0x998#12) = [] := rfl
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (midOff .minimal + 0x06) := by
      rw [hs2, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_x17 : s2.reg 17#5 = BitVec.ofNat 64 (builderPendingPaymentsOffset .minimal) := by
      rw [hs2, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs1_x17]; decide
    have hs2_other : ∀ {r : Reg}, r ≠ 17#5 → s2.reg r = s1.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs2, cpuStep_addi]; rfl
      · rw [hs2, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl2 : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ (hp ▸ hpl)
    obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_r_add .minimal sail2 s2 e.base (midOff .minimal + 0x06)
      (by decide) (by decide) _ nw_mid2 nrvc_mid_n2 17#5 10#5 14#5 (dec_add14_10_17 sail2 hb2)
      hb2 hag2' hpl2 him' hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iAdd14_10_17 := ⟨_, rfl⟩
    have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
    have ha2 : dataAccessesAt s2 iAdd14_10_17 = [] := rfl
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (midOff .minimal + 0x0a) := by
      rw [hs3, cpuStep_add, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_add, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_x14 : s3.reg 14#5 = addr (paymentAddr a 0) := by
      rw [hs3, cpuStep_add, cpuPut_reg_eq _ (by decide), hs2_other (by decide), hs1_other (by decide), hx10, hs2_x17]
      unfold paymentAddr Lantern.Reference.addr; rw [Nat.mul_zero, Nat.add_zero, hp, ← BitVec.ofNat_add]
    have hs3_other : ∀ {r : Reg}, r ≠ 14#5 → s3.reg r = s2.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs3, cpuStep_add]; rfl
      · rw [hs3, cpuStep_add, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl3 : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ (hp ▸ hpl)
    obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_c_li .minimal sail3 s3 e.base (midOff .minimal + 0x0a)
      (by decide) (by decide) 0x47c1#16 nh_mid3 (by decide) 0x10#6 15#5 (dec_cli15_16 sail3 hb3)
      hb3 hag3' hpl3 him' hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCli15_16 := ⟨_, rfl⟩
    have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
    have ha3 : dataAccessesAt s3 iCli15_16 = [] := rfl
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop2Off a.preset) := by
      rw [hs4, cpuStep_cli, cpuPut_pc, cpuAdvance_pc, hs3_pc, hp, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_cli, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (paymentsCount a.preset - 1 + 1) := by
      rw [hpc_eq, hp, hs4, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; decide
    have hs4_other : ∀ {r : Reg}, r ≠ 15#5 → s4.reg r = s3.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs4, cpuStep_cli]; rfl
      · rw [hs4, cpuStep_cli, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hag4_p : StateAgrees e.canRead sail4 s4 := hag4'
    have hl2 := eval_loop2 e m a hmem_eq hpl him hram hrp hstate hst_al hfit_out ho_al hwin_o hdataApart hra_even
      (paymentsCount a.preset - 1) 0 acc1 sail4 s4 (by omega) hacc1_lt hb4 hag4_p hs4_pc hs4_mem
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx1])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx2])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx11])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx12])
      (by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx13])
      (by rw [hs4_other (by decide), hs3_x14])
      hs4_x15
      (fun r hr => by
        have hne := lp64d_preserved_ne hr
        rw [hs4_other hne.2.2.2.2.2.2.2.2.2.1, hs3_other hne.2.2.2.2.2.2.2.2.1,
          hs2_other hne.2.2.2.2.2.2.2.2.2.2, hs1_other hne.2.2.2.2.2.2.2.2.2.2]
        exact hpres0 r hr)
    rw [hpc_eq] at hl2
    obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ := hl2
    rw [hp] at hr_acc hr_len hr_out
    have hw3 := cw_step (by rfl : instRet iCli15_16 = false) hstep3 hs4 hag4' hw_r
    have hw2 := cw_step (by rfl : instRet iAdd14_10_17 = false) hstep2 hs3 hag3' hw3
    have hw1 := cw_step (by rfl : instRet (iAddi17 0x998#12) = false) hstep1 hs2 hag2' hw2
    have hw0 := cw_step (by rfl : instRet iClui17_3 = false) hstep0 hs1 hag1' hw1
    refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, by
      cases hres : paymentsLoopOutcome m a acc1 0 (paymentsCount .minimal) <;>
        rw [hres] at hr_out <;> exact hr_out⟩
    · simp [ha0, ha1, ha2, ha3, hr_acc]
    · simp [hr_len]; omega
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hrest
      · exact ⟨rfl, hx2⟩
      · exact ⟨rfl, by rw [hs1_other (by decide), hx2]⟩
      · exact ⟨rfl, by rw [hs2_other (by decide), hs1_other (by decide), hx2]⟩
      · exact ⟨rfl, by rw [hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx2]⟩
      · exact hr_evs ev hrest

private theorem eval_loop1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hmem_eq : e.cpu.mem = m)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hrp : ∀ p, spec.readable m a p → e.canRead p 1 = true)
    (hstate : Fits a.state (beaconStateMinBytes a.preset))
    (hst_al : a.state % 8 = 0)
    (hpart_al : partOffset m a % 8 = 0)
    (hpart_fit : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    (hfit_out : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hwin_o : RAMWindow (addr a.out) 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat (fetchTextBytes a.preset) p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ (rem idx acc : Nat) (sail0 : Lantern.Models.RISCV64.SailMachine) (s0 : CPU),
      idx + rem = partCount m a →
      acc < 2 ^ 64 →
      rem < 2 ^ 64 →
      ScalarBoard sail0 →
      StateAgrees e.canRead sail0 s0 →
      s0.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset) →
      s0.mem = e.cpu.mem →
      s0.reg 1#5 = e.cpu.reg 1#5 →
      s0.reg 2#5 = e.cpu.reg 2#5 →
      s0.reg 10#5 = addr a.state →
      s0.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) →
      s0.reg 12#5 = addr a.out →
      s0.reg 13#5 = BitVec.ofNat 64 acc →
      s0.reg 14#5 = addr (withdrawalAddr m a idx) →
      s0.reg 15#5 = BitVec.ofNat 64 rem →
      (∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, CalleeWalk e.canRead sail0 s0 fSail fCpu evs ∧
        evs.flatMap Event.accesses =
          loop1Accesses m a acc idx rem ++
            (match withdrawalsLoopOutcome m a acc idx rem with
             | none => []
             | some acc1 =>
               loop2Accesses m a acc1 0 (paymentsCount a.preset - 1) ++
                 (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
                  | some _ => [⟨true, addr a.out, 8⟩]
                  | none => [])) ∧
        evs.length =
          loop1Steps m a acc idx rem +
            (match withdrawalsLoopOutcome m a acc idx rem with
             | none => 2
             | some acc1 =>
               4 + loop2Steps m a acc1 0 (paymentsCount a.preset - 1) +
                 (match paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
                  | some _ => 3
                  | none => 2)) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
        Returned e ⟨fSail, fCpu⟩ ∧
        match (match withdrawalsLoopOutcome m a acc idx rem with
               | some acc1 => paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset)
               | none => none) with
        | some total =>
          total < 2 ^ 64 ∧
          (fCpu.reg 10#5).toNat = Status.OK ∧
          fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total)
        | none =>
          (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
          fCpu.mem = e.cpu.mem := by
  have hbidx_lt : builderIndexVal m a < 2 ^ 64 := SailData.Mem.u64At_lt m a.builderIndex
  intro rem
  induction rem with
  | zero =>
    intro idx acc sail0 s0 _ hacc_lt _ hb0 hag0 hpc0 hmem0 hx1 hx2 hx10 hx11 hx12 hx13 _ hx15 hpres0
    have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
    have hoff0 : loop1Off a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev0 : loop1Off a.preset % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_cbeqz15 a.preset sail0 s0 e.base (loop1Off a.preset)
      hoff0 hev0 (ch_l1_00 a.preset) hb0 hag0 hpl0 him hpc0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iCbeqz15 := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
    have ha0 : dataAccessesAt s0 iCbeqz15 = [] := rfl
    have hcond : s0.reg 15#5 = 0#64 := hx15
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (midOff a.preset) := by
      rw [hs1, cpuStep_cbeqz15, ite_eq_left hcond, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_cbeqz15, hmem0]
    have hs1_reg : ∀ r, s1.reg r = s0.reg r := fun r => hs1 ▸ cpuStep_cbeqz15_reg s0 r
    obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
      eval_mid e m a hmem_eq hpl him hram hrp hstate hst_al hfit_out ho_al hwin_o hdataApart hra_even acc hacc_lt
        sail1 s1 hb1 hag1' hs1_pc hs1_mem
        (by rw [hs1_reg, hx1]) (by rw [hs1_reg, hx2]) (by rw [hs1_reg, hx10])
        (by rw [hs1_reg, hx11]) (by rw [hs1_reg, hx12]) (by rw [hs1_reg, hx13])
        (fun r hr => by rw [hs1_reg]; exact hpres0 r hr)
    have hw0 := cw_step (by rfl : instRet iCbeqz15 = false) hstep0 hs1 hag1' hw_r
    simp only [withdrawalsLoopOutcome, loop1Accesses, loop1Steps]
    refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, hr_out⟩
    · simp [ha0, hr_acc]
    · simp only [List.length_cons, hr_len]; rw [Nat.add_comm _ 1]
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hrest
      · exact ⟨rfl, hx2⟩
      · exact hr_evs ev hrest
  | succ rem' ih =>
    intro idx acc sail0 s0 hsum hacc_lt hrem_lt hb0 hag0 hpc0 hmem0 hx1 hx2 hx10 hx11 hx12 hx13 hx14 hx15 hpres0
    have hidx : idx < partCount m a := by omega
    have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
    have hoff0 : loop1Off a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev0 : loop1Off a.preset % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_cbeqz15 a.preset sail0 s0 e.base (loop1Off a.preset)
      hoff0 hev0 (ch_l1_00 a.preset) hb0 hag0 hpl0 him hpc0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep s0 iCbeqz15 := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
    have ha0 : dataAccessesAt s0 iCbeqz15 = [] := rfl
    have hne0 : s0.reg 15#5 ≠ 0#64 := by
      rw [hx15]
      intro heq
      have hto : (BitVec.ofNat 64 (rem' + 1)).toNat = 0 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at hto
      omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 2) := by
      rw [hs1, cpuStep_cbeqz15, ite_eq_right hne0, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_cbeqz15, hmem0]
    have hs1_reg : ∀ r, s1.reg r = s0.reg r := fun r => hs1 ▸ cpuStep_cbeqz15_reg s0 r
    have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
    have hfit_wi : Fits (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) 8 :=
      fits_withdrawal_field m a hpart_fit hidx (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide)
    have hperm_wi : ∀ j < 8, e.canRead (addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hrp _ (Or.inr (Or.inl (within_withdrawal_field m a hpart_fit hidx (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide) j hj)))
    have hea_wi : s1.reg 14#5 + (0x20#12 : BitVec 12).signExtend 64 =
        addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) := by
      have himm : (0x20#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 withdrawalBuilderIndexOffset := rfl
      rw [hs1_reg, hx14, himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
    have hal_wi : (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) % 8 = 0 := by
      unfold withdrawalAddr withdrawalBuilderIndexOffset withdrawalMemBytes; omega
    have hoff1 : loop1Off a.preset + 2 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev1 : (loop1Off a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_i_ld_off a.preset sail1 s1 e.base (loop1Off a.preset + 2)
      hoff1 hev1 _ (cw_l1_02 a.preset) (nrvc_l1_02 a.preset) 0x20#12 14#5 5#5 (dec_ld5_14_32 sail1 hb1)
      hb1 hag1' hpl1 him hs1_pc (hea_wi ▸ ramWindow8_of hfit_wi hram hperm_wi)
      (hea_wi ▸ aligned8_of hal_wi hfit_wi) (hea_wi ▸ canReadSpan8_of hperm_wi)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLd5_14_32 := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
    have ha1 : dataAccessesAt s1 iLd5_14_32 = [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩] := by
      rw [dataAccessesAt_ld, hea_wi]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 6) := by
      rw [hs2, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_x5 : s2.reg 5#5 = BitVec.ofNat 64 (withdrawalBuilderIndex m a idx) := by
      rw [hs2, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs1_mem, hmem_eq, hea_wi, read64Mem_eq_u64At m hfit_wi]; rfl
    have hs2_other : ∀ {r : Reg}, r ≠ 5#5 → s2.reg r = s1.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs2, cpuStep_ld]; rfl
      · rw [hs2, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl2 : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hpl
    have hoff2 : loop1Off a.preset + 6 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev2 : (loop1Off a.preset + 6) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_bne5_11 a.preset sail2 s2 e.base (loop1Off a.preset + 6)
      hoff2 hev2 (cw_l1_06 a.preset) (nrvc_l1_06 a.preset) hb2 hag2' hpl2 him hs2_pc
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iBne5_11 := ⟨_, rfl⟩
    have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
    have ha2 : dataAccessesAt s2 iBne5_11 = [] := rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_bne5_11, hs2_mem]
    have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => hs3 ▸ cpuStep_bne5_11_reg s2 r
    have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
    have hwi_lt : withdrawalBuilderIndex m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · have hne_f : ¬(s2.reg 5#5 ≠ s2.reg 11#5) := by
        rw [hs2_x5, hs2_other (by decide), hs1_reg, hx11, hmatch]; simp
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x0a) := by
        rw [hs3, cpuStep_bne5_11, ite_eq_right hne_f, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hfit_wa : Fits (withdrawalAddr m a idx + withdrawalAmountOffset) 8 :=
        fits_withdrawal_field m a hpart_fit hidx (by unfold withdrawalAmountOffset withdrawalMemBytes; decide)
      have hperm_wa : ∀ j < 8, e.canRead (addr (withdrawalAddr m a idx + withdrawalAmountOffset) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => hrp _ (Or.inr (Or.inl (within_withdrawal_field m a hpart_fit hidx (by unfold withdrawalAmountOffset withdrawalMemBytes; decide) j hj)))
      have hea_wa : s3.reg 14#5 + (0x18#12 : BitVec 12).signExtend 64 =
          addr (withdrawalAddr m a idx + withdrawalAmountOffset) := by
        have himm : (0x18#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 withdrawalAmountOffset := rfl
        rw [hs3_reg, hs2_other (by decide), hs1_reg, hx14, himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
      have hal_wa : (withdrawalAddr m a idx + withdrawalAmountOffset) % 8 = 0 := by
        unfold withdrawalAddr withdrawalAmountOffset withdrawalMemBytes; omega
      have hoff3 : loop1Off a.preset + 0x0a + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev3 : (loop1Off a.preset + 0x0a) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_i_ld_off a.preset sail3 s3 e.base (loop1Off a.preset + 0x0a)
        hoff3 hev3 _ (cw_l1_0a a.preset) (nrvc_l1_0a a.preset) 0x18#12 14#5 5#5 (dec_ld5_14_24 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc (hea_wa ▸ ramWindow8_of hfit_wa hram hperm_wa)
        (hea_wa ▸ aligned8_of hal_wa hfit_wa) (hea_wa ▸ canReadSpan8_of hperm_wa)
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLd5_14_24 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 iLd5_14_24 = [⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩] := by
        rw [dataAccessesAt_ld, hea_wa]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x0e) := by
        rw [hs4, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x5 : s4.reg 5#5 = BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs4, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs3_mem, hmem_eq, hea_wa, read64Mem_eq_u64At m hfit_wa]; rfl
      have hs4_other : ∀ {r : Reg}, r ≠ 5#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_ld]; rfl
        · rw [hs4, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      have hoff4 : loop1Off a.preset + 0x0e + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (loop1Off a.preset + 0x0e) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_r_add a.preset sail4 s4 e.base (loop1Off a.preset + 0x0e)
        hoff4 hev4 _ (cw_l1_0e a.preset) (nrvc_l1_0e a.preset) 5#5 13#5 6#5 (dec_add6_13_5 sail4 hb4)
        hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iAdd6_13_5 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iAdd6_13_5 = [] := rfl
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x12) := by
        rw [hs5, cpuStep_add, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_add, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_x6 : s5.reg 6#5 = BitVec.ofNat 64 acc + BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs5, cpuStep_add, cpuPut_reg_eq _ (by decide), hs4_other (by decide), hs3_reg,
          hs2_other (by decide), hs1_reg, hx13, hs4_x5]
      have hs5_other : ∀ {r : Reg}, r ≠ 6#5 → s5.reg r = s4.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs5, cpuStep_add]; rfl
        · rw [hs5, cpuStep_add, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl5 : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hpl
      have hwa_lt : withdrawalAmount m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have hlt_iff : (s5.reg 6#5).toNat < (s5.reg 13#5).toNat ↔ 2 ^ 64 ≤ acc + withdrawalAmount m a idx := by
        rw [hs5_x6, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx13,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt]
        exact add_carry_lt_iff acc (withdrawalAmount m a idx) hacc_lt hwa_lt
      have hstep_ov : ∃ sail6 s6,
          stepScalar.run sail5 = .ok (some (iBltuOv1 (if a.preset = .mainnet then 0x42#13 else 0x3e#13))) sail6 ∧
          s6 = cpuStep s5 (iBltuOv1 (if a.preset = .mainnet then 0x42#13 else 0x3e#13)) ∧
          ScalarBoard sail6 ∧ StateAgrees e.canRead sail6 s6 ∧
          s6.pc = (if (s5.reg 6#5).toNat < (s5.reg 13#5).toNat
            then e.base + BitVec.ofNat 64 (tailOvOff a.preset)
            else e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x16)) := by
        cases hp : a.preset
        · have hpl' : CodePlaced .mainnet e.base s5.mem := hp ▸ hpl5
          have him' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him
          have hpc' : s5.pc = e.base + BitVec.ofNat 64 (loop1Off .mainnet + 0x12) := hp ▸ hs5_pc
          obtain ⟨sail6, hst5, hb6, hag6⟩ := step_bltu_ov .mainnet sail5 s5 e.base (loop1Off .mainnet + 0x12)
            (by decide) (by decide) _ mw_l1_12 (hp ▸ nrvc_l1_12 .mainnet) 0x42#13 (by decide)
            (dec_bltu_ov1_m sail5 hb5) hb5 hag5' hpl' him' hpc'
          refine ⟨sail6, cpuStep s5 (iBltuOv1 0x42#13), ?_, ?_, hb6, hag6, ?_⟩
          · simpa [hp] using hst5
          · rfl
          · rw [cpuStep_bltuOv1]
            split
            · rw [hpc', BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            · rw [cpuAdvance_pc, hpc', BitVec.add_assoc, ← BitVec.ofNat_add]
        · have hpl' : CodePlaced .minimal e.base s5.mem := hp ▸ hpl5
          have him' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him
          have hpc' : s5.pc = e.base + BitVec.ofNat 64 (loop1Off .minimal + 0x12) := hp ▸ hs5_pc
          obtain ⟨sail6, hst5, hb6, hag6⟩ := step_bltu_ov .minimal sail5 s5 e.base (loop1Off .minimal + 0x12)
            (by decide) (by decide) _ nw_l1_12 (hp ▸ nrvc_l1_12 .minimal) 0x3e#13 (by decide)
            (dec_bltu_ov1_n sail5 hb5) hb5 hag5' hpl' him' hpc'
          refine ⟨sail6, cpuStep s5 (iBltuOv1 0x3e#13), ?_, ?_, hb6, hag6, ?_⟩
          · simpa [hp] using hst5
          · rfl
          · rw [cpuStep_bltuOv1]
            split
            · rw [hpc', BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            · rw [cpuAdvance_pc, hpc', BitVec.add_assoc, ← BitVec.ofNat_add]
      obtain ⟨sail6, s6, hstep5, hs6, hb6, hag6, hs6_pc_if⟩ := hstep_ov
      have hag6' : StateAgrees e.canRead sail6 s6 := hag6
      let iOv := iBltuOv1 (if a.preset = .mainnet then 0x42#13 else 0x3e#13)
      have ha5 : dataAccessesAt s5 iOv = [] := rfl
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_bltuOv1, hs5_mem]
      have hs6_reg : ∀ r, s6.reg r = s5.reg r := fun r => hs6 ▸ cpuStep_bltuOv1_reg _ s5 r
      have hpl6 : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hpl
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · have hcond_f : ¬(s5.reg 6#5).toNat < (s5.reg 13#5).toNat := by rw [hlt_iff]; omega
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x16) := by
          rw [hs6_pc_if, ite_eq_right hcond_f]
        have hoff6 : loop1Off a.preset + 0x16 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev6 : (loop1Off a.preset + 0x16) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_cmv13_6 a.preset sail6 s6 e.base (loop1Off a.preset + 0x16)
          hoff6 hev6 (ch_l1_16 a.preset) hb6 hag6' hpl6 him hs6_pc
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCmv13_6 := ⟨_, rfl⟩
        have hag7' : StateAgrees e.canRead sail7 s7 := hs7 ▸ hag7
        have ha6 : dataAccessesAt s6 iCmv13_6 = [] := rfl
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x18) := by
          rw [hs7, cpuStep_cmv13_6, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_cmv13_6, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_x13 : s7.reg 13#5 = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs7, cpuStep_cmv13_6, cpuPut_reg_eq _ (by decide), hs6_reg, hs5_x6, add_ofNat_eq _ _ hstep]
        have hs7_other : ∀ {r : Reg}, r ≠ 13#5 → s7.reg r = s6.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs7, cpuStep_cmv13_6]; rfl
          · rw [hs7, cpuStep_cmv13_6, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl7 : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hpl
        have hoff7 : loop1Off a.preset + 0x18 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev7 : (loop1Off a.preset + 0x18) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_i_addi a.preset sail7 s7 e.base (loop1Off a.preset + 0x18)
          hoff7 hev7 _ (cw_l1_18 a.preset) (nrvc_l1_18 a.preset) 0x028#12 14#5 14#5 (dec_addi14_40 sail7 hb7)
          hb7 hag7' hpl7 him hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iAddi14_40 := ⟨_, rfl⟩
        have hag8' : StateAgrees e.canRead sail8 s8 := hs8 ▸ hag8
        have ha7 : dataAccessesAt s7 iAddi14_40 = [] := rfl
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x1c) := by
          rw [hs8, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs7_mem]
        have hs8_x14 : s8.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by
          rw [hs8, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs7_other (by decide), hs6_reg,
            hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx14]
          have himm : (0x028#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 withdrawalMemBytes := rfl
          have hpn : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
            unfold withdrawalAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          rw [himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, hpn]
        have hs8_other : ∀ {r : Reg}, r ≠ 14#5 → s8.reg r = s7.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs8, cpuStep_addi]; rfl
          · rw [hs8, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl8 : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hpl
        have hoff8 : loop1Off a.preset + 0x1c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev8 : (loop1Off a.preset + 0x1c) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_c_addi a.preset sail8 s8 e.base (loop1Off a.preset + 0x1c)
          hoff8 hev8 0x17fd#16 (ch_l1_1c a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sail8 hb8)
          hb8 hag8' hpl8 him hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCaddi15_m1 := ⟨_, rfl⟩
        have hag9' : StateAgrees e.canRead sail9 s9 := hs9 ▸ hag9
        have ha8 : dataAccessesAt s8 iCaddi15_m1 = [] := rfl
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x1e) := by
          rw [hs9, cpuStep_caddi, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, cpuStep_caddi, cpuPut_mem, cpuAdvance_mem, hs8_mem]
        have hs9_x15 : s9.reg 15#5 = BitVec.ofNat 64 rem' := by
          rw [hs9, cpuStep_caddi, cpuPut_reg_eq _ (by decide), hs8_other (by decide), hs7_other (by decide),
            hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx15]
          exact bitvec_sub_one_eq rem' hrem_lt
        have hs9_other : ∀ {r : Reg}, r ≠ 15#5 → s9.reg r = s8.reg r := by
          intro r hr; by_cases hr0 : r = 0#5
          · subst hr0; rw [hs9, cpuStep_caddi]; rfl
          · rw [hs9, cpuStep_caddi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
        have hpl9 : CodePlaced a.preset e.base s9.mem := hs9_mem ▸ hpl
        have hoff9 : loop1Off a.preset + 0x1e + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
        have hev9 : (loop1Off a.preset + 0x1e) % 2 = 0 := by cases a.preset <;> decide
        obtain ⟨sail10, hstep9, hb10, hag10⟩ := step_cjLoop1 a.preset sail9 s9 e.base (loop1Off a.preset + 0x1e)
          hoff9 hev9 (ch_l1_1e a.preset) hb9 hag9' hpl9 him hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCjLoop1 := ⟨_, rfl⟩
        have hag10' : StateAgrees e.canRead sail10 s10 := hs10 ▸ hag10
        have ha9 : dataAccessesAt s9 iCjLoop1 = [] := rfl
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset) := by
          rw [hs10, cpuStep_cjLoop1, hs9_pc, BitVec.add_assoc]
          have hback : BitVec.ofNat 64 (loop1Off a.preset + 0x1e) + (-0x1e#64 : Addr) = BitVec.ofNat 64 (loop1Off a.preset) := by
            cases a.preset <;> decide
          rw [hback]
        have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10, cpuStep_cjLoop1, hs9_mem]
        have hs10_reg : ∀ r, s10.reg r = s9.reg r := fun r => hs10 ▸ cpuStep_cjLoop1_reg s9 r
        obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
          ih (idx + 1) (acc + withdrawalAmount m a idx) sail10 s10 (by omega) hstep (by omega) hb10 hag10' hs10_pc hs10_mem
            (by rw [hs10_reg, hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_reg,
              hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx1])
            (by rw [hs10_reg, hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_reg,
              hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2])
            (by rw [hs10_reg, hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_reg,
              hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx10])
            (by rw [hs10_reg, hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_reg,
              hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx11])
            (by rw [hs10_reg, hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_reg,
              hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx12])
            (by rw [hs10_reg, hs9_other (by decide), hs8_other (by decide), hs7_x13])
            (by rw [hs10_reg, hs9_other (by decide), hs8_x14])
            (by rw [hs10_reg, hs9_x15])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hs10_reg, hs9_other hne.2.2.2.2.2.2.2.2.2.1, hs8_other hne.2.2.2.2.2.2.2.2.1,
                hs7_other hne.2.2.2.2.2.2.2.1, hs6_reg, hs5_other hne.2.2.2.1, hs4_other hne.2.2.1,
                hs3_reg, hs2_other hne.2.2.1, hs1_reg]
              exact hpres0 r hr)
        have hw9 := cw_step (by rfl : instRet iCjLoop1 = false) hstep9 hs10 hag10' hw_r
        have hw8 := cw_step (by rfl : instRet iCaddi15_m1 = false) hstep8 hs9 hag9' hw9
        have hw7 := cw_step (by rfl : instRet iAddi14_40 = false) hstep7 hs8 hag8' hw8
        have hw6 := cw_step (by rfl : instRet iCmv13_6 = false) hstep6 hs7 hag7' hw7
        have hw5 := cw_step (by rfl : instRet iOv = false) hstep5 hs6 hag6' hw6
        have hw4 := cw_step (by rfl : instRet iAdd6_13_5 = false) hstep4 hs5 hag5' hw5
        have hw3 := cw_step (by rfl : instRet iLd5_14_24 = false) hstep3 hs4 hag4' hw4
        have hw2 := cw_step (by rfl : instRet iBne5_11 = false) hstep2 hs3 hag3' hw3
        have hw1 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep1 hs2 hag2' hw2
        have hw0 := cw_step (by rfl : instRet iCbeqz15 = false) hstep0 hs1 hag1' hw1
        simp only [withdrawalsLoopOutcome, hmatch, hstep, ↓reduceIte]
        refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, hr_out⟩
        · simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, hr_acc, loop1Accesses, hmatch, hstep]
        · simp [hr_len, loop1Steps, hmatch, hstep]; omega
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨rfl, hx2⟩
          · exact ⟨rfl, by rw [hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs7_other (by decide), hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact hr_evs ev hrest
      · have hcond_t : (s5.reg 6#5).toNat < (s5.reg 13#5).toNat := by rw [hlt_iff]; omega
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (tailOvOff a.preset) := by
          rw [hs6_pc_if, ite_eq_left hcond_t]
        obtain ⟨fSail, fCpu, tailEvs, hwT, hstT, hmemT, haccT, hlenT, hspT, hretT⟩ :=
          eval_tail_ov e a hpl him hra_even sail6 s6 hb6 hag6' hs6_pc hs6_mem
            (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx1])
            (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hs6_reg, hs5_other hne.2.2.2.1, hs4_other hne.2.2.1, hs3_reg, hs2_other hne.2.2.1, hs1_reg]
              exact hpres0 r hr)
        have hw5 := cw_step (by rfl : instRet iOv = false) hstep5 hs6 hag6' hwT
        have hw4 := cw_step (by rfl : instRet iAdd6_13_5 = false) hstep4 hs5 hag5' hw5
        have hw3 := cw_step (by rfl : instRet iLd5_14_24 = false) hstep3 hs4 hag4' hw4
        have hw2 := cw_step (by rfl : instRet iBne5_11 = false) hstep2 hs3 hag3' hw3
        have hw1 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep1 hs2 hag2' hw2
        have hw0 := cw_step (by rfl : instRet iCbeqz15 = false) hstep0 hs1 hag1' hw1
        simp only [withdrawalsLoopOutcome, hmatch, hstep, ↓reduceIte]
        refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hretT, hstT, hmemT⟩
        · simp [ha0, ha1, ha2, ha3, ha4, ha5, haccT, loop1Accesses, hmatch, hstep]
        · simp [hlenT, loop1Steps, hmatch, hstep]
        · intro ev hev; simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨rfl, hx2⟩
          · exact ⟨rfl, by rw [hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
          · exact hspT ev hrest
    · have hne_t : s2.reg 5#5 ≠ s2.reg 11#5 := by
        rw [hs2_x5, hs2_other (by decide), hs1_reg, hx11]
        intro heq
        have hto : (BitVec.ofNat 64 (withdrawalBuilderIndex m a idx)).toNat = (BitVec.ofNat 64 (builderIndexVal m a)).toNat :=
          congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwi_lt, Nat.mod_eq_of_lt hbidx_lt] at hto
        exact hmatch hto
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x18) := by
        rw [hs3, cpuStep_bne5_11, ite_eq_left hne_t, hs2_pc, BitVec.add_assoc]
        have h18 : BitVec.ofNat 64 (loop1Off a.preset + 6) + 0x12#64 =
            BitVec.ofNat 64 (loop1Off a.preset + 0x18) := by cases a.preset <;> decide
        rw [h18]
      have hoff3 : loop1Off a.preset + 0x18 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev3 : (loop1Off a.preset + 0x18) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_i_addi a.preset sail3 s3 e.base (loop1Off a.preset + 0x18)
        hoff3 hev3 _ (cw_l1_18 a.preset) (nrvc_l1_18 a.preset) 0x028#12 14#5 14#5 (dec_addi14_40 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iAddi14_40 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 iAddi14_40 = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x1c) := by
        rw [hs4, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x14 : s4.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by
        rw [hs4, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx14]
        have himm : (0x028#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 withdrawalMemBytes := rfl
        have hpn : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
          unfold withdrawalAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [himm]; dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, hpn]
      have hs4_other : ∀ {r : Reg}, r ≠ 14#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_addi]; rfl
        · rw [hs4, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      have hoff4 : loop1Off a.preset + 0x1c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev4 : (loop1Off a.preset + 0x1c) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_c_addi a.preset sail4 s4 e.base (loop1Off a.preset + 0x1c)
        hoff4 hev4 0x17fd#16 (ch_l1_1c a.preset) (by decide) 0x3f#6 15#5 (dec_caddi15_m1 sail4 hb4)
        hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCaddi15_m1 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iCaddi15_m1 = [] := rfl
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset + 0x1e) := by
        rw [hs5, cpuStep_caddi, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_caddi, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_x15 : s5.reg 15#5 = BitVec.ofNat 64 rem' := by
        rw [hs5, cpuStep_caddi, cpuPut_reg_eq _ (by decide), hs4_other (by decide), hs3_reg,
          hs2_other (by decide), hs1_reg, hx15]
        exact bitvec_sub_one_eq rem' hrem_lt
      have hs5_other : ∀ {r : Reg}, r ≠ 15#5 → s5.reg r = s4.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs5, cpuStep_caddi]; rfl
        · rw [hs5, cpuStep_caddi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl5 : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hpl
      have hoff5 : loop1Off a.preset + 0x1e + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hev5 : (loop1Off a.preset + 0x1e) % 2 = 0 := by cases a.preset <;> decide
      obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_cjLoop1 a.preset sail5 s5 e.base (loop1Off a.preset + 0x1e)
        hoff5 hev5 (ch_l1_1e a.preset) hb5 hag5' hpl5 him hs5_pc
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCjLoop1 := ⟨_, rfl⟩
      have hag6' : StateAgrees e.canRead sail6 s6 := hs6 ▸ hag6
      have ha5 : dataAccessesAt s5 iCjLoop1 = [] := rfl
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset) := by
        rw [hs6, cpuStep_cjLoop1, hs5_pc, BitVec.add_assoc]
        have hback : BitVec.ofNat 64 (loop1Off a.preset + 0x1e) + (-0x1e#64 : Addr) = BitVec.ofNat 64 (loop1Off a.preset) := by
          cases a.preset <;> decide
        rw [hback]
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_cjLoop1, hs5_mem]
      have hs6_reg : ∀ r, s6.reg r = s5.reg r := fun r => hs6 ▸ cpuStep_cjLoop1_reg s5 r
      obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
        ih (idx + 1) acc sail6 s6 (by omega) hacc_lt (by omega) hb6 hag6' hs6_pc hs6_mem
          (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx1])
          (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2])
          (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx10])
          (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx11])
          (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx12])
          (by rw [hs6_reg, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx13])
          (by rw [hs6_reg, hs5_other (by decide), hs4_x14])
          (by rw [hs6_reg, hs5_x15])
          (fun r hr => by
            have hne := lp64d_preserved_ne hr
            rw [hs6_reg, hs5_other hne.2.2.2.2.2.2.2.2.2.1, hs4_other hne.2.2.2.2.2.2.2.2.1,
              hs3_reg, hs2_other hne.2.2.1, hs1_reg]
            exact hpres0 r hr)
      have hw5 := cw_step (by rfl : instRet iCjLoop1 = false) hstep5 hs6 hag6' hw_r
      have hw4 := cw_step (by rfl : instRet iCaddi15_m1 = false) hstep4 hs5 hag5' hw5
      have hw3 := cw_step (by rfl : instRet iAddi14_40 = false) hstep3 hs4 hag4' hw4
      have hw2 := cw_step (by rfl : instRet iBne5_11 = false) hstep2 hs3 hag3' hw3
      have hw1 := cw_step (by rfl : instRet iLd5_14_32 = false) hstep1 hs2 hag2' hw2
      have hw0 := cw_step (by rfl : instRet iCbeqz15 = false) hstep0 hs1 hag1' hw1
      simp only [withdrawalsLoopOutcome, hmatch, ↓reduceIte]
      refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, hr_out⟩
      · simp [ha0, ha1, ha2, ha3, ha4, ha5, hr_acc, loop1Accesses, hmatch]
      · simp [hr_len, loop1Steps, hmatch]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨rfl, hx2⟩
        · exact ⟨rfl, by rw [hs1_reg, hx2]⟩
        · exact ⟨rfl, by rw [hs2_other (by decide), hs1_reg, hx2]⟩
        · exact ⟨rfl, by rw [hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
        · exact ⟨rfl, by rw [hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
        · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (by decide), hs1_reg, hx2]⟩
        · exact hr_evs ev hrest

/-! ## Top-Level Function Evaluation -/

theorem callee_trace_run (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs,
      (∀ pm ps evsTail, SailDWalk e.canRead 0 fSail fCpu pm ps evsTail →
        SailDWalk e.canRead 1 e.sail e.cpu pm ps (evs ++ evsTail)) ∧
      CalleeWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (twoPhaseOutcome m a = none →
        (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧ fCpu.mem = e.cpu.mem) ∧
      (∀ total, twoPhaseOutcome m a = some total →
        total < 2 ^ 64 ∧ (fCpu.reg 10#5).toNat = Status.OK ∧
        fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total)) := by
  obtain ⟨v, _, hvp, hvImg⟩ := hvar
  have htext : e.textBytes = fetchTextBytes a.preset := by rw [hvImg.2.1, hvp]
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hboard : ScalarBoard e.sail := (hvImg.2.2.2.2.1 ▸ hadm.board).1
  have hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hvImg.2.2.2.2.1 ▸ hadm.board).2
  have hag : StateAgrees e.canRead e.sail e.cpu := hvImg.2.2.2.1 ▸ hadm.view
  have hmem_m := hadm.memory
  have hmem_eq : e.cpu.mem = m := funext hmem_m
  have hrp := hadm.readPerm
  have hwp := hadm.writePerm
  have hst_al : a.state % 8 = 0 := hent.1
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hpart_al : partOffset m a % 8 = 0 := hent.2.2.1
  have hpart_fit : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) := hent.2.2.2.2.1
  have hbi_al : a.builderIndex % 8 = 0 := hent.2.2.2.2.2.1
  have hfit_bi : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have ho_al : a.out % 8 = 0 := hent.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hvImg.2.2.1]
  have hx10_0 : e.cpu.reg 10#5 = addr a.state := by
    have hlen : 0 < (argsList a).length := by simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList]
    have h := hadm.argRegs 0 hlen
    simpa [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, lp64dArgRegs] using h
  have hx11_0 : e.cpu.reg 11#5 = addr a.builderIndex := by
    have hlen : 1 < (argsList a).length := by simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList]
    have h := hadm.argRegs 1 hlen
    simpa [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, lp64dArgRegs] using h
  have hx12_0 : e.cpu.reg 12#5 = addr a.out := by
    have hlen : 2 < (argsList a).length := by simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList]
    have h := hadm.argRegs 2 hlen
    simpa [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, lp64dArgRegs] using h
  have hra_even : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat (fetchTextBytes a.preset) p := by
    intro p hp hw
    exact hadm.dataApart p hp (by simp [Contract.image, htext, hw])
  have hperm_bi : ∀ j < 8, e.canRead (addr a.builderIndex + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hrp _ (Or.inr (Or.inr (within_builder_idx a hfit_bi j hj)))
  have hwin_bi : RAMWindow (addr a.builderIndex) 8 := ramWindow8_of hfit_bi hram hperm_bi
  have hspan_bi : canReadSpan e.canRead (addr a.builderIndex) 8 = true := canReadSpan8_of hperm_bi
  have hperm_cnt : ∀ j < 8, e.canRead (addr (a.state + builderPendingWithdrawalsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hrp _ (Or.inl (within_state_field a hfit_st _ (state_cnt_fits a.preset) j hj))
  have hfit_cnt : Fits (a.state + builderPendingWithdrawalsCountOffset a.preset) 8 := by
    have := state_cnt_fits a.preset; unfold Fits at hfit_st ⊢; omega
  have hwin_cnt : RAMWindow (addr (a.state + builderPendingWithdrawalsCountOffset a.preset)) 8 :=
    ramWindow8_of hfit_cnt hram hperm_cnt
  have hspan_cnt : canReadSpan e.canRead (addr (a.state + builderPendingWithdrawalsCountOffset a.preset)) 8 = true :=
    canReadSpan8_of hperm_cnt
  have hal_cnt : (a.state + builderPendingWithdrawalsCountOffset a.preset) % 8 = 0 := by
    have hc : builderPendingWithdrawalsCountOffset a.preset % 8 = 0 := by cases a.preset <;> decide
    omega
  have hperm_off : ∀ j < 8, e.canRead (addr (a.state + builderPendingWithdrawalsOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hrp _ (Or.inl (within_state_field a hfit_st _ (state_off_fits a.preset) j hj))
  have hfit_off : Fits (a.state + builderPendingWithdrawalsOffset a.preset) 8 := by
    have := state_off_fits a.preset; unfold Fits at hfit_st ⊢; omega
  have hwin_off : RAMWindow (addr (a.state + builderPendingWithdrawalsOffset a.preset)) 8 :=
    ramWindow8_of hfit_off hram hperm_off
  have hspan_off : canReadSpan e.canRead (addr (a.state + builderPendingWithdrawalsOffset a.preset)) 8 = true :=
    canReadSpan8_of hperm_off
  have hal_off : (a.state + builderPendingWithdrawalsOffset a.preset) % 8 = 0 := by
    have ho : builderPendingWithdrawalsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
    omega
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hwp _ (within_out a hfit_out j hj)).1
  have hwin_o : RAMWindow (addr a.out) 8 := ramWindow8_of hfit_out hram hperm_o
  have hpc_lt : partCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  -- Step 0 (0x00): `c.ld a1, 0(a1)`
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_cldA1 a.preset e.sail e.cpu e.base 0
    (by cases a.preset <;> decide) (by decide) (ch_00 a.preset) hboard hag hpl him hpc0
    (hx11_0 ▸ hwin_bi) (hx11_0 ▸ aligned8_of hbi_al hfit_bi) (hx11_0 ▸ hspan_bi)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCldA1 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1 ▸ hag1
  have ha0 : dataAccessesAt e.cpu iCldA1 = [⟨false, addr a.builderIndex, 8⟩] := by simp [dataAccessesAt, hx11_0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1, cpuStep_cldA1, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_cldA1, cpuPut_mem, cpuAdvance_mem]
  have hs1_x11 : s1.reg 11#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs1, cpuStep_cldA1, cpuPut_reg_eq _ (by decide), hx11_0, hmem_eq, read64Mem_eq_u64At m hfit_bi]; rfl
  have hs1_other : ∀ {r : Reg}, r ≠ 11#5 → s1.reg r = e.cpu.reg r := by
    intro r hr; by_cases hr0 : r = 0#5
    · subst hr0; rw [hs1, cpuStep_cldA1]; rfl
    · rw [hs1, cpuStep_cldA1, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
  have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
  -- Step 1 (0x02): `c.li a3, 0`
  obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_c_li a.preset sail1 s1 e.base 2
    (by cases a.preset <;> decide) (by decide) 0x4681#16 (ch_02 a.preset) (by decide) 0#6 13#5
    (dec_cli13_0 sail1 hb1) hb1 hag1' hpl1 him hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCli13_0 := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead sail2 s2 := hs2 ▸ hag2
  have ha1 : dataAccessesAt s1 iCli13_0 = [] := rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2, cpuStep_cli, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_cli, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_x13 : s2.reg 13#5 = BitVec.ofNat 64 0 := by rw [hs2, cpuStep_cli, cpuPut_reg_eq _ (by decide)]; rfl
  have hs2_other : ∀ {r : Reg}, r ≠ 13#5 → s2.reg r = s1.reg r := by
    intro r hr; by_cases hr0 : r = 0#5
    · subst hr0; rw [hs2, cpuStep_cli]; rfl
    · rw [hs2, cpuStep_cli, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
  have hmain_walk : ∃ fSail fCpu evs, CalleeWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      match twoPhaseOutcome m a with
      | some total =>
        total < 2 ^ 64 ∧
        (fCpu.reg 10#5).toNat = Status.OK ∧
        fCpu.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 total)
      | none =>
        (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
        fCpu.mem = e.cpu.mem := by
    cases hp : a.preset
    · -- Mainnet prologue steps 2..10 (offsets 0x04..0x20)
      have hpl2 : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ (hp ▸ hpl)
      have him' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him
      have hpc2 : s2.pc = e.base + BitVec.ofNat 64 0x04 := hs2_pc
      obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_lui17 .mainnet sail2 s2 e.base 0x04
        (by decide) (by decide) mw_04 nrvc_m04 hb2 hag2' hpl2 him' hpc2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iLui17_29d := ⟨_, rfl⟩
      have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
      have ha2 : dataAccessesAt s2 iLui17_29d = [] := rfl
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by
        rw [hs3, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hs2_mem]
      have hs3_x17 : s3.reg 17#5 = 0x29d000#64 := by rw [hs3, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
      have hs3_other : ∀ {r : Reg}, r ≠ 17#5 → s3.reg r = s2.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs3, cpuStep_lui17]; rfl
        · rw [hs3, cpuStep_lui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl3 : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ (hp ▸ hpl)
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_i_addi .mainnet sail3 s3 e.base 0x08
        (by decide) (by decide) _ mw_08 nrvc_m08 0x718#12 17#5 17#5 (dec_addi17_718 sail3 hb3)
        hb3 hag3' hpl3 him' hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi17 0x718#12) := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 (iAddi17 0x718#12) = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by
        rw [hs4, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x17 : s4.reg 17#5 = BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset .mainnet) := by
        rw [hs4, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs3_x17]; decide
      have hs4_other : ∀ {r : Reg}, r ≠ 17#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_addi]; rfl
        · rw [hs4, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ (hp ▸ hpl)
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_c_add .mainnet sail4 s4 e.base 0x0c
        (by decide) (by decide) 0x98aa#16 mh_0c (by decide) 17#5 10#5 (dec_cadd17_10 sail4 hb4)
        hb4 hag4' hpl4 him' hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd17_10 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iCadd17_10 = [] := rfl
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by
        rw [hs5, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_x17 : s5.reg 17#5 = addr (a.state + builderPendingWithdrawalsCountOffset .mainnet) := by
        rw [hs5, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs4_x17, hs4_other (by decide),
          hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10_0]
        dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, Nat.add_comm]
      have hs5_other : ∀ {r : Reg}, r ≠ 17#5 → s5.reg r = s4.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs5, cpuStep_cadd]; rfl
        · rw [hs5, cpuStep_cadd, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl5 : CodePlaced .mainnet e.base s5.mem := hs5_mem ▸ (hp ▸ hpl)
      have hea_cnt' : s5.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
          addr (a.state + builderPendingWithdrawalsCountOffset .mainnet) := by
        rw [hs5_x17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_i_ld_off .mainnet sail5 s5 e.base 0x0e
        (by decide) (by decide) _ mw_0e nrvc_m0e 0#12 17#5 15#5 (dec_ld15_17 sail5 hb5)
        hb5 hag5' hpl5 him' hs5_pc (hea_cnt' ▸ (hp ▸ hwin_cnt))
        (hea_cnt' ▸ (hp ▸ aligned8_of hal_cnt hfit_cnt)) (hea_cnt' ▸ (hp ▸ hspan_cnt))
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLd15_17 := ⟨_, rfl⟩
      have hag6' : StateAgrees e.canRead sail6 s6 := hs6 ▸ hag6
      have ha5 : dataAccessesAt s5 iLd15_17 = [⟨false, addr (a.state + builderPendingWithdrawalsCountOffset .mainnet), 8⟩] := by
        rw [dataAccessesAt_ld, hea_cnt']
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x12 := by
        rw [hs6, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs5_mem]
      have hs6_x15 : s6.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
        rw [hs6, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs5_mem, hmem_eq, hea_cnt',
          read64Mem_eq_u64At m (hp ▸ hfit_cnt)]; rw [← hp]; rfl
      have hs6_other : ∀ {r : Reg}, r ≠ 15#5 → s6.reg r = s5.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs6, cpuStep_ld]; rfl
        · rw [hs6, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl6 : CodePlaced .mainnet e.base s6.mem := hs6_mem ▸ (hp ▸ hpl)
      obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_lui17 .mainnet sail6 s6 e.base 0x12
        (by decide) (by decide) mw_12 nrvc_m12 hb6 hag6' hpl6 him' hs6_pc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iLui17_29d := ⟨_, rfl⟩
      have hag7' : StateAgrees e.canRead sail7 s7 := hs7 ▸ hag7
      have ha6 : dataAccessesAt s6 iLui17_29d = [] := rfl
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x16 := by
        rw [hs7, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hs6_mem]
      have hs7_x17 : s7.reg 17#5 = 0x29d000#64 := by rw [hs7, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
      have hs7_other : ∀ {r : Reg}, r ≠ 17#5 → s7.reg r = s6.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs7, cpuStep_lui17]; rfl
        · rw [hs7, cpuStep_lui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl7 : CodePlaced .mainnet e.base s7.mem := hs7_mem ▸ (hp ▸ hpl)
      obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_i_addi .mainnet sail7 s7 e.base 0x16
        (by decide) (by decide) _ mw_16 nrvc_m16 0x710#12 17#5 17#5 (dec_addi17_710 sail7 hb7)
        hb7 hag7' hpl7 him' hs7_pc
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iAddi17 0x710#12) := ⟨_, rfl⟩
      have hag8' : StateAgrees e.canRead sail8 s8 := hs8 ▸ hag8
      have ha7 : dataAccessesAt s7 (iAddi17 0x710#12) = [] := rfl
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
        rw [hs8, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs7_mem]
      have hs8_x17 : s8.reg 17#5 = BitVec.ofNat 64 (builderPendingWithdrawalsOffset .mainnet) := by
        rw [hs8, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs7_x17]; decide
      have hs8_other : ∀ {r : Reg}, r ≠ 17#5 → s8.reg r = s7.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs8, cpuStep_addi]; rfl
        · rw [hs8, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl8 : CodePlaced .mainnet e.base s8.mem := hs8_mem ▸ (hp ▸ hpl)
      obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_c_add .mainnet sail8 s8 e.base 0x1a
        (by decide) (by decide) 0x98aa#16 mh_1a (by decide) 17#5 10#5 (dec_cadd17_10 sail8 hb8)
        hb8 hag8' hpl8 him' hs8_pc
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCadd17_10 := ⟨_, rfl⟩
      have hag9' : StateAgrees e.canRead sail9 s9 := hs9 ▸ hag9
      have ha8 : dataAccessesAt s8 iCadd17_10 = [] := rfl
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1c := by
        rw [hs9, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs8_mem]
      have hs9_x17 : s9.reg 17#5 = addr (a.state + builderPendingWithdrawalsOffset .mainnet) := by
        rw [hs9, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs8_x17, hs8_other (by decide),
          hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
          hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10_0]
        dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, Nat.add_comm]
      have hs9_other : ∀ {r : Reg}, r ≠ 17#5 → s9.reg r = s8.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs9, cpuStep_cadd]; rfl
        · rw [hs9, cpuStep_cadd, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl9 : CodePlaced .mainnet e.base s9.mem := hs9_mem ▸ (hp ▸ hpl)
      have hea_off' : s9.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
          addr (a.state + builderPendingWithdrawalsOffset .mainnet) := by
        rw [hs9_x17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      obtain ⟨sail10, hstep9, hb10, hag10⟩ := step_i_ld_off .mainnet sail9 s9 e.base 0x1c
        (by decide) (by decide) _ mw_1c nrvc_m1c 0#12 17#5 14#5 (dec_ld14_17 sail9 hb9)
        hb9 hag9' hpl9 him' hs9_pc (hea_off' ▸ (hp ▸ hwin_off))
        (hea_off' ▸ (hp ▸ aligned8_of hal_off hfit_off)) (hea_off' ▸ (hp ▸ hspan_off))
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iLd14_17 := ⟨_, rfl⟩
      have hag10' : StateAgrees e.canRead sail10 s10 := hs10 ▸ hag10
      have ha9 : dataAccessesAt s9 iLd14_17 = [⟨false, addr (a.state + builderPendingWithdrawalsOffset .mainnet), 8⟩] := by
        rw [dataAccessesAt_ld, hea_off']
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by
        rw [hs10, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs9_mem]
      have hs10_x14 : s10.reg 14#5 = BitVec.ofNat 64 (partOffset m a) := by
        rw [hs10, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs9_mem, hmem_eq, hea_off',
          read64Mem_eq_u64At m (hp ▸ hfit_off)]; rw [← hp]; rfl
      have hs10_other : ∀ {r : Reg}, r ≠ 14#5 → s10.reg r = s9.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs10, cpuStep_ld]; rfl
        · rw [hs10, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl10 : CodePlaced .mainnet e.base s10.mem := hs10_mem ▸ (hp ▸ hpl)
      obtain ⟨sail11, hstep10, hb11, hag11⟩ := step_c_add .mainnet sail10 s10 e.base 0x20
        (by decide) (by decide) 0x972a#16 mh_20 (by decide) 14#5 10#5 (dec_cadd14_10 sail10 hb10)
        hb10 hag10' hpl10 him' hs10_pc
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iCadd14_10 := ⟨_, rfl⟩
      have hag11' : StateAgrees e.canRead sail11 s11 := hs11 ▸ hag11
      have ha10 : dataAccessesAt s10 iCadd14_10 = [] := rfl
      have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset) := by
        rw [hs11, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs10_pc, hp, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs10_mem]
      have hs11_x14 : s11.reg 14#5 = addr (withdrawalAddr m a 0) := by
        rw [hs11, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs10_x14, hs10_other (by decide),
          hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide),
          hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide),
          hs1_other (by decide), hx10_0]
        unfold withdrawalAddr; dsimp only [addr, Lantern.Reference.addr]
        rw [Nat.mul_zero, Nat.add_zero, ← BitVec.ofNat_add, Nat.add_comm]
      have hs11_other : ∀ {r : Reg}, r ≠ 14#5 → s11.reg r = s10.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs11, cpuStep_cadd]; rfl
        · rw [hs11, cpuStep_cadd, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hag11_p : StateAgrees e.canRead sail11 s11 := hag11'
      obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
        eval_loop1 e m a hmem_eq hpl him hram hrp hfit_st hst_al hpart_al hpart_fit hfit_out ho_al hwin_o hdataApart hra_even
          (partCount m a) 0 0 sail11 s11 (Nat.zero_add _) (by decide) hpc_lt hb11 hag11_p hs11_pc hs11_mem
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10_0])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_x11])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx12_0])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_x13])
          hs11_x14
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_x15])
          (fun r hr => by
            have hne := lp64d_preserved_ne hr
            rw [hs11_other hne.2.2.2.2.2.2.2.2.1, hs10_other hne.2.2.2.2.2.2.2.2.1,
              hs9_other hne.2.2.2.2.2.2.2.2.2.2, hs8_other hne.2.2.2.2.2.2.2.2.2.2,
              hs7_other hne.2.2.2.2.2.2.2.2.2.2, hs6_other hne.2.2.2.2.2.2.2.2.2.1,
              hs5_other hne.2.2.2.2.2.2.2.2.2.2, hs4_other hne.2.2.2.2.2.2.2.2.2.2,
              hs3_other hne.2.2.2.2.2.2.2.2.2.2, hs2_other hne.2.2.2.2.2.2.2.1,
              hs1_other hne.2.2.2.2.2.1])
      rw [hp] at hr_acc hr_len hr_out
      have hw10 := cw_step (by rfl : instRet iCadd14_10 = false) hstep10 hs11 hag11' hw_r
      have hw9 := cw_step (by rfl : instRet iLd14_17 = false) hstep9 hs10 hag10' hw10
      have hw8 := cw_step (by rfl : instRet iCadd17_10 = false) hstep8 hs9 hag9' hw9
      have hw7 := cw_step (by rfl : instRet (iAddi17 0x710#12) = false) hstep7 hs8 hag8' hw8
      have hw6 := cw_step (by rfl : instRet iLui17_29d = false) hstep6 hs7 hag7' hw7
      have hw5 := cw_step (by rfl : instRet iLd15_17 = false) hstep5 hs6 hag6' hw6
      have hw4 := cw_step (by rfl : instRet iCadd17_10 = false) hstep4 hs5 hag5' hw5
      have hw3 := cw_step (by rfl : instRet (iAddi17 0x718#12) = false) hstep3 hs4 hag4' hw4
      have hw2 := cw_step (by rfl : instRet iLui17_29d = false) hstep2 hs3 hag3' hw3
      have hw1 := cw_step (by rfl : instRet iCli13_0 = false) hstep1 hs2 hag2' hw2
      have hw0 := cw_step (by rfl : instRet iCldA1 = false) hstep0 hs1 hag1' hw1
      refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, by
        unfold twoPhaseOutcome; rw [hp]
        cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
        | none => rw [h1] at hr_out; exact hr_out
        | some acc1 =>
          rw [h1] at hr_out; dsimp only at hr_out ⊢
          cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount .mainnet) <;>
            rw [h2] at hr_out <;> exact hr_out⟩
      · simp only [List.flatMap_cons, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, hr_acc]
        simp only [expectedAccesses, hp, List.cons_append, List.nil_append]
      · simp only [List.length_cons, hr_len, expectedSteps, hp]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, by rw [hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs10_other (by decide), hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact hr_evs ev hrest
    · -- Minimal prologue steps 2..10 (offsets 0x04..0x1c)
      have hpl2 : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ (hp ▸ hpl)
      have him' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him
      have hpc2 : s2.pc = e.base + BitVec.ofNat 64 0x04 := hs2_pc
      obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_clui17 sail2 s2 e.base 0x04
        (by decide) (by decide) nh_04 hb2 hag2' hpl2 him' hpc2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iClui17_3 := ⟨_, rfl⟩
      have hag3' : StateAgrees e.canRead sail3 s3 := hs3 ▸ hag3
      have ha2 : dataAccessesAt s2 iClui17_3 = [] := rfl
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x06 := by
        rw [hs3, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hs2_mem]
      have hs3_x17 : s3.reg 17#5 = 0x3000#64 := by rw [hs3, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
      have hs3_other : ∀ {r : Reg}, r ≠ 17#5 → s3.reg r = s2.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs3, cpuStep_clui17]; rfl
        · rw [hs3, cpuStep_clui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl3 : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ (hp ▸ hpl)
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_i_addi .minimal sail3 s3 e.base 0x06
        (by decide) (by decide) _ nw_06 nrvc_n06 0xd20#12 17#5 17#5 (dec_addi17_d20 sail3 hb3)
        hb3 hag3' hpl3 him' hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 (iAddi17 0xd20#12) := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4 ▸ hag4
      have ha3 : dataAccessesAt s3 (iAddi17 0xd20#12) = [] := rfl
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0a := by
        rw [hs4, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x17 : s4.reg 17#5 = BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset .minimal) := by
        rw [hs4, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs3_x17]; decide
      have hs4_other : ∀ {r : Reg}, r ≠ 17#5 → s4.reg r = s3.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs4, cpuStep_addi]; rfl
        · rw [hs4, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl4 : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ (hp ▸ hpl)
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_c_add .minimal sail4 s4 e.base 0x0a
        (by decide) (by decide) 0x98aa#16 nh_0a (by decide) 17#5 10#5 (dec_cadd17_10 sail4 hb4)
        hb4 hag4' hpl4 him' hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCadd17_10 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5 ▸ hag5
      have ha4 : dataAccessesAt s4 iCadd17_10 = [] := rfl
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0c := by
        rw [hs5, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_x17 : s5.reg 17#5 = addr (a.state + builderPendingWithdrawalsCountOffset .minimal) := by
        rw [hs5, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs4_x17, hs4_other (by decide),
          hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10_0]
        dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, Nat.add_comm]
      have hs5_other : ∀ {r : Reg}, r ≠ 17#5 → s5.reg r = s4.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs5, cpuStep_cadd]; rfl
        · rw [hs5, cpuStep_cadd, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl5 : CodePlaced .minimal e.base s5.mem := hs5_mem ▸ (hp ▸ hpl)
      have hea_cnt' : s5.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
          addr (a.state + builderPendingWithdrawalsCountOffset .minimal) := by
        rw [hs5_x17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_i_ld_off .minimal sail5 s5 e.base 0x0c
        (by decide) (by decide) _ nw_0c nrvc_n0c 0#12 17#5 15#5 (dec_ld15_17 sail5 hb5)
        hb5 hag5' hpl5 him' hs5_pc (hea_cnt' ▸ (hp ▸ hwin_cnt))
        (hea_cnt' ▸ (hp ▸ aligned8_of hal_cnt hfit_cnt)) (hea_cnt' ▸ (hp ▸ hspan_cnt))
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLd15_17 := ⟨_, rfl⟩
      have hag6' : StateAgrees e.canRead sail6 s6 := hs6 ▸ hag6
      have ha5 : dataAccessesAt s5 iLd15_17 = [⟨false, addr (a.state + builderPendingWithdrawalsCountOffset .minimal), 8⟩] := by
        rw [dataAccessesAt_ld, hea_cnt']
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x10 := by
        rw [hs6, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs5_mem]
      have hs6_x15 : s6.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
        rw [hs6, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs5_mem, hmem_eq, hea_cnt',
          read64Mem_eq_u64At m (hp ▸ hfit_cnt)]; rw [← hp]; rfl
      have hs6_other : ∀ {r : Reg}, r ≠ 15#5 → s6.reg r = s5.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs6, cpuStep_ld]; rfl
        · rw [hs6, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl6 : CodePlaced .minimal e.base s6.mem := hs6_mem ▸ (hp ▸ hpl)
      obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_clui17 sail6 s6 e.base 0x10
        (by decide) (by decide) nh_10 hb6 hag6' hpl6 him' hs6_pc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iClui17_3 := ⟨_, rfl⟩
      have hag7' : StateAgrees e.canRead sail7 s7 := hs7 ▸ hag7
      have ha6 : dataAccessesAt s6 iClui17_3 = [] := rfl
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x12 := by
        rw [hs7, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hs6_mem]
      have hs7_x17 : s7.reg 17#5 = 0x3000#64 := by rw [hs7, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
      have hs7_other : ∀ {r : Reg}, r ≠ 17#5 → s7.reg r = s6.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs7, cpuStep_clui17]; rfl
        · rw [hs7, cpuStep_clui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl7 : CodePlaced .minimal e.base s7.mem := hs7_mem ▸ (hp ▸ hpl)
      obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_i_addi .minimal sail7 s7 e.base 0x12
        (by decide) (by decide) _ nw_12 nrvc_n12 0xd18#12 17#5 17#5 (dec_addi17_d18 sail7 hb7)
        hb7 hag7' hpl7 him' hs7_pc
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 (iAddi17 0xd18#12) := ⟨_, rfl⟩
      have hag8' : StateAgrees e.canRead sail8 s8 := hs8 ▸ hag8
      have ha7 : dataAccessesAt s7 (iAddi17 0xd18#12) = [] := rfl
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x16 := by
        rw [hs8, cpuStep_addi, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_addi, cpuPut_mem, cpuAdvance_mem, hs7_mem]
      have hs8_x17 : s8.reg 17#5 = BitVec.ofNat 64 (builderPendingWithdrawalsOffset .minimal) := by
        rw [hs8, cpuStep_addi, cpuPut_reg_eq _ (by decide), hs7_x17]; decide
      have hs8_other : ∀ {r : Reg}, r ≠ 17#5 → s8.reg r = s7.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs8, cpuStep_addi]; rfl
        · rw [hs8, cpuStep_addi, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl8 : CodePlaced .minimal e.base s8.mem := hs8_mem ▸ (hp ▸ hpl)
      obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_c_add .minimal sail8 s8 e.base 0x16
        (by decide) (by decide) 0x98aa#16 nh_16 (by decide) 17#5 10#5 (dec_cadd17_10 sail8 hb8)
        hb8 hag8' hpl8 him' hs8_pc
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCadd17_10 := ⟨_, rfl⟩
      have hag9' : StateAgrees e.canRead sail9 s9 := hs9 ▸ hag9
      have ha8 : dataAccessesAt s8 iCadd17_10 = [] := rfl
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x18 := by
        rw [hs9, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs8_mem]
      have hs9_x17 : s9.reg 17#5 = addr (a.state + builderPendingWithdrawalsOffset .minimal) := by
        rw [hs9, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs8_x17, hs8_other (by decide),
          hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
          hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10_0]
        dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add, Nat.add_comm]
      have hs9_other : ∀ {r : Reg}, r ≠ 17#5 → s9.reg r = s8.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs9, cpuStep_cadd]; rfl
        · rw [hs9, cpuStep_cadd, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl9 : CodePlaced .minimal e.base s9.mem := hs9_mem ▸ (hp ▸ hpl)
      have hea_off' : s9.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
          addr (a.state + builderPendingWithdrawalsOffset .minimal) := by
        rw [hs9_x17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      obtain ⟨sail10, hstep9, hb10, hag10⟩ := step_i_ld_off .minimal sail9 s9 e.base 0x18
        (by decide) (by decide) _ nw_18 nrvc_n18 0#12 17#5 14#5 (dec_ld14_17 sail9 hb9)
        hb9 hag9' hpl9 him' hs9_pc (hea_off' ▸ (hp ▸ hwin_off))
        (hea_off' ▸ (hp ▸ aligned8_of hal_off hfit_off)) (hea_off' ▸ (hp ▸ hspan_off))
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iLd14_17 := ⟨_, rfl⟩
      have hag10' : StateAgrees e.canRead sail10 s10 := hs10 ▸ hag10
      have ha9 : dataAccessesAt s9 iLd14_17 = [⟨false, addr (a.state + builderPendingWithdrawalsOffset .minimal), 8⟩] := by
        rw [dataAccessesAt_ld, hea_off']
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x1c := by
        rw [hs10, cpuStep_ld, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10, cpuStep_ld, cpuPut_mem, cpuAdvance_mem, hs9_mem]
      have hs10_x14 : s10.reg 14#5 = BitVec.ofNat 64 (partOffset m a) := by
        rw [hs10, cpuStep_ld, cpuPut_reg_eq _ (by decide), hs9_mem, hmem_eq, hea_off',
          read64Mem_eq_u64At m (hp ▸ hfit_off)]; rw [← hp]; rfl
      have hs10_other : ∀ {r : Reg}, r ≠ 14#5 → s10.reg r = s9.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs10, cpuStep_ld]; rfl
        · rw [hs10, cpuStep_ld, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hpl10 : CodePlaced .minimal e.base s10.mem := hs10_mem ▸ (hp ▸ hpl)
      obtain ⟨sail11, hstep10, hb11, hag11⟩ := step_c_add .minimal sail10 s10 e.base 0x1c
        (by decide) (by decide) 0x972a#16 nh_1c (by decide) 14#5 10#5 (dec_cadd14_10 sail10 hb10)
        hb10 hag10' hpl10 him' hs10_pc
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iCadd14_10 := ⟨_, rfl⟩
      have hag11' : StateAgrees e.canRead sail11 s11 := hs11 ▸ hag11
      have ha10 : dataAccessesAt s10 iCadd14_10 = [] := rfl
      have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (loop1Off a.preset) := by
        rw [hs11, cpuStep_cadd, cpuPut_pc, cpuAdvance_pc, hs10_pc, hp, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11, cpuStep_cadd, cpuPut_mem, cpuAdvance_mem, hs10_mem]
      have hs11_x14 : s11.reg 14#5 = addr (withdrawalAddr m a 0) := by
        rw [hs11, cpuStep_cadd, cpuPut_reg_eq _ (by decide), hs10_x14, hs10_other (by decide),
          hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide),
          hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide),
          hs1_other (by decide), hx10_0]
        unfold withdrawalAddr; dsimp only [addr, Lantern.Reference.addr]
        rw [Nat.mul_zero, Nat.add_zero, ← BitVec.ofNat_add, Nat.add_comm]
      have hs11_other : ∀ {r : Reg}, r ≠ 14#5 → s11.reg r = s10.reg r := by
        intro r hr; by_cases hr0 : r = 0#5
        · subst hr0; rw [hs11, cpuStep_cadd]; rfl
        · rw [hs11, cpuStep_cadd, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
      have hag11_p : StateAgrees e.canRead sail11 s11 := hag11'
      obtain ⟨fSail, fCpu, restEvs, hw_r, hr_acc, hr_len, hr_evs, hr_ret, hr_out⟩ :=
        eval_loop1 e m a hmem_eq hpl him hram hrp hfit_st hst_al hpart_al hpart_fit hfit_out ho_al hwin_o hdataApart hra_even
          (partCount m a) 0 0 sail11 s11 (Nat.zero_add _) (by decide) hpc_lt hb11 hag11_p hs11_pc hs11_mem
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10_0])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_x11])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx12_0])
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
            hs3_other (by decide), hs2_x13])
          hs11_x14
          (by rw [hs11_other (by decide), hs10_other (by decide), hs9_other (by decide), hs8_other (by decide),
            hs7_other (by decide), hs6_x15])
          (fun r hr => by
            have hne := lp64d_preserved_ne hr
            rw [hs11_other hne.2.2.2.2.2.2.2.2.1, hs10_other hne.2.2.2.2.2.2.2.2.1,
              hs9_other hne.2.2.2.2.2.2.2.2.2.2, hs8_other hne.2.2.2.2.2.2.2.2.2.2,
              hs7_other hne.2.2.2.2.2.2.2.2.2.2, hs6_other hne.2.2.2.2.2.2.2.2.2.1,
              hs5_other hne.2.2.2.2.2.2.2.2.2.2, hs4_other hne.2.2.2.2.2.2.2.2.2.2,
              hs3_other hne.2.2.2.2.2.2.2.2.2.2, hs2_other hne.2.2.2.2.2.2.2.1,
              hs1_other hne.2.2.2.2.2.1])
      rw [hp] at hr_acc hr_len hr_out
      have hw10 := cw_step (by rfl : instRet iCadd14_10 = false) hstep10 hs11 hag11' hw_r
      have hw9 := cw_step (by rfl : instRet iLd14_17 = false) hstep9 hs10 hag10' hw10
      have hw8 := cw_step (by rfl : instRet iCadd17_10 = false) hstep8 hs9 hag9' hw9
      have hw7 := cw_step (by rfl : instRet (iAddi17 0xd18#12) = false) hstep7 hs8 hag8' hw8
      have hw6 := cw_step (by rfl : instRet iClui17_3 = false) hstep6 hs7 hag7' hw7
      have hw5 := cw_step (by rfl : instRet iLd15_17 = false) hstep5 hs6 hag6' hw6
      have hw4 := cw_step (by rfl : instRet iCadd17_10 = false) hstep4 hs5 hag5' hw5
      have hw3 := cw_step (by rfl : instRet (iAddi17 0xd20#12) = false) hstep3 hs4 hag4' hw4
      have hw2 := cw_step (by rfl : instRet iClui17_3 = false) hstep2 hs3 hag3' hw3
      have hw1 := cw_step (by rfl : instRet iCli13_0 = false) hstep1 hs2 hag2' hw2
      have hw0 := cw_step (by rfl : instRet iCldA1 = false) hstep0 hs1 hag1' hw1
      refine ⟨fSail, fCpu, _, hw0, ?_, ?_, ?_, hr_ret, by
        unfold twoPhaseOutcome; rw [hp]
        cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
        | none => rw [h1] at hr_out; exact hr_out
        | some acc1 =>
          rw [h1] at hr_out; dsimp only at hr_out ⊢
          cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount .minimal) <;>
            rw [h2] at hr_out <;> exact hr_out⟩
      · simp only [List.flatMap_cons, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, hr_acc]
        simp only [expectedAccesses, hp, List.cons_append, List.nil_append]
      · simp only [List.length_cons, hr_len, expectedSteps, hp]; omega
      · intro ev hev; simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, by rw [hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact ⟨rfl, by rw [hs10_other (by decide), hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
        · exact hr_evs ev hrest
  obtain ⟨fSail, fCpu, evs, hwalk, hacc_eq, hlen_eq, hevs_all, hret, hout⟩ := hmain_walk
  refine ⟨fSail, fCpu, evs, fun pm ps evsTail hTail => hwalk.toSailDWalk pm ps evsTail hTail,
    hwalk, hacc_eq, hlen_eq, hevs_all, hret, ?_, ?_⟩
  · intro hnone; rw [hnone] at hout; exact hout
  · intro total hsome; rw [hsome] at hout; exact hout

private theorem loop1_public_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hoff_eq : partOffset m₁ a = partOffset m₂ a)
    (hbidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hwi_eq : ∀ idx < partCount m₁ a, withdrawalBuilderIndex m₁ a idx = withdrawalBuilderIndex m₂ a idx)
    (hwa_eq : ∀ idx < partCount m₁ a, withdrawalAmount m₁ a idx = withdrawalAmount m₂ a idx) :
    ∀ rem acc idx, idx + rem = partCount m₁ a →
      loop1Accesses m₁ a acc idx rem = loop1Accesses m₂ a acc idx rem ∧
      loop1Steps m₁ a acc idx rem = loop1Steps m₂ a acc idx rem ∧
      withdrawalsLoopOutcome m₁ a acc idx rem = withdrawalsLoopOutcome m₂ a acc idx rem := by
  intro rem; induction rem with
  | zero => intro acc idx _; simp [loop1Accesses, loop1Steps, withdrawalsLoopOutcome]
  | succ rem' ih =>
    intro acc idx hsum
    have hidx : idx < partCount m₁ a := by omega
    have hadr : withdrawalAddr m₁ a idx = withdrawalAddr m₂ a idx := by unfold withdrawalAddr; rw [hoff_eq]
    simp only [loop1Accesses, loop1Steps, withdrawalsLoopOutcome]
    rw [hwi_eq idx hidx, hbidx_eq, hwa_eq idx hidx, hadr]
    by_cases hm : withdrawalBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hst : acc + withdrawalAmount m₂ a idx < 2 ^ 64
      · simp only [hst, ↓reduceIte]
        obtain ⟨iA, iS, iO⟩ := ih (acc + withdrawalAmount m₂ a idx) (idx + 1) (by omega)
        exact ⟨by rw [iA], by rw [iS], iO⟩
      · simp only [hst, ↓reduceIte, and_self]
    · simp only [hm, ↓reduceIte]
      obtain ⟨iA, iS, iO⟩ := ih acc (idx + 1) (by omega)
      exact ⟨by rw [iA], by rw [iS], iO⟩

private theorem loop2Accesses_public_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hbidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hpi_eq : ∀ idx < paymentsCount a.preset, paymentBuilderIndex m₁ a idx = paymentBuilderIndex m₂ a idx)
    (hpa_eq : ∀ idx < paymentsCount a.preset, paymentAmount m₁ a idx = paymentAmount m₂ a idx) :
    ∀ rem acc idx, idx + (rem + 1) ≤ paymentsCount a.preset →
      loop2Accesses m₁ a acc idx rem = loop2Accesses m₂ a acc idx rem := by
  intro rem; induction rem with
  | zero =>
    intro acc idx hsum
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses]
    rw [hpi_eq idx hidx, hbidx_eq]
  | succ rem' ih =>
    intro acc idx hsum
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses]
    rw [hpi_eq idx hidx, hbidx_eq, hpa_eq idx hidx]
    by_cases hm : paymentBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hst : acc + paymentAmount m₂ a idx < 2 ^ 64
      · simp only [hst, ↓reduceIte]
        exact congrArg (fun xs => _ :: _ :: xs) (ih (acc + paymentAmount m₂ a idx) (idx + 1) (by omega))
      · simp only [hst, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact congrArg (_ :: ·) (ih acc (idx + 1) (by omega))

private theorem loop2Steps_public_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hbidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hpi_eq : ∀ idx < paymentsCount a.preset, paymentBuilderIndex m₁ a idx = paymentBuilderIndex m₂ a idx)
    (hpa_eq : ∀ idx < paymentsCount a.preset, paymentAmount m₁ a idx = paymentAmount m₂ a idx) :
    ∀ rem acc idx, idx + (rem + 1) ≤ paymentsCount a.preset →
      loop2Steps m₁ a acc idx rem = loop2Steps m₂ a acc idx rem := by
  intro rem; induction rem with
  | zero =>
    intro acc idx hsum
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Steps]
    rw [hpi_eq idx hidx, hbidx_eq, hpa_eq idx hidx]
  | succ rem' ih =>
    intro acc idx hsum
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Steps]
    rw [hpi_eq idx hidx, hbidx_eq, hpa_eq idx hidx]
    by_cases hm : paymentBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hst : acc + paymentAmount m₂ a idx < 2 ^ 64
      · simp only [hst, ↓reduceIte]
        exact congrArg (9 + ·) (ih (acc + paymentAmount m₂ a idx) (idx + 1) (by omega))
      · simp only [hst, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact congrArg (5 + ·) (ih acc (idx + 1) (by omega))

private theorem paymentsLoopOutcome_public_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hbidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hpi_eq : ∀ idx < paymentsCount a.preset, paymentBuilderIndex m₁ a idx = paymentBuilderIndex m₂ a idx)
    (hpa_eq : ∀ idx < paymentsCount a.preset, paymentAmount m₁ a idx = paymentAmount m₂ a idx) :
    ∀ rem acc idx, idx + rem ≤ paymentsCount a.preset →
      paymentsLoopOutcome m₁ a acc idx rem = paymentsLoopOutcome m₂ a acc idx rem := by
  intro rem; induction rem with
  | zero => intro acc idx _; rfl
  | succ rem' ih =>
    intro acc idx hsum
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [paymentsLoopOutcome]
    rw [hpi_eq idx hidx, hbidx_eq, hpa_eq idx hidx]
    by_cases hm : paymentBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hst : acc + paymentAmount m₂ a idx < 2 ^ 64
      · simp only [hst, ↓reduceIte]
        exact ih (acc + paymentAmount m₂ a idx) (idx + 1) (by omega)
      · simp only [hst, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact ih acc (idx + 1) (by omega)


theorem full_pub_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedAccesses m₁ a = expectedAccesses m₂ a ∧
    expectedSteps m₁ a = expectedSteps m₂ a ∧
    twoPhaseOutcome m₁ a = twoPhaseOutcome m₂ a := by
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
  have hfit_part : Fits (a.state + partOffset m₁ a) (withdrawalMemBytes * partCount m₁ a) := hent1.2.2.2.2.1
  have hfit_bi : Fits a.builderIndex 8 := hent1.2.2.2.2.2.2.1
  have hbidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree_within m₁ m₂ a.builderIndex hfit_bi; intro j hj
    exact hagree _ (Or.inr (Or.inr (within_builder_idx a hfit_bi j hj)))
  have hcnt_eq : partCount m₁ a = partCount m₂ a := by
    apply u64At_eq_of_agree_within m₁ m₂ (a.state + builderPendingWithdrawalsCountOffset a.preset)
      (fits_state_field a hfit_st _ (state_cnt_fits a.preset)); intro j hj
    exact hagree _ (Or.inl (within_state_field a hfit_st _ (state_cnt_fits a.preset) j hj))
  have hoff_eq : partOffset m₁ a = partOffset m₂ a := by
    apply u64At_eq_of_agree_within m₁ m₂ (a.state + builderPendingWithdrawalsOffset a.preset)
      (fits_state_field a hfit_st _ (state_off_fits a.preset)); intro j hj
    exact hagree _ (Or.inl (within_state_field a hfit_st _ (state_off_fits a.preset) j hj))
  have hwi_eq : ∀ idx < partCount m₁ a,
      withdrawalBuilderIndex m₁ a idx = withdrawalBuilderIndex m₂ a idx := by
    intro idx hidx
    unfold withdrawalBuilderIndex withdrawalAddr; rw [← hoff_eq]
    apply u64At_eq_of_agree_within m₁ m₂ (withdrawalAddr m₁ a idx + withdrawalBuilderIndexOffset)
      (fits_withdrawal_field m₁ a hfit_part hidx (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide)); intro j hj
    exact hagree _ (Or.inr (Or.inl (within_withdrawal_field m₁ a hfit_part hidx
      (by unfold withdrawalBuilderIndexOffset withdrawalMemBytes; decide) j hj)))
  have hwa_eq : ∀ idx < partCount m₁ a,
      withdrawalAmount m₁ a idx = withdrawalAmount m₂ a idx := by
    intro idx hidx
    unfold withdrawalAmount withdrawalAddr; rw [← hoff_eq]
    apply u64At_eq_of_agree_within m₁ m₂ (withdrawalAddr m₁ a idx + withdrawalAmountOffset)
      (fits_withdrawal_field m₁ a hfit_part hidx (by unfold withdrawalAmountOffset withdrawalMemBytes; decide)); intro j hj
    exact hagree _ (Or.inr (Or.inl (within_withdrawal_field m₁ a hfit_part hidx
      (by unfold withdrawalAmountOffset withdrawalMemBytes; decide) j hj)))
  have hpi_eq : ∀ idx < paymentsCount a.preset,
      paymentBuilderIndex m₁ a idx = paymentBuilderIndex m₂ a idx := by
    intro idx hidx
    apply u64At_eq_of_agree_within m₁ m₂ (paymentAddr a idx + paymentBuilderIndexOffset)
      (fits_payment_field a hfit_st hidx (by unfold paymentBuilderIndexOffset paymentMemBytes; decide)); intro j hj
    exact hagree _ (Or.inl (within_payment_field a hfit_st hidx
      (by unfold paymentBuilderIndexOffset paymentMemBytes; decide) j hj))
  have hpa_eq : ∀ idx < paymentsCount a.preset,
      paymentAmount m₁ a idx = paymentAmount m₂ a idx := by
    intro idx hidx
    apply u64At_eq_of_agree_within m₁ m₂ (paymentAddr a idx + paymentAmountOffset)
      (fits_payment_field a hfit_st hidx (by unfold paymentAmountOffset paymentMemBytes; decide)); intro j hj
    exact hagree _ (Or.inl (within_payment_field a hfit_st hidx
      (by unfold paymentAmountOffset paymentMemBytes; decide) j hj))
  have hl1_eq := loop1_public_eq m₁ m₂ a hoff_eq hbidx_eq hwi_eq hwa_eq
  have hl2A_eq := loop2Accesses_public_eq m₁ m₂ a hbidx_eq hpi_eq hpa_eq
  have hl2S_eq := loop2Steps_public_eq m₁ m₂ a hbidx_eq hpi_eq hpa_eq
  have hl2O_eq := paymentsLoopOutcome_public_eq m₁ m₂ a hbidx_eq hpi_eq hpa_eq
  obtain ⟨hl1A, hl1S, hl1O⟩ := hl1_eq (partCount m₁ a) 0 0 (Nat.zero_add _)
  refine ⟨?_, ?_, ?_⟩
  · unfold expectedAccesses
    rw [← hcnt_eq, hl1A, hl1O]
    cases withdrawalsLoopOutcome m₂ a 0 0 (partCount m₁ a) with
    | none => rfl
    | some acc1 =>
      dsimp only
      have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
      have hl2A := hl2A_eq (paymentsCount a.preset - 1) acc1 0 (by omega)
      have hl2O := hl2O_eq (paymentsCount a.preset) acc1 0 (by omega)
      rw [hl2A, hl2O]
  · unfold expectedSteps
    rw [← hcnt_eq, hl1S, hl1O]
    cases withdrawalsLoopOutcome m₂ a 0 0 (partCount m₁ a) with
    | none => rfl
    | some acc1 =>
      dsimp only
      have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
      have hl2S := hl2S_eq (paymentsCount a.preset - 1) acc1 0 (by omega)
      have hl2O := hl2O_eq (paymentsCount a.preset) acc1 0 (by omega)
      rw [hl2S, hl2O]
  · unfold twoPhaseOutcome
    rw [← hcnt_eq, hl1O]
    cases withdrawalsLoopOutcome m₂ a 0 0 (partCount m₁ a) with
    | none => rfl
    | some acc1 =>
      dsimp only
      exact hl2O_eq (paymentsCount a.preset) acc1 0 (by omega)

theorem expectedSteps_out_irrel (m : Lantern.Reference.Memory) (a₁ a₂ : Args)
    (hp : a₁.preset = a₂.preset) (hs : a₁.state = a₂.state) (hb : a₁.builderIndex = a₂.builderIndex) :
    expectedSteps m a₁ = expectedSteps m a₂ := by
  cases a₁ with | mk p1 s1 b1 o1 =>
  cases a₂ with | mk p2 s2 b2 o2 =>
  dsimp at hp hs hb; subst hp; subst hs; subst hb
  have h1 : ∀ rem acc idx,
      withdrawalsLoopOutcome m ⟨p1, s1, b1, o1⟩ acc idx rem =
        withdrawalsLoopOutcome m ⟨p1, s1, b1, o2⟩ acc idx rem ∧
      loop1Steps m ⟨p1, s1, b1, o1⟩ acc idx rem =
        loop1Steps m ⟨p1, s1, b1, o2⟩ acc idx rem := by
    intro rem; induction rem with
    | zero => intro _ _; exact ⟨rfl, rfl⟩
    | succ rem ih =>
      intro acc idx
      have hbi : builderIndexVal m ⟨p1, s1, b1, o1⟩ = builderIndexVal m ⟨p1, s1, b1, o2⟩ := rfl
      have hwi : withdrawalBuilderIndex m ⟨p1, s1, b1, o1⟩ idx = withdrawalBuilderIndex m ⟨p1, s1, b1, o2⟩ idx := rfl
      have hwa : withdrawalAmount m ⟨p1, s1, b1, o1⟩ idx = withdrawalAmount m ⟨p1, s1, b1, o2⟩ idx := rfl
      dsimp only [withdrawalsLoopOutcome, loop1Steps]
      rw [hbi, hwi, hwa]
      split
      · split
        · obtain ⟨ha, hb⟩ := ih (acc + withdrawalAmount m ⟨p1, s1, b1, o2⟩ idx) (idx + 1)
          exact ⟨ha, by rw [hb]⟩
        · exact ⟨rfl, rfl⟩
      · obtain ⟨ha, hb⟩ := ih acc (idx + 1)
        exact ⟨ha, by rw [hb]⟩
  have h2 : ∀ rem acc idx,
      paymentsLoopOutcome m ⟨p1, s1, b1, o1⟩ acc idx rem =
        paymentsLoopOutcome m ⟨p1, s1, b1, o2⟩ acc idx rem ∧
      loop2Steps m ⟨p1, s1, b1, o1⟩ acc idx rem =
        loop2Steps m ⟨p1, s1, b1, o2⟩ acc idx rem := by
    intro rem; induction rem with
    | zero =>
      intro acc idx
      have hbi : builderIndexVal m ⟨p1, s1, b1, o1⟩ = builderIndexVal m ⟨p1, s1, b1, o2⟩ := rfl
      have hpi : paymentBuilderIndex m ⟨p1, s1, b1, o1⟩ idx = paymentBuilderIndex m ⟨p1, s1, b1, o2⟩ idx := rfl
      have hpa : paymentAmount m ⟨p1, s1, b1, o1⟩ idx = paymentAmount m ⟨p1, s1, b1, o2⟩ idx := rfl
      dsimp only [paymentsLoopOutcome, loop2Steps]
      rw [hbi, hpi, hpa]
      refine ⟨rfl, ?_⟩
      split
      · split <;> rfl
      · rfl
    | succ rem ih =>
      intro acc idx
      have hbi : builderIndexVal m ⟨p1, s1, b1, o1⟩ = builderIndexVal m ⟨p1, s1, b1, o2⟩ := rfl
      have hpi : paymentBuilderIndex m ⟨p1, s1, b1, o1⟩ idx = paymentBuilderIndex m ⟨p1, s1, b1, o2⟩ idx := rfl
      have hpa : paymentAmount m ⟨p1, s1, b1, o1⟩ idx = paymentAmount m ⟨p1, s1, b1, o2⟩ idx := rfl
      dsimp only [paymentsLoopOutcome, loop2Steps]
      rw [hbi, hpi, hpa]
      split
      · split
        · obtain ⟨ha, hb⟩ := ih (acc + paymentAmount m ⟨p1, s1, b1, o2⟩ idx) (idx + 1)
          exact ⟨ha, by rw [hb]⟩
        · exact ⟨rfl, rfl⟩
      · obtain ⟨ha, hb⟩ := ih acc (idx + 1)
        exact ⟨ha, by rw [hb]⟩
  have hpc : partCount m ⟨p1, s1, b1, o1⟩ = partCount m ⟨p1, s1, b1, o2⟩ := rfl
  obtain ⟨hw_o, hw_s⟩ := h1 (partCount m ⟨p1, s1, b1, o2⟩) 0 0
  dsimp only [expectedSteps]
  rw [hpc, hw_o, hw_s]
  cases withdrawalsLoopOutcome m ⟨p1, s1, b1, o2⟩ 0 0 (partCount m ⟨p1, s1, b1, o2⟩) with
  | none => rfl
  | some acc1 =>
    dsimp only
    obtain ⟨hp_o, _⟩ := h2 (paymentsCount p1) acc1 0
    obtain ⟨_, hp_s⟩ := h2 (paymentsCount p1 - 1) acc1 0
    rw [hp_o, hp_s]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.CalleeTrace
