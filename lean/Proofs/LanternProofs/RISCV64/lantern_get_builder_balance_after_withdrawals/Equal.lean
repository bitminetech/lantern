import LanternReference.GetBuilderBalanceAfterWithdrawals
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_builder_balance_after_withdrawalsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_get_builder_balance_after_withdrawals`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetBuilderBalanceAfterWithdrawals.spec` (backed by
`EthLib.Consensus.Transition.Withdrawals.getBuilderBalanceAfterWithdrawals`)
across `.mainnet` and `.minimal` presets (`gloas` fork) on RISC-V (`linux` and `macos`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_builder_balance_after_withdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_builder_balance_after_withdrawals
open Lantern.Reference
open Lantern.Reference.GetBuilderBalanceAfterWithdrawals
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetBuilderBalanceAfterWithdrawals.spec
abbrev argsList := Lantern.Reference.GetBuilderBalanceAfterWithdrawals.argsList

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 128
  | .minimal => 124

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
      if i = 0x20 then 0x63 else if i = 0x21 then 0x7e else if i = 0x22 then 0x07 else if i = 0x23 then 0x05
      else if i = 0x40 then 0x63 else if i = 0x41 then 0x01 else if i = 0x42 then 0x08 else if i = 0x43 then 0x02
      else if i = 0x48 then 0x63 else if i = 0x49 then 0x19 else if i = 0x4a then 0xe3 else if i = 0x4b then 0x00
      else if i = 0x54 then 0x63 else if i = 0x55 then 0xe2 else if i = 0x56 then 0x53 else if i = 0x57 then 0x02
      else if i = 0x60 then 0xc5 else if i = 0x61 then 0xb7
      else if i = 0x6a then 0x63 else if i = 0x6b then 0x73 else if i = 0x6c then 0x53 else if i = 0x6d then 0x00
      else raw
    | .minimal =>
      if i = 0x1c then 0x63 else if i = 0x1d then 0x7e else if i = 0x1e then 0x07 else if i = 0x1f then 0x05
      else if i = 0x3c then 0x63 else if i = 0x3d then 0x01 else if i = 0x3e then 0x08 else if i = 0x3f then 0x02
      else if i = 0x44 then 0x63 else if i = 0x45 then 0x19 else if i = 0x46 then 0xe3 else if i = 0x47 then 0x00
      else if i = 0x50 then 0x63 else if i = 0x51 then 0xe2 else if i = 0x52 then 0x53 else if i = 0x53 then 0x02
      else if i = 0x5c then 0xc5 else if i = 0x5d then 0xb7
      else if i = 0x66 then 0x63 else if i = 0x67 then 0x73 else if i = 0x68 then 0x53 else if i = 0x69 then 0x00
      else raw
  BitVec.ofNat 8 patched.toNat

set_option maxRecDepth 20000 in
private theorem relocs_check :
    relocations0 = [
      ⟨0x20, ".local+0x7c", "R_RISCV_BRANCH"⟩,
      ⟨0x40, ".local+0x62", "R_RISCV_BRANCH"⟩,
      ⟨0x48, ".local+0x5a", "R_RISCV_BRANCH"⟩,
      ⟨0x54, ".local+0x78", "R_RISCV_BRANCH"⟩,
      ⟨0x60, ".local+0x40", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x6a, ".local+0x70", "R_RISCV_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0x1c, ".local+0x78", "R_RISCV_BRANCH"⟩,
      ⟨0x3c, ".local+0x5e", "R_RISCV_BRANCH"⟩,
      ⟨0x44, ".local+0x56", "R_RISCV_BRANCH"⟩,
      ⟨0x50, ".local+0x74", "R_RISCV_BRANCH"⟩,
      ⟨0x5c, ".local+0x3c", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x66, ".local+0x6c", "R_RISCV_BRANCH"⟩
    ] ∧
    bytes0.size = 128 ∧ bytes1.size = 124 :=
  ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private def bodyOff : Preset → Nat
  | .mainnet => 0x20
  | .minimal => 0x1c

private def loopOff (p : Preset) : Nat := bodyOff p + 0x20
private def tailOff (p : Preset) : Nat := bodyOff p + 0x42
private def errOvOff (p : Preset) : Nat := bodyOff p + 0x58
private def errIdxOff (p : Preset) : Nat := bodyOff p + 0x5c

/-! ### Exact Byte Checks -/
section ExactByteChecks
set_option maxRecDepth 20000

-- Shared start: 0x00 `c.ld a4, 0(a1)`
private theorem ch_00 (p : Preset) : lHalf p 0x00 = 0x6198#16 := by cases p <;> decide

-- Mainnet prefix (0x02..0x1e)
private theorem mw_02 : lWord .mainnet 0x02 = 0x0029c8b7#32 := by decide
private theorem mw_06 : lWord .mainnet 0x06 = 0x50088893#32 := by decide
private theorem mh_0a : lHalf .mainnet 0x0a = 0x98aa#16 := by decide
private theorem mw_0c : lWord .mainnet 0x0c = 0x0008b803#32 := by decide
private theorem mw_10 : lWord .mainnet 0x10 = 0x0029c8b7#32 := by decide
private theorem mw_14 : lWord .mainnet 0x14 = 0x4f888893#32 := by decide
private theorem mh_18 : lHalf .mainnet 0x18 = 0x98aa#16 := by decide
private theorem mw_1a : lWord .mainnet 0x1a = 0x0008b783#32 := by decide
private theorem mh_1e : lHalf .mainnet 0x1e = 0x97aa#16 := by decide

-- Minimal prefix (0x02..0x1a)
private theorem nh_02 : lHalf .minimal 0x02 = 0x688d#16 := by decide
private theorem nw_04 : lWord .minimal 0x04 = 0x98088893#32 := by decide
private theorem nh_08 : lHalf .minimal 0x08 = 0x98aa#16 := by decide
private theorem nw_0a : lWord .minimal 0x0a = 0x0008b803#32 := by decide
private theorem nh_0e : lHalf .minimal 0x0e = 0x688d#16 := by decide
private theorem nw_10 : lWord .minimal 0x10 = 0x97888893#32 := by decide
private theorem nh_14 : lHalf .minimal 0x14 = 0x98aa#16 := by decide
private theorem nw_16 : lWord .minimal 0x16 = 0x0008b783#32 := by decide
private theorem nh_1a : lHalf .minimal 0x1a = 0x97aa#16 := by decide

-- Shared body (from `bodyOff p`)
private theorem cw_b00 (p : Preset) : lWord p (bodyOff p)        = 0x05077e63#32 := by cases p <;> decide
private theorem cw_b04 (p : Preset) : lWord p (bodyOff p + 0x04) = 0x06000813#32 := by cases p <;> decide
private theorem cw_b08 (p : Preset) : lWord p (bodyOff p + 0x08) = 0x03070833#32 := by cases p <;> decide
private theorem ch_b0c (p : Preset) : lHalf p (bodyOff p + 0x0c) = 0x97c2#16     := by cases p <;> decide
private theorem ch_b0e (p : Preset) : lHalf p (bodyOff p + 0x0e) = 0x4285#16     := by cases p <;> decide
private theorem ch_b10 (p : Preset) : lHalf p (bodyOff p + 0x10) = 0x12a2#16     := by cases p <;> decide
private theorem cw_b12 (p : Preset) : lWord p (bodyOff p + 0x12) = 0x00576733#32 := by cases p <;> decide
private theorem cw_b16 (p : Preset) : lWord p (bodyOff p + 0x16) = 0x01063803#32 := by cases p <;> decide
private theorem cw_b1a (p : Preset) : lWord p (bodyOff p + 0x1a) = 0x01860893#32 := by cases p <;> decide
private theorem ch_b1e (p : Preset) : lHalf p (bodyOff p + 0x1e) = 0x4281#16     := by cases p <;> decide

-- Loop (from `loopOff p = bodyOff p + 0x20`)
private theorem cw_l00 (p : Preset) : lWord p (loopOff p)        = 0x02080163#32 := by cases p <;> decide
private theorem cw_l04 (p : Preset) : lWord p (loopOff p + 0x04) = 0x0088b303#32 := by cases p <;> decide
private theorem cw_l08 (p : Preset) : lWord p (loopOff p + 0x08) = 0x00e31963#32 := by cases p <;> decide
private theorem cw_l0c (p : Preset) : lWord p (loopOff p + 0x0c) = 0x0288b303#32 := by cases p <;> decide
private theorem cw_l10 (p : Preset) : lWord p (loopOff p + 0x10) = 0x006283b3#32 := by cases p <;> decide
private theorem cw_l14 (p : Preset) : lWord p (loopOff p + 0x14) = 0x0253e263#32 := by cases p <;> decide
private theorem ch_l18 (p : Preset) : lHalf p (loopOff p + 0x18) = 0x829e#16     := by cases p <;> decide
private theorem cw_l1a (p : Preset) : lWord p (loopOff p + 0x1a) = 0x03088893#32 := by cases p <;> decide
private theorem ch_l1e (p : Preset) : lHalf p (loopOff p + 0x1e) = 0x187d#16     := by cases p <;> decide
private theorem ch_l20 (p : Preset) : lHalf p (loopOff p + 0x20) = 0xb7c5#16     := by cases p <;> decide

-- Tail & Exits
private theorem cw_t00 (p : Preset) : lWord p (tailOff p)        = 0x0487b303#32 := by cases p <;> decide
private theorem cw_t04 (p : Preset) : lWord p (tailOff p + 0x04) = 0x405303b3#32 := by cases p <;> decide
private theorem cw_t08 (p : Preset) : lWord p (tailOff p + 0x08) = 0x00537363#32 := by cases p <;> decide
private theorem ch_t0c (p : Preset) : lHalf p (tailOff p + 0x0c) = 0x4381#16     := by cases p <;> decide
private theorem cw_t0e (p : Preset) : lWord p (tailOff p + 0x0e) = 0x0076b023#32 := by cases p <;> decide
private theorem ch_t12 (p : Preset) : lHalf p (tailOff p + 0x12) = 0x4501#16     := by cases p <;> decide
private theorem ch_t14 (p : Preset) : lHalf p (tailOff p + 0x14) = 0x8082#16     := by cases p <;> decide
private theorem ch_ov0 (p : Preset) : lHalf p (errOvOff p)       = 0x4511#16     := by cases p <;> decide
private theorem ch_ov2 (p : Preset) : lHalf p (errOvOff p + 2)   = 0x8082#16     := by cases p <;> decide
private theorem ch_ix0 (p : Preset) : lHalf p (errIdxOff p)      = 0x457d#16     := by cases p <;> decide
private theorem ch_ix2 (p : Preset) : lHalf p (errIdxOff p + 2)  = 0x8082#16     := by cases p <;> decide

-- `isRVC = false` checks for 32-bit instructions
private theorem nrvc_m02 : isRVC (lHalf .mainnet 0x02) = false := by decide
private theorem nrvc_m06 : isRVC (lHalf .mainnet 0x06) = false := by decide
private theorem nrvc_m0c : isRVC (lHalf .mainnet 0x0c) = false := by decide
private theorem nrvc_m10 : isRVC (lHalf .mainnet 0x10) = false := by decide
private theorem nrvc_m14 : isRVC (lHalf .mainnet 0x14) = false := by decide
private theorem nrvc_m1a : isRVC (lHalf .mainnet 0x1a) = false := by decide
private theorem nrvc_n04 : isRVC (lHalf .minimal 0x04) = false := by decide
private theorem nrvc_n0a : isRVC (lHalf .minimal 0x0a) = false := by decide
private theorem nrvc_n10 : isRVC (lHalf .minimal 0x10) = false := by decide
private theorem nrvc_n16 : isRVC (lHalf .minimal 0x16) = false := by decide
private theorem nrvc_b00 (p : Preset) : isRVC (lHalf p (bodyOff p))        = false := by cases p <;> decide
private theorem nrvc_b04 (p : Preset) : isRVC (lHalf p (bodyOff p + 0x04)) = false := by cases p <;> decide
private theorem nrvc_b08 (p : Preset) : isRVC (lHalf p (bodyOff p + 0x08)) = false := by cases p <;> decide
private theorem nrvc_b12 (p : Preset) : isRVC (lHalf p (bodyOff p + 0x12)) = false := by cases p <;> decide
private theorem nrvc_b16 (p : Preset) : isRVC (lHalf p (bodyOff p + 0x16)) = false := by cases p <;> decide
private theorem nrvc_b1a (p : Preset) : isRVC (lHalf p (bodyOff p + 0x1a)) = false := by cases p <;> decide
private theorem nrvc_l00 (p : Preset) : isRVC (lHalf p (loopOff p))        = false := by cases p <;> decide
private theorem nrvc_l04 (p : Preset) : isRVC (lHalf p (loopOff p + 0x04)) = false := by cases p <;> decide
private theorem nrvc_l08 (p : Preset) : isRVC (lHalf p (loopOff p + 0x08)) = false := by cases p <;> decide
private theorem nrvc_l0c (p : Preset) : isRVC (lHalf p (loopOff p + 0x0c)) = false := by cases p <;> decide
private theorem nrvc_l10 (p : Preset) : isRVC (lHalf p (loopOff p + 0x10)) = false := by cases p <;> decide
private theorem nrvc_l14 (p : Preset) : isRVC (lHalf p (loopOff p + 0x14)) = false := by cases p <;> decide
private theorem nrvc_l1a (p : Preset) : isRVC (lHalf p (loopOff p + 0x1a)) = false := by cases p <;> decide
private theorem nrvc_t00 (p : Preset) : isRVC (lHalf p (tailOff p))        = false := by cases p <;> decide
private theorem nrvc_t04 (p : Preset) : isRVC (lHalf p (tailOff p + 0x04)) = false := by cases p <;> decide
private theorem nrvc_t08 (p : Preset) : isRVC (lHalf p (tailOff p + 0x08)) = false := by cases p <;> decide
private theorem nrvc_t0e (p : Preset) : isRVC (lHalf p (tailOff p + 0x0e)) = false := by cases p <;> decide

private theorem rvc_b0c (p : Preset) : isRVC (lHalf p (bodyOff p + 0x0c)) = true := by cases p <;> decide
private theorem rvc_b0e (p : Preset) : isRVC (lHalf p (bodyOff p + 0x0e)) = true := by cases p <;> decide
private theorem rvc_b1e (p : Preset) : isRVC (lHalf p (bodyOff p + 0x1e)) = true := by cases p <;> decide
private theorem rvc_l1e (p : Preset) : isRVC (lHalf p (loopOff p + 0x1e)) = true := by cases p <;> decide
private theorem rvc_ix0 (p : Preset) : isRVC (lHalf p (errIdxOff p)) = true := by cases p <;> decide
private theorem rvc_ov0 (p : Preset) : isRVC (lHalf p (errOvOff p)) = true := by cases p <;> decide
private theorem rvc_t14 (p : Preset) : isRVC (lHalf p (tailOff p + 0x14)) = true := by cases p <;> decide
private theorem rvc_t10 (p : Preset) : isRVC (lHalf p (tailOff p + 0x10)) = true := by cases p <;> decide

end ExactByteChecks

/-! ## Decoded Instructions -/

private abbrev iCld14      : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev iLui17      : instruction := .Make_instruction_U (.UTYPE (0x29c#20, .Regidx 17#5, .LUI))
private abbrev iClui17     : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iAddi17 (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17_10  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iCadd15_10  : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 10#5))
private abbrev iLd16_17    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 16#5, false, 8))
private abbrev iLd15_17    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))

private abbrev iBgeuErrIdx : instruction := .Make_instruction_B (.BTYPE (0x5c#13, .Regidx 16#5, .Regidx 14#5, .BGEU))
private abbrev iAddi16_96  : instruction := .Make_instruction_I (.ITYPE (0x60#12, .Regidx 0#5, .Regidx 16#5, .ADDI))
private abbrev iMul16      : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 14#5, .Regidx 16#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev iCadd15_16  : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 16#5))
private abbrev iCli5_1     : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 5#5))
private abbrev iCslli5_40  : instruction := .Make_instruction_C (.C_SLLI (40#6, .Regidx 5#5))
private abbrev iOr14_5     : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 14#5, .Regidx 14#5, .OR))
private abbrev iLd16_12    : instruction := .Make_instruction_L (.LOAD (0x10#12, .Regidx 12#5, .Regidx 16#5, false, 8))
private abbrev iAddi17_24  : instruction := .Make_instruction_I (.ITYPE (0x18#12, .Regidx 12#5, .Regidx 17#5, .ADDI))
private abbrev iCli5_0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))

private abbrev iBeqLoopEnd : instruction := .Make_instruction_B (.BTYPE (0x22#13, .Regidx 0#5, .Regidx 16#5, .BEQ))
private abbrev iLd6_8      : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 17#5, .Regidx 6#5, false, 8))
private abbrev iBne6_14    : instruction := .Make_instruction_B (.BTYPE (0x12#13, .Regidx 14#5, .Regidx 6#5, .BNE))
private abbrev iLd6_40     : instruction := .Make_instruction_L (.LOAD (40#12, .Regidx 17#5, .Regidx 6#5, false, 8))
private abbrev iAdd7_5_6   : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 7#5, .ADD))
private abbrev iBltuErrOv  : instruction := .Make_instruction_B (.BTYPE (0x24#13, .Regidx 5#5, .Regidx 7#5, .BLTU))
private abbrev iCmv5_7     : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 7#5))
private abbrev iAddi17_48  : instruction := .Make_instruction_I (.ITYPE (0x30#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCaddi16_m1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 16#5))
private abbrev iCjLoop     : instruction := .Make_instruction_C (.C_J (0x7f0#11))

private abbrev iLd6_72     : instruction := .Make_instruction_L (.LOAD (0x48#12, .Regidx 15#5, .Regidx 6#5, false, 8))
private abbrev iSub7_6_5   : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 7#5, .SUB))
private abbrev iBgeuTail   : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 5#5, .Regidx 6#5, .BGEU))
private abbrev iCli7_0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 7#5))
private abbrev iSd7_13     : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 13#5, 8))
private abbrev iCli10_0    : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iCli10_4    : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iCli10_31   : instruction := .Make_instruction_C (.C_LI (0x1f#6, .Regidx 10#5))
private abbrev iRet        : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Sail Decode Proofs -/

private theorem dec_cld14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6198#16).run m = .ok iCld14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCld14
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok iLui17 m := by
  unfold ext_decode encdec_backwards iLui17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok iClui17 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui17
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

private theorem dec_cadd17_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd17_10 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd17_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd15_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x97aa#16).run m = .ok iCadd15_10 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd15_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld16_17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b803#32).run m = .ok iLd16_17 m := by
  unfold ext_decode encdec_backwards iLd16_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld15_17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b783#32).run m = .ok iLd15_17 m := by
  unfold ext_decode encdec_backwards iLd15_17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu_erridx (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05077e63#32).run m = .ok iBgeuErrIdx m := by
  unfold ext_decode encdec_backwards iBgeuErrIdx
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi16_96 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06000813#32).run m = .ok iAddi16_96 m := by
  unfold ext_decode encdec_backwards iAddi16_96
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
private theorem dec_mul16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03070833#32).run m = .ok iMul16 m := by
  unfold ext_decode encdec_backwards iMul16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rw [show BitVec.extractLsb' 12 (14 - 12 + 1) (0x03070833#32 : BitVec 32) = (0#3 : BitVec (14 - 12 + 1)) from by decide]
  rw [show encdec_mul_op_backwards (0#3 : BitVec 3) =
    pure { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } from rfl]
  simp only [run_pure, run_orM, run_ext_m_ok m b, ite_true]
  rfl

private theorem dec_cadd15_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x97c2#16).run m = .ok iCadd15_16 m := by
  have hne : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd15_16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli5_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4285#16).run m = .ok iCli5_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cslli5_40 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x12a2#16).run m = .ok iCslli5_40 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCslli5_40
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_or14_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00576733#32).run m = .ok iOr14_5 m := by
  unfold ext_decode encdec_backwards iOr14_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld16_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01063803#32).run m = .ok iLd16_12 m := by
  unfold ext_decode encdec_backwards iLd16_12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi17_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01860893#32).run m = .ok iAddi17_24 m := by
  unfold ext_decode encdec_backwards iAddi17_24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli5_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4281#16).run m = .ok iCli5_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beq_loopend (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02080163#32).run m = .ok iBeqLoopEnd m := by
  unfold ext_decode encdec_backwards iBeqLoopEnd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld6_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0088b303#32).run m = .ok iLd6_8 m := by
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
    (ext_decode 0x0288b303#32).run m = .ok iLd6_40 m := by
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
private theorem dec_bltu_errov (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0253e263#32).run m = .ok iBltuErrOv m := by
  unfold ext_decode encdec_backwards iBltuErrOv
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
private theorem dec_addi17_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03088893#32).run m = .ok iAddi17_48 m := by
  unfold ext_decode encdec_backwards iAddi17_48
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi16_m1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x187d#16).run m = .ok iCaddi16_m1 m := by
  have hne : (regidx.Regidx 16#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi16_m1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj_loop (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7c5#16).run m = .ok iCjLoop m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCjLoop
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld6_72 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0487b303#32).run m = .ok iLd6_72 m := by
  unfold ext_decode encdec_backwards iLd6_72
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sub7_6_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x405303b3#32).run m = .ok iSub7_6_5 m := by
  unfold ext_decode encdec_backwards iSub7_6_5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu_tail (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00537363#32).run m = .ok iBgeuTail m := by
  unfold ext_decode encdec_backwards iBgeuTail
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli7_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4381#16).run m = .ok iCli7_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli7_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd7_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0076b023#32).run m = .ok iSd7_13 m := by
  unfold ext_decode encdec_backwards iSd7_13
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

private theorem dec_cli10_31 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x457d#16).run m = .ok iCli10_31 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_31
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
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 13#5, 8)) =>
      [{ write := true, address := s.reg 13#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, _)) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg rs2).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_SLLI (40#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 <<< 40)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_B (.BTYPE (0x5c#13, .Regidx 16#5, .Regidx 14#5, .BGEU)) =>
      { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat
          then s.pc + 0x5c#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (0x22#13, .Regidx 0#5, .Regidx 16#5, .BEQ)) =>
      { s with pc := if s.reg 16#5 = 0#64
          then s.pc + 0x22#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (0x12#13, .Regidx 14#5, .Regidx 6#5, .BNE)) =>
      { s with pc := if s.reg 6#5 ≠ s.reg 14#5
          then s.pc + 0x12#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (0x24#13, .Regidx 5#5, .Regidx 7#5, .BLTU)) =>
      { s with pc := if (s.reg 7#5).toNat < (s.reg 5#5).toNat
          then s.pc + 0x24#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 5#5, .Regidx 6#5, .BGEU)) =>
      { s with pc := if (s.reg 5#5).toNat ≤ (s.reg 6#5).toNat
          then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 7#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 7#5)
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J (0x7f0#11)) =>
      { s with pc := s.pc + (-0x20#64 : Addr) }
  | .Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 13#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 7#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cld14 (s : CPU) :
    cpuStep s iCld14 = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_lui17 (s : CPU) :
    cpuStep s iLui17 = cpuPut (cpuAdvance s 4) 17#5 0x29c000#64 := rfl
private theorem cpuStep_clui17 (s : CPU) :
    cpuStep s iClui17 = cpuPut (cpuAdvance s 2) 17#5 0x3000#64 := rfl
private theorem cpuStep_addi17 (s : CPU) (imm12 : BitVec 12) :
    cpuStep s (iAddi17 imm12) = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64) := rfl
private theorem cpuStep_cadd17_10 (s : CPU) :
    cpuStep s iCadd17_10 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_cadd15_10 (s : CPU) :
    cpuStep s iCadd15_10 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 10#5) := rfl
private theorem cpuStep_ld16_17 (s : CPU) :
    cpuStep s iLd16_17 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ld15_17 (s : CPU) :
    cpuStep s iLd15_17 = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_bgeuErrIdx (s : CPU) :
    cpuStep s iBgeuErrIdx = { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat
      then s.pc + 0x5c#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_addi16_96 (s : CPU) :
    cpuStep s iAddi16_96 = cpuPut (cpuAdvance s 4) 16#5 (s.reg 0#5 + 0x60#64) := rfl
private theorem cpuStep_mul16 (s : CPU) :
    cpuStep s iMul16 = cpuPut (cpuAdvance s 4) 16#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_cadd15_16 (s : CPU) :
    cpuStep s iCadd15_16 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 16#5) := rfl
private theorem cpuStep_cli5_1 (s : CPU) :
    cpuStep s iCli5_1 = cpuPut (cpuAdvance s 2) 5#5 1#64 := rfl
private theorem cpuStep_cslli5_40 (s : CPU) :
    cpuStep s iCslli5_40 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 <<< 40) := rfl
private theorem cpuStep_or14_5 (s : CPU) :
    cpuStep s iOr14_5 = cpuPut (cpuAdvance s 4) 14#5 (s.reg 14#5 ||| s.reg 5#5) := rfl
private theorem cpuStep_ld16_12 (s : CPU) :
    cpuStep s iLd16_12 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 12#5 + 0x10#64)) := rfl
private theorem cpuStep_addi17_24 (s : CPU) :
    cpuStep s iAddi17_24 = cpuPut (cpuAdvance s 4) 17#5 (s.reg 12#5 + 0x18#64) := rfl
private theorem cpuStep_cli5_0 (s : CPU) :
    cpuStep s iCli5_0 = cpuPut (cpuAdvance s 2) 5#5 0#64 := rfl
private theorem cpuStep_beqLoopEnd (s : CPU) :
    cpuStep s iBeqLoopEnd = { s with pc := if s.reg 16#5 = 0#64 then s.pc + 0x22#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_ld6_8 (s : CPU) :
    cpuStep s iLd6_8 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 17#5 + 8#64)) := rfl
private theorem cpuStep_bne6_14 (s : CPU) :
    cpuStep s iBne6_14 = { s with pc := if s.reg 6#5 ≠ s.reg 14#5 then s.pc + 0x12#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_ld6_40 (s : CPU) :
    cpuStep s iLd6_40 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 17#5 + 40#64)) := rfl
private theorem cpuStep_add7_5_6 (s : CPU) :
    cpuStep s iAdd7_5_6 = cpuPut (cpuAdvance s 4) 7#5 (s.reg 5#5 + s.reg 6#5) := rfl
private theorem cpuStep_bltuErrOv (s : CPU) :
    cpuStep s iBltuErrOv = { s with pc := if (s.reg 7#5).toNat < (s.reg 5#5).toNat
      then s.pc + 0x24#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cmv5_7 (s : CPU) :
    cpuStep s iCmv5_7 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 7#5) := rfl
private theorem cpuStep_addi17_48 (s : CPU) :
    cpuStep s iAddi17_48 = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x30#64) := rfl
private theorem cpuStep_caddi16_m1 (s : CPU) :
    cpuStep s iCaddi16_m1 = cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + (-1#64 : Addr)) := rfl
private theorem cpuStep_cjLoop (s : CPU) :
    cpuStep s iCjLoop = { s with pc := s.pc + (-0x20#64 : Addr) } := rfl
private theorem cpuStep_ld6_72 (s : CPU) :
    cpuStep s iLd6_72 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 15#5 + 0x48#64)) := rfl
private theorem cpuStep_sub7_6_5 (s : CPU) :
    cpuStep s iSub7_6_5 = cpuPut (cpuAdvance s 4) 7#5 (s.reg 6#5 - s.reg 5#5) := rfl
private theorem cpuStep_bgeuTail (s : CPU) :
    cpuStep s iBgeuTail = { s with pc := if (s.reg 5#5).toNat ≤ (s.reg 6#5).toNat
      then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cli7_0 (s : CPU) :
    cpuStep s iCli7_0 = cpuPut (cpuAdvance s 2) 7#5 0#64 := rfl
private theorem cpuStep_sd7_13 (s : CPU) :
    cpuStep s iSd7_13 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 7#5) } := rfl
private theorem cpuStep_cli10_0 (s : CPU) :
    cpuStep s iCli10_0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_cli10_4 (s : CPU) :
    cpuStep s iCli10_4 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_cli10_31 (s : CPU) :
    cpuStep s iCli10_31 = cpuPut (cpuAdvance s 2) 10#5 0x1f#64 := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

private theorem cpuStep_bgeuErrIdx_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBgeuErrIdx).reg r = s.reg r := by rw [cpuStep_bgeuErrIdx]; dsimp only [CPU.reg]
private theorem cpuStep_beqLoopEnd_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBeqLoopEnd).reg r = s.reg r := by rw [cpuStep_beqLoopEnd]; dsimp only [CPU.reg]
private theorem cpuStep_bne6_14_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBne6_14).reg r = s.reg r := by rw [cpuStep_bne6_14]; dsimp only [CPU.reg]
private theorem cpuStep_bltuErrOv_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBltuErrOv).reg r = s.reg r := by rw [cpuStep_bltuErrOv]; dsimp only [CPU.reg]
private theorem cpuStep_cjLoop_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iCjLoop).reg r = s.reg r := by rw [cpuStep_cjLoop]; dsimp only [CPU.reg]
private theorem cpuStep_bgeuTail_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iBgeuTail).reg r = s.reg r := by rw [cpuStep_bgeuTail]; dsimp only [CPU.reg]
private theorem cpuStep_sd7_13_reg (s : CPU) (r : BitVec 5) :
    (cpuStep s iSd7_13).reg r = s.reg r := by rw [cpuStep_sd7_13]; dsimp only [CPU.reg]; rfl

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
  28 + 10 * withdrawalsCount m a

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

private theorem toInt_emod_64 (x : BitVec 64) : x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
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
    have ha : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    rw [ha]; exact h (j + 1) (by omega)

private theorem fetch_map {canRead : Addr → Nat → Bool}
    {base : Addr} {p : Preset}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    (off k : Nat) (hk : off + k ≤ fetchTextBytes p) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hno := hwin.noWrap
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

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

private theorem pc_mod2_off {base : Addr} (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base n) {off : Nat} (hoff : off < n) (hev : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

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

private theorem exists_within_lt_8 (a : Nat) (hfit : Fits a 8) (p : Addr) (hp : Within a 8 p) :
    ∃ j < 8, p = addr a + BitVec.ofNat 64 j := by
  unfold Fits at hfit; unfold Within at hp
  refine ⟨p.toNat - a, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [addr_add_nat a (p.toNat - a) (by omega)]
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a + (p.toNat - a) < 2 ^ 64)]
  omega

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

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

private theorem within_builder_idx (a : Args) (hfit : Fits a.builderIndex 8) (j : Nat) (hj : j < 8) :
    Within a.builderIndex 8 (addr a.builderIndex + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.builderIndex = a.builderIndex + 0 from (Nat.add_zero _).symm]
  exact addr_within_sub (base := a.builderIndex) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem fits_builder_bal (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hlt : builderIndexVal m a < buildersCount m a) :
    Fits (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) 8 := by
  unfold Fits at hfit ⊢; unfold builderAddr builderMemBytes builderBalanceOffset at *
  have hm : 96 * (builderIndexVal m a + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hlt
  rw [Nat.mul_succ] at hm; omega

private theorem within_builder_bal (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hlt : builderIndexVal m a < buildersCount m a) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold builderAddr builderMemBytes builderBalanceOffset at *
  have hm : 96 * (builderIndexVal m a + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hlt
  rw [Nat.mul_succ] at hm
  rw [show a.state + buildersPartOffset m a + 96 * builderIndexVal m a + 72 =
    (a.state + buildersPartOffset m a) + (96 * builderIndexVal m a + 72) from by omega]
  exact addr_within_sub (base := a.state + buildersPartOffset m a)
    (off := 96 * builderIndexVal m a + 72) (j := j) (len := 96 * buildersCount m a)
    hfit (by omega) hj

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
    (len := 24 + u64At m (a.withdrawals + 16) * 48) hfit (by omega) hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.out = a.out + 0 from (Nat.add_zero _).symm]
  exact addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {off : Nat}
    (h : ∀ j < 8, m₁ (addr off + BitVec.ofNat 64 j) = m₂ (addr off + BitVec.ofNat 64 j)) :
    u64At m₁ off = u64At m₂ off := by
  have hb : ∀ j < 8, byteAt m₁ (off + j) = byteAt m₂ (off + j) := fun j hj => by
    have haddr : addr off + BitVec.ofNat 64 j = addr (off + j) := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
    simpa [byteAt, haddr] using h j hj
  simp only [u64At, readLE]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem namedValidatorIndex_bv (m : Lantern.Reference.Memory) (a : Args) :
    (BitVec.ofNat 64 (builderIndexVal m a) ||| (1#64 <<< 40)) =
      BitVec.ofNat 64 (namedValidatorIndex m a) := by
  have hbi : builderIndexVal m a < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m a.builderIndex
  apply BitVec.eq_of_toNat_eq
  have hpow : ((1#64 : BitVec 64) <<< 40).toNat = 2 ^ 40 := by decide
  unfold namedValidatorIndex builderIndexFlag
  rw [BitVec.toNat_or, hpow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbi, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hbi (by decide))]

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

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem step_lui17 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes .mainnet) (hev : off % 2 = 0)
    (hw : lWord .mainnet off = 0x0029c8b7#32) (hnrvc : isRVC (lHalf .mainnet off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iLui17) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui17) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0029c8b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iLui17).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x29c000#64) := by
    simpa [iLui17] using exec_UTYPE_LUI next 0x29c#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iLui17 17#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0029c8b7#32 hread4 hnrvc' iLui17 (dec_lui17 m hboard) hret, hb', hag'⟩

private theorem step_clui17 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes .minimal) (hev : off % 2 = 0)
    (hw : lHalf .minimal off = 0x688d#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iClui17) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iClui17) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x688d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm20 : BitVec 20 := (3#6 : BitVec 6).signExtend 20
  let exp : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui17).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iClui17, exp, imm20]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : (imm20 +++ 0#12).signExtend 64 = 0x3000#64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x3000#64) := by
    simpa [exp, himm] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui17 exp 17#5 0x3000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x688d#16 hread2 (by decide) iClui17 (dec_clui17 m hboard) hret, hb', hag'⟩

private theorem step_i_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg) (_hrd : rd ≠ 0#5)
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
    (rsd rs2 : Reg) (_hrsd : rsd ≠ 0#5) (_hrs2 : rs2 ≠ 0#5)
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

private theorem step_r_alu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (rs2 rs1 rd : Reg) (op : rop)
    (hop : op = .ADD ∨ op = .SUB ∨ op = .OR)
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
  rcases hop with rfl | rfl | rfl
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
  · have hexec : (executeSupported ins).run next =
        .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 ||| s.reg rs2)) := by
      simpa [ins] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .OR
    obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
    exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_mul16 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x03070833#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iMul16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iMul16) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x03070833#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let prod := BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)
  have hexec : (executeSupported iMul16).run next = .ok (.Retire_Success ()) (writeGpr next 16#5 prod) := by
    have he := exec_MUL_run next s (hagree.regs.next pc') 16#5 14#5 16#5
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
    simpa [iMul16, mult_signed_low, prod] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iMul16 16#5 prod hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x03070833#32 hread4 hnrvc' iMul16 (dec_mul16 m hboard) hret, hb', hag'⟩

private theorem step_cslli5_40 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x12a2#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCslli5_40) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCslli5_40) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x12a2#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (40#6, .Regidx 5#5, .Regidx 5#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCslli5_40).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 5#5 <<< 40)) := by
    have he := exec_SHIFTIOP next s (hagree.regs.next pc') 40#6 5#5 5#5 .SLLI
    simpa [exp, show (40#6 : BitVec 6).toNat = 40 from rfl] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCslli5_40 exp 5#5 (s.reg 5#5 <<< 40) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x12a2#16 hread2 (by decide) iCslli5_40 (dec_cslli5_40 m hboard) hret, hb', hag'⟩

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
    have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa [himm0] using hwin
    have hal' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa [himm0] using hal
    have hspan' : canReadSpan canRead (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
      simpa [himm0] using hspan
    have he := execute_LOAD8_RAM next s 11#5 14#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin' hal' hspan'
    simpa [exp, himm0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCld14 exp 14#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6198#16 hread2 (by decide) iCld14 (dec_cld14 m hboard) hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg) (_hrd : rd ≠ 0#5)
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
    have h0 : s.reg 0#5 = 0#64 := rfl
    have himm : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm6
    simpa [exp, h0, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (imm6.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg) (_hrd : rd ≠ 0#5)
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
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) rd rd .ADDI
    have himm : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm6
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_bgeuErrIdx {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x05077e63#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBgeuErrIdx) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeuErrIdx) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x05077e63#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (0x5c#13 : BitVec 13).signExtend 64 = 0x5c#64 := by decide
  have himm2 : ((0x5c#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBgeuErrIdx).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 16#5).toNat ≤ (s.reg 14#5).toNat) = true then setNextPC next (s.pc + 0x5c#64) else next) := by
    have he := run_BTYPE_BGEU next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 16#5 0x5c#13 himm2 hm2
    rw [himm] at he
    by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBgeuErrIdx (decide ((s.reg 16#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 0x5c#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 16#5).toNat ≤ (s.reg 14#5).toNat) = true then s.pc + 0x5c#64 else pc' } = cpuStep s iBgeuErrIdx := by
    rw [cpuStep_bgeuErrIdx]
    by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x05077e63#32 hread4 hnrvc' iBgeuErrIdx (dec_bgeu_erridx m hboard) hret, hb', hag'⟩

private theorem step_beqLoopEnd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x02080163#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBeqLoopEnd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBeqLoopEnd) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x02080163#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (0x22#13 : BitVec 13).signExtend 64 = 0x22#64 := by decide
  have himm2 : ((0x22#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBeqLoopEnd).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 16#5 = 0#64) = true then setNextPC next (s.pc + 0x22#64) else next) := by
    have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 16#5 0#5 0x22#13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    rw [h0, himm] at he
    by_cases hc : s.reg 16#5 = 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBeqLoopEnd (decide (s.reg 16#5 = 0#64)) (s.pc + 0x22#64) hexec
  have hcpu : { s with pc := if decide (s.reg 16#5 = 0#64) = true then s.pc + 0x22#64 else pc' } = cpuStep s iBeqLoopEnd := by
    rw [cpuStep_beqLoopEnd]
    by_cases hc : s.reg 16#5 = 0#64 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x02080163#32 hread4 hnrvc' iBeqLoopEnd (dec_beq_loopend m hboard) hret, hb', hag'⟩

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

private theorem step_bltuErrOv {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0253e263#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltuErrOv) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltuErrOv) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0253e263#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (0x24#13 : BitVec 13).signExtend 64 = 0x24#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (0x24#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have hsum2 : (s.pc + (0x24#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
      rw [himm, BitVec.toNat_add, show (0x24#64 : Addr).toNat = 0x24 from rfl,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    have hb : (s.pc + (0x24#13 : BitVec 13).signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hsum2]; rfl
    exact congrArg BitVec.ofBool hb
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 0x24#13 5#5 7#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported iBltuErrOv).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat) = true then setNextPC next (s.pc + 0x24#64) else next) := by
    simpa [iBltuErrOv, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltuErrOv (decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat)) (s.pc + 0x24#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 7#5).toNat < (s.reg 5#5).toNat) = true then s.pc + 0x24#64 else pc' } = cpuStep s iBltuErrOv := by
    rw [cpuStep_bltuErrOv]
    by_cases hc : (s.reg 7#5).toNat < (s.reg 5#5).toNat <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0253e263#32 hread4 hnrvc' iBltuErrOv (dec_bltu_errov m hboard) hret, hb', hag'⟩

private theorem step_bgeuTail {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00537363#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBgeuTail) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeuTail) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00537363#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBgeuTail).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat ≤ (s.reg 6#5).toNat) = true then setNextPC next (s.pc + 6#64) else next) := by
    have he := run_BTYPE_BGEU next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 6#5 5#5 6#13 himm2 hm2
    rw [himm] at he
    by_cases hc : (s.reg 5#5).toNat ≤ (s.reg 6#5).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBgeuTail (decide ((s.reg 5#5).toNat ≤ (s.reg 6#5).toNat)) (s.pc + 6#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 5#5).toNat ≤ (s.reg 6#5).toNat) = true then s.pc + 6#64 else pc' } = cpuStep s iBgeuTail := by
    rw [cpuStep_bgeuTail]
    by_cases hc : (s.reg 5#5).toNat ≤ (s.reg 6#5).toNat <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00537363#32 hread4 hnrvc' iBgeuTail (dec_bgeu_tail m hboard) hret, hb', hag'⟩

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
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 7#5, .Regidx 0#5, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv5_7).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 7#5)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') 7#5 0#5 5#5 .ADD
    have h0 : s.reg 0#5 = 0#64 := rfl
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCmv5_7 exp 5#5 (s.reg 7#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x829e#16 hread2 (by decide) iCmv5_7 (dec_cmv5_7 m hboard) hret, hb', hag'⟩

private theorem step_cjLoop {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xb7c5#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCjLoop) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCjLoop) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7c5#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f0#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCjLoop).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-0x20#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc' (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCjLoop exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7c5#16 hread2 (by decide) iCjLoop (dec_cj_loop m hboard) hret, hb', hag'⟩

private theorem step_sd7_13 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0076b023#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 13#5) 8)
    (hal : (s.reg 13#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSd7_13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd7_13) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0076b023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have ha_eq : s.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 13#5 := by
    change s.reg 13#5 + 0#64 = _; exact BitVec.add_zero _
  have hal_a : (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := ha_eq.symm ▸ hal
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 7#5 13#5 0#12 (ha_eq.symm ▸ hwin) hal_a
  simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd7_13) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0076b023#32 hread4 hnrvc' iSd7_13 (dec_sd7_13 m hboard) hret, hb', hag'⟩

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

def expectedLoopAccesses (m : Lantern.Reference.Memory) (a : Args)
    (acc rem idx : Nat) : List DataAccess :=
  match rem with
  | 0 => []
  | rem' + 1 =>
    let valAcc : DataAccess := ⟨false, addr (withdrawalAddr a idx + 8), 8⟩
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      let amtAcc : DataAccess := ⟨false, addr (withdrawalAddr a idx + 40), 8⟩
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        valAcc :: amtAcc :: expectedLoopAccesses m a sum rem' (idx + 1)
      else
        [valAcc, amtAcc]
    else
      valAcc :: expectedLoopAccesses m a acc rem' (idx + 1)

def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let preIdx : List DataAccess :=
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩]
  if builderIndexVal m a < buildersCount m a then
    let pre := preIdx ++ [⟨false, addr (a.withdrawals + 16), 8⟩]
    let loop := expectedLoopAccesses m a 0 (withdrawalsCount m a) 0
    match expectedWithdrawn m a with
    | .error _ => pre ++ loop
    | .ok _ =>
      pre ++ loop ++
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
         ⟨true, addr a.out, 8⟩]
  else
    preIdx

def expectedLoopSteps (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) : Nat :=
  match rem with
  | 0 => 1
  | rem' + 1 =>
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        10 + expectedLoopSteps m a sum rem' (idx + 1)
      else
        8
    else
      6 + expectedLoopSteps m a acc rem' (idx + 1)

def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if builderIndexVal m a < buildersCount m a then
    let loop := expectedLoopSteps m a 0 (withdrawalsCount m a) 0
    match expectedWithdrawn m a with
    | .error _ => 20 + loop
    | .ok w =>
      if w ≤ builderBalance m a (builderIndexVal m a) then
        20 + loop + 6
      else
        20 + loop + 7
  else
    13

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
  unfold expectedSteps stepBound
  have hlb := expectedLoopSteps_bound m a (withdrawalsCount m a) 0 0
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · simp only [hlt, ↓reduceIte]
    cases expectedWithdrawn m a with
    | error _ => dsimp only; omega
    | ok w => by_cases hle : w ≤ builderBalance m a (builderIndexVal m a) <;> simp only [hle, ↓reduceIte] <;> omega
  · simp only [hlt, ↓reduceIte]; omega

/-! ## Prefix Helper & Modular Execution Theorems (`eval_err_idx`, `eval_err_ov`, `eval_tail`, `eval_loop`) -/

private inductive SailPrefix (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil {m : SailMachine} {s : CPU} : SailPrefix canRead m s m s []
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      instRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailPrefix canRead m1 s1 m' s' evs →
      SailPrefix canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem sailPrefix_append_walk {canRead : Addr → Nat → Bool}
    {m0 m1 m' : SailMachine} {s0 s1 s' : CPU} {evs1 evs2 : List Event}
    (hpre : SailPrefix canRead m0 s0 m1 s1 evs1)
    (hw : SailWalk canRead m1 s1 m' s' evs2) :
    SailWalk canRead m0 s0 m' s' (evs1 ++ evs2) := by
  induction hpre with
  | nil => exact hw
  | step hnret hstep hs hag _ ih => exact GenericSailWalk.step hnret hstep hs hag (ih hw)

private theorem dataAccessesAt_c_ld14 (s : CPU) :
    dataAccessesAt s iCld14 = [{ write := false, address := s.reg 11#5, bytes := 8 }] := rfl

private theorem dataAccessesAt_ld (s : CPU) (imm12 : BitVec 12) (rs1 rd : Reg) :
    dataAccessesAt s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }] := rfl

private theorem dataAccessesAt_sd (s : CPU) :
    dataAccessesAt s iSd7_13 = [{ write := true, address := s.reg 13#5, bytes := 8 }] := rfl

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  obtain ⟨hb, ht, _, hsb, _, _, hsp, _⟩ := hpub
  funext p
  simp only [Contract.stack, Contract.image, hb, ht, hsb, hsp]

private theorem eval_err_idx (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (sail0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees e.canRead sail0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (errIdxOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) :
    ∃ fSail fCpu evs, SailWalk e.canRead sail0 s0 fSail fCpu evs ∧
      (fCpu.reg 10#5).toNat = Status.INVALID_VALIDATOR_INDEX ∧
      (∀ p, fCpu.mem p = e.cpu.mem p) ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
  have hoff0 : errIdxOff a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev0 : errIdxOff a.preset % 2 = 0 := by cases a.preset <;> decide
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_c_li a.preset sail0 s0 e.base (errIdxOff a.preset)
    hoff0 hev0 0x457d#16 (ch_ix0 a.preset) (by decide) 0x1f#6 10#5 (by decide)
    (dec_cli10_31 sail0 hb0) hb0 hag0 hpl0 him hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 iCli10_31 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1_eq ▸ hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (errIdxOff a.preset + 2) := by
    rw [hs1_eq, cpuStep_cli10_31, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_cli10_31, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_x10 : s1.reg 10#5 = 0x1f#64 := by
    rw [hs1_eq, cpuStep_cli10_31, cpuPut_reg_eq _ (by decide)]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_cli10_31, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp0]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_cli10_31, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra0]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs1_eq, cpuStep_cli10_31, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]
    exact hpres0 r hr
  have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
  have hoff1 : errIdxOff a.preset + 2 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev1 : (errIdxOff a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
  have hra1_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact hadm.raEven
  obtain ⟨fSail, hstep1, _, hag2⟩ := step_ret a.preset sail1 s1 e.base (errIdxOff a.preset + 2)
    hoff1 hev1 (ch_ix2 a.preset) hb1 hag1' hpl1 him hs1_pc hra1_even
  obtain ⟨fCpu, hf_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s1 iRet := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead fSail fCpu := hf_eq ▸ hag2
  let evs : List Event := [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iCli10_31, none⟩,
              ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iRet, none⟩]
  refine ⟨fSail, fCpu, evs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
    exact GenericSailWalk.last rfl hstep1 hf_eq hag2'
  · rw [hf_eq, cpuStep_ret]; change (s1.reg 10#5).toNat = _; rw [hs1_x10]; rfl
  · intro p; rw [hf_eq, cpuStep_ret]; exact hs1_mem ▸ rfl
  · rfl
  · rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp [hsp0, hs1_sp]
  · refine ⟨?_, ?_⟩
    · rw [hf_eq, cpuStep_ret]; dsimp only; rw [hs1_ra]
      change e.cpu.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      exact mask1_eq_of_even _ hadm.raEven
    · intro r hr
      rw [hf_eq, cpuStep_ret]; dsimp only [CPU.reg]
      exact hs1_pres r hr

private theorem eval_err_ov (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (sail0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees e.canRead sail0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (errOvOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) :
    ∃ fSail fCpu evs, SailWalk e.canRead sail0 s0 fSail fCpu evs ∧
      (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
      (∀ p, fCpu.mem p = e.cpu.mem p) ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
  have hoff0 : errOvOff a.preset + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev0 : errOvOff a.preset % 2 = 0 := by cases a.preset <;> decide
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_c_li a.preset sail0 s0 e.base (errOvOff a.preset)
    hoff0 hev0 0x4511#16 (ch_ov0 a.preset) (by decide) 4#6 10#5 (by decide)
    (dec_cli10_4 sail0 hb0) hb0 hag0 hpl0 him hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 iCli10_4 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1_eq ▸ hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (errOvOff a.preset + 2) := by
    rw [hs1_eq, cpuStep_cli10_4, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_cli10_4, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_x10 : s1.reg 10#5 = 4#64 := by
    rw [hs1_eq, cpuStep_cli10_4, cpuPut_reg_eq _ (by decide)]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_cli10_4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp0]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_cli10_4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra0]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have hne := lp64d_preserved_ne hr
    rw [hs1_eq, cpuStep_cli10_4, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]
    exact hpres0 r hr
  have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
  have hoff1 : errOvOff a.preset + 2 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev1 : (errOvOff a.preset + 2) % 2 = 0 := by cases a.preset <;> decide
  have hra1_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact hadm.raEven
  obtain ⟨fSail, hstep1, _, hag2⟩ := step_ret a.preset sail1 s1 e.base (errOvOff a.preset + 2)
    hoff1 hev1 (ch_ov2 a.preset) hb1 hag1' hpl1 him hs1_pc hra1_even
  obtain ⟨fCpu, hf_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s1 iRet := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead fSail fCpu := hf_eq ▸ hag2
  let evs : List Event := [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iCli10_4, none⟩,
              ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iRet, none⟩]
  refine ⟨fSail, fCpu, evs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
    exact GenericSailWalk.last rfl hstep1 hf_eq hag2'
  · rw [hf_eq, cpuStep_ret]; change (s1.reg 10#5).toNat = _; rw [hs1_x10]; rfl
  · intro p; rw [hf_eq, cpuStep_ret]; exact hs1_mem ▸ rfl
  · rfl
  · rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp [hsp0, hs1_sp]
  · refine ⟨?_, ?_⟩
    · rw [hf_eq, cpuStep_ret]; dsimp only; rw [hs1_ra]
      change e.cpu.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      exact mask1_eq_of_even _ hadm.raEven
    · intro r hr
      rw [hf_eq, cpuStep_ret]; dsimp only [CPU.reg]
      exact hs1_pres r hr

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textBytes = fetchTextBytes a.preset)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hlt : builderIndexVal m a < buildersCount m a)
    {w : Nat} (hw_lt : w < 2 ^ 64)
    (sail0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard sail0) (hag0 : StateAgrees e.canRead sail0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hx5 : s0.reg 5#5 = BitVec.ofNat 64 w)
    (hx13 : s0.reg 13#5 = addr a.out)
    (hx15 : s0.reg 15#5 = addr (builderAddr m a (builderIndexVal m a)))
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) :
    ∃ fSail fCpu evs, SailWalk e.canRead sail0 s0 fSail fCpu evs ∧
      (fCpu.reg 10#5).toNat = Status.OK ∧
      (∀ p, fCpu.mem p = store64Mem e.cpu.mem (addr a.out)
        (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) p) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
         ⟨true, addr a.out, 8⟩] ∧
      evs.length = (if w ≤ builderBalance m a (builderIndexVal m a) then 6 else 7) ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have hmem_m := hadm.memory
  have hrp := hadm.readPerm
  have hwp := hadm.writePerm
  obtain ⟨hsa, _, hbo_al, _, hfit_part, _, _, _, _, hwo, hfit_out, _⟩ := hent
  have hbal_fit : Fits (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) 8 :=
    fits_builder_bal m a hfit_part hlt
  have hbal_span : canReadSpan e.canRead (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) 8 = true :=
    canReadSpan_of_all _ 8 fun j hj => hrp _ (Or.inr (Or.inl (within_builder_bal m a hfit_part hlt j hj)))
  have hbal_win : RAMWindow (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) 8 :=
    ramWindow_8_of_pointwise hram _ hbal_fit fun j hj =>
      hrp _ (Or.inr (Or.inl (within_builder_bal m a hfit_part hlt j hj)))
  have hbal_fit' : builderAddr m a (builderIndexVal m a) + builderBalanceOffset + 8 ≤ 2 ^ 64 := hbal_fit
  have hbal_al : (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)).toNat % 8 = 0 := by
    have hlt64 : builderAddr m a (builderIndexVal m a) + builderBalanceOffset < 2 ^ 64 := by omega
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    unfold builderAddr builderMemBytes builderBalanceOffset; omega
  have hbal_fit'' : builderAddr m a (builderIndexVal m a) + 72 + 8 ≤ 2 ^ 64 := hbal_fit'
  have hea0' : s0.reg 15#5 + 0x48#64 = addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    rw [hx15]; exact addr_add_nat _ _ (by omega)
  have hea0 : s0.reg 15#5 + (0x48#12 : BitVec 12).signExtend 64 =
      addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    have h48 : (0x48#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 builderBalanceOffset := by decide
    rw [hx15, h48, addr_add_nat _ _ (by unfold builderBalanceOffset; omega)]
  have hbal_val : read64Mem e.cpu.mem (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    have heq : read64Mem e.cpu.mem (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) =
        read64Mem m (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) := by
      simp only [read64Mem, hmem_m]
    rw [heq]; exact read64Mem_eq_ofNat_u64At m _ hbal_fit
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
  have hout_al : (addr a.out).toNat % 8 = 0 := by
    have hout_lt : a.out < 2 ^ 64 := by unfold Fits at hfit_out; omega
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout_lt]; exact hwo
  have hout_win : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_out fun j hj => (hwp _ (within_out a hfit_out j hj)).1
  have hout_apart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := by
    intro q hq hw
    apply hadm.dataApart q hw
    change Within e.base.toNat e.textBytes q
    rwa [htext]
  -- 0: ld t1, 0x48(a5)
  have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_i_ld_off a.preset sail0 s0 e.base (tailOff a.preset)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    0x0487b303#32 (cw_t00 a.preset) (nrvc_t00 a.preset) 0x48#12 15#5 6#5 (dec_ld6_72 sail0 hb0)
    hb0 hag0 hpl0 him hpc0 (hea0 ▸ hbal_win) (hea0 ▸ hbal_al) (hea0 ▸ hbal_span)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 iLd6_72 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1_eq ▸ hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs1_eq, cpuStep_ld6_72, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_ld6_72, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_x6 : s1.reg 6#5 = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hs1_eq, cpuStep_ld6_72, cpuPut_reg_eq _ (by decide), hea0', hmem0]; exact hbal_val
  have hs1_other : ∀ {r : Reg}, r ≠ 6#5 → s1.reg r = s0.reg r := by
    intro r hne; by_cases hz : r = 0#5
    · subst hz; rfl
    · rw [hs1_eq, cpuStep_ld6_72, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
  -- 1: sub t2, t1, t0
  have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
  obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_r_alu a.preset sail1 s1 e.base (tailOff a.preset + 0x04)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    0x405303b3#32 (cw_t04 a.preset) (nrvc_t04 a.preset) 5#5 6#5 7#5 .SUB (Or.inr (Or.inl rfl))
    (dec_sub7_6_5 sail1 hb1) hb1 hag1' hpl1 him hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 iSub7_6_5 := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead sail2 s2 := hs2_eq ▸ hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hs2_eq, cpuStep_sub7_6_5, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_sub7_6_5, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_x7 : s2.reg 7#5 = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) - BitVec.ofNat 64 w := by
    rw [hs2_eq, cpuStep_sub7_6_5, cpuPut_reg_eq _ (by decide), hs1_x6, hs1_other (by decide), hx5]
  have hs2_other : ∀ {r : Reg}, r ≠ 7#5 → s2.reg r = s1.reg r := by
    intro r hne; by_cases hz : r = 0#5
    · subst hz; rfl
    · rw [hs2_eq, cpuStep_sub7_6_5, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
  -- 2: bgeu t1, t0, +6
  have hpl2 : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hpl
  obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_bgeuTail a.preset sail2 s2 e.base (tailOff a.preset + 0x08)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (cw_t08 a.preset) (nrvc_t08 a.preset) hb2 hag2' hpl2 him hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 iBgeuTail := ⟨_, rfl⟩
  have hag3' : StateAgrees e.canRead sail3 s3 := hs3_eq ▸ hag3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_bgeuTail, hs2_mem]
  have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => hs3_eq ▸ cpuStep_bgeuTail_reg s2 r
  have ha0 : dataAccessesAt s0 iLd6_72 =
      [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩] := by
    rw [dataAccessesAt_ld, hea0]
  have htail_from_sd : ∀ (sailX : SailMachine) (sX : CPU),
      ScalarBoard sailX → StateAgrees e.canRead sailX sX →
      sX.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 0x0e) →
      sX.mem = e.cpu.mem →
      sX.reg 2#5 = e.cpu.reg 2#5 →
      sX.reg 7#5 = BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) →
      sX.reg 13#5 = addr a.out →
      (∀ r ∈ lp64dPreservedRegs, sX.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      sX.reg 1#5 = e.cpu.reg 1#5 →
      ∃ fSail fCpu evs_sd, SailWalk e.canRead sailX sX fSail fCpu evs_sd ∧
        (fCpu.reg 10#5).toNat = Status.OK ∧
        (∀ p, fCpu.mem p = store64Mem e.cpu.mem (addr a.out)
          (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) p) ∧
        evs_sd.flatMap Event.accesses = [⟨true, addr a.out, 8⟩] ∧
        evs_sd.length = 3 ∧
        (∀ ev ∈ evs_sd, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
        Returned e ⟨fSail, fCpu⟩ := by
    intro sailX sX hbX hagX hpcX hmemX hspX hx7X hx13X hpresX hraX
    have hplX : CodePlaced a.preset e.base sX.mem := hmemX ▸ hpl
    obtain ⟨sailY, hstepY, hbY, hagY⟩ := step_sd7_13 a.preset sailX sX e.base (tailOff a.preset + 0x0e)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      (cw_t0e a.preset) (nrvc_t0e a.preset) hbX hagX hplX him hpcX (hx13X ▸ hout_win) (hx13X ▸ hout_al)
    obtain ⟨sY, hsY_eq⟩ : ∃ sY : CPU, sY = cpuStep sX iSd7_13 := ⟨_, rfl⟩
    have hagY' : StateAgrees e.canRead sailY sY := hsY_eq ▸ hagY
    have hsY_pc : sY.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 0x12) := by
      rw [hsY_eq, cpuStep_sd7_13, cpuAdvance_pc, hpcX, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hsY_mem : sY.mem = store64Mem e.cpu.mem (addr a.out)
        (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) := by
      rw [hsY_eq, cpuStep_sd7_13]; dsimp only; rw [hmemX, hx13X, hx7X]
    have hsY_reg : ∀ r, sY.reg r = sX.reg r := fun r => hsY_eq ▸ cpuStep_sd7_13_reg sX r
    have hplY : CodePlaced a.preset e.base sY.mem := hsY_mem ▸ codePlaced_store64Mem a.preset e hpl a.out _ hout_apart hfit_out
    obtain ⟨sailZ, hstepZ, hbZ, hagZ⟩ := step_c_li a.preset sailY sY e.base (tailOff a.preset + 0x12)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      0x4501#16 (ch_t12 a.preset) (by decide) 0#6 10#5 (by decide)
      (dec_cli10_0 sailY hbY) hbY hagY' hplY him hsY_pc
    obtain ⟨sZ, hsZ_eq⟩ : ∃ sZ : CPU, sZ = cpuStep sY iCli10_0 := ⟨_, rfl⟩
    have hagZ' : StateAgrees e.canRead sailZ sZ := hsZ_eq ▸ hagZ
    have hsZ_pc : sZ.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 0x14) := by
      rw [hsZ_eq, cpuStep_cli10_0, cpuPut_pc, cpuAdvance_pc, hsY_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hsZ_mem : sZ.mem = sY.mem := by rw [hsZ_eq, cpuStep_cli10_0, cpuPut_mem, cpuAdvance_mem]
    have hsZ_x10 : sZ.reg 10#5 = 0#64 := by
      rw [hsZ_eq, cpuStep_cli10_0, cpuPut_reg_eq _ (by decide)]
    have hsZ_sp : sZ.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hsZ_eq, cpuStep_cli10_0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsY_reg, hspX]
    have hsZ_ra : sZ.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hsZ_eq, cpuStep_cli10_0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsY_reg, hraX]
    have hsZ_pres : ∀ r ∈ lp64dPreservedRegs, sZ.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have hne := lp64d_preserved_ne hr
      rw [hsZ_eq, cpuStep_cli10_0, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg, hsY_reg]
      exact hpresX r hr
    have hplZ : CodePlaced a.preset e.base sZ.mem := hsZ_mem ▸ hplY
    have hraZ_even : (sZ.reg 1#5).toNat % 2 = 0 := by rw [hsZ_ra]; exact hadm.raEven
    obtain ⟨fSail, hstepW, _, hagW⟩ := step_ret a.preset sailZ sZ e.base (tailOff a.preset + 0x14)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      (ch_t14 a.preset) hbZ hagZ' hplZ him hsZ_pc hraZ_even
    obtain ⟨fCpu, hf_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep sZ iRet := ⟨_, rfl⟩
    have hagW' : StateAgrees e.canRead fSail fCpu := hf_eq ▸ hagW
    let evs_sd : List Event := [⟨sX.pc, sX.reg 2#5, dataAccessesAt sX iSd7_13, none⟩,
                   ⟨sY.pc, sY.reg 2#5, dataAccessesAt sY iCli10_0, none⟩,
                   ⟨sZ.pc, sZ.reg 2#5, dataAccessesAt sZ iRet, none⟩]
    refine ⟨fSail, fCpu, evs_sd, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · refine GenericSailWalk.step rfl hstepY hsY_eq hagY' ?_
      refine GenericSailWalk.step rfl hstepZ hsZ_eq hagZ' ?_
      exact GenericSailWalk.last rfl hstepW hf_eq hagW'
    · rw [hf_eq, cpuStep_ret]; change (sZ.reg 10#5).toNat = _; rw [hsZ_x10]; rfl
    · intro p; rw [hf_eq, cpuStep_ret]; dsimp only; rw [hsZ_mem, hsY_mem]
    · have has : dataAccessesAt sX iSd7_13 = [⟨true, addr a.out, 8⟩] := by rw [dataAccessesAt_sd, hx13X]
      dsimp only [evs_sd, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [has]; simp [dataAccessesAt]
    · intro ev hev
      simp only [evs_sd, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> simp [hspX, hsY_reg, hsZ_sp]
    · refine ⟨?_, ?_⟩
      · rw [hf_eq, cpuStep_ret]; dsimp only; rw [hsZ_ra]
        change e.cpu.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
        exact mask1_eq_of_even _ hadm.raEven
      · intro r hr; rw [hf_eq, cpuStep_ret]; exact hsZ_pres r hr
  by_cases hle : w ≤ builderBalance m a (builderIndexVal m a)
  · -- Branch taken: `w ≤ bal`, jumps to `tailOff + 0x0e`
    have hcond : (s2.reg 5#5).toNat ≤ (s2.reg 6#5).toNat := by
      rw [hs2_other (r := 5#5) (by decide), hs1_other (by decide), hx5, hs2_other (r := 6#5) (by decide), hs1_x6,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hbal_lt]
      exact hle
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 0x0e) := by
      rw [hs3_eq, cpuStep_bgeuTail, ite_eq_left hcond, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs3_x7 : s3.reg 7#5 = BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
      rw [hs3_reg, hs2_x7]
      unfold saturatingSubNat
      by_cases hlt_w : w < builderBalance m a (builderIndexVal m a)
      · simp only [hlt_w, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        have hbv : BitVec.ofNat 64 w ≤ BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
          simp [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt]; exact hle
        rw [BitVec.toNat_sub_of_le hbv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega)]
      · have heq : w = builderBalance m a (builderIndexVal m a) := by omega
        rw [heq]; simp
    obtain ⟨fSail, fCpu, evs_sd, hw_sd, hst_sd, hmem_sd, hacc_sd, hlen_sd, hsp_sd, hret_sd⟩ :=
      htail_from_sd sail3 s3 hb3 hag3' hs3_pc hs3_mem
        (by rw [hs3_reg, hs2_other (r := 2#5) (by decide), hs1_other (by decide), hsp0])
        hs3_x7
        (by rw [hs3_reg, hs2_other (r := 13#5) (by decide), hs1_other (by decide), hx13])
        (fun r hr => by
          have hne := lp64d_preserved_ne hr
          rw [hs3_reg, hs2_other (r := BitVec.ofNat 5 r) hne.2.2.2.1, hs1_other hne.2.2.1]; exact hpres0 r hr)
        (by rw [hs3_reg, hs2_other (r := 1#5) (by decide), hs1_other (by decide), hra0])
    let evs : List Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iLd6_72, none⟩ ::
               ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iSub7_6_5, none⟩ ::
               ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBgeuTail, none⟩ :: evs_sd
    refine ⟨fSail, fCpu, evs, ?_, hst_sd, hmem_sd, ?_, ?_, ?_, hret_sd⟩
    · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
      refine GenericSailWalk.step rfl hstep1 hs2_eq hag2' ?_
      exact GenericSailWalk.step rfl hstep2 hs3_eq hag3' hw_sd
    · dsimp only [evs, List.flatMap_cons, List.flatMap_nil]
      rw [ha0]; simp [dataAccessesAt, hacc_sd]
    · simp only [evs, List.length_cons, hlen_sd, hle, ↓reduceIte]
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev
      · simp [hsp0]
      · simp [hs1_other (r := 2#5) (by decide), hsp0]
      · simp [hs2_other (r := 2#5) (by decide), hs1_other (r := 2#5) (by decide), hsp0]
      · exact hsp_sd ev hev
  · -- Branch not taken: `bal < w`, executes `c.li t2, 0` then falls to `sd`
    have hcond : ¬((s2.reg 5#5).toNat ≤ (s2.reg 6#5).toNat) := by
      rw [hs2_other (r := 5#5) (by decide), hs1_other (by decide), hx5, hs2_other (r := 6#5) (by decide), hs1_x6,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hbal_lt]
      exact hle
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 0x0c) := by
      rw [hs3_eq, cpuStep_bgeuTail, ite_eq_right hcond, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
    obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_c_li a.preset sail3 s3 e.base (tailOff a.preset + 0x0c)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      0x4381#16 (ch_t0c a.preset) (by decide) 0#6 7#5 (by decide)
      (dec_cli7_0 sail3 hb3) hb3 hag3' hpl3 him hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 iCli7_0 := ⟨_, rfl⟩
    have hag4' : StateAgrees e.canRead sail4 s4 := hs4_eq ▸ hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 0x0e) := by
      rw [hs4_eq, cpuStep_cli7_0, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_cli7_0, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_x7 : s4.reg 7#5 = BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
      unfold saturatingSubNat; simp only [show ¬(w < builderBalance m a (builderIndexVal m a)) by omega, ↓reduceIte]
      rw [hs4_eq, cpuStep_cli7_0, cpuPut_reg_eq _ (by decide)]
    have hs4_other : ∀ {r : Reg}, r ≠ 7#5 → s4.reg r = s3.reg r := by
      intro r hne; by_cases hz : r = 0#5
      · subst hz; rfl
      · rw [hs4_eq, cpuStep_cli7_0, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
    obtain ⟨fSail, fCpu, evs_sd, hw_sd, hst_sd, hmem_sd, hacc_sd, hlen_sd, hsp_sd, hret_sd⟩ :=
      htail_from_sd sail4 s4 hb4 hag4' hs4_pc hs4_mem
        (by rw [hs4_other (by decide), hs3_reg, hs2_other (r := 2#5) (by decide), hs1_other (by decide), hsp0])
        hs4_x7
        (by rw [hs4_other (by decide), hs3_reg, hs2_other (r := 13#5) (by decide), hs1_other (by decide), hx13])
        (fun r hr => by
          have hne := lp64d_preserved_ne hr
          rw [hs4_other hne.2.2.2.1, hs3_reg, hs2_other (r := BitVec.ofNat 5 r) hne.2.2.2.1, hs1_other hne.2.2.1]; exact hpres0 r hr)
        (by rw [hs4_other (by decide), hs3_reg, hs2_other (r := 1#5) (by decide), hs1_other (by decide), hra0])
    let evs : List Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iLd6_72, none⟩ ::
               ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iSub7_6_5, none⟩ ::
               ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBgeuTail, none⟩ ::
               ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCli7_0, none⟩ :: evs_sd
    refine ⟨fSail, fCpu, evs, ?_, hst_sd, hmem_sd, ?_, ?_, ?_, hret_sd⟩
    · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
      refine GenericSailWalk.step rfl hstep1 hs2_eq hag2' ?_
      refine GenericSailWalk.step rfl hstep2 hs3_eq hag3' ?_
      exact GenericSailWalk.step rfl hstep3 hs4_eq hag4' hw_sd
    · dsimp only [evs, List.flatMap_cons, List.flatMap_nil]
      rw [ha0]; simp [dataAccessesAt, hacc_sd]
    · simp only [evs, List.length_cons, hlen_sd, hle, ↓reduceIte]
    · intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hev
      · simp [hsp0]
      · simp [hs1_other (r := 2#5) (by decide), hsp0]
      · simp [hs2_other (r := 2#5) (by decide), hs1_other (r := 2#5) (by decide), hsp0]
      · simp [hs3_reg, hs2_other (r := 2#5) (by decide), hs1_other (r := 2#5) (by decide), hsp0]
      · exact hsp_sd ev hev

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textBytes = fetchTextBytes a.preset)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hpl : CodePlaced a.preset e.base e.cpu.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hlt : builderIndexVal m a < buildersCount m a) :
    ∀ (rem acc idx : Nat) (sail0 : SailMachine) (s0 : CPU),
      idx + rem = withdrawalsCount m a →
      acc < 2 ^ 64 →
      ScalarBoard sail0 →
      StateAgrees e.canRead sail0 s0 →
      s0.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      s0.mem = e.cpu.mem →
      s0.reg 2#5 = e.cpu.reg 2#5 →
      s0.reg 5#5 = BitVec.ofNat 64 acc →
      s0.reg 13#5 = addr a.out →
      s0.reg 14#5 = BitVec.ofNat 64 (namedValidatorIndex m a) →
      s0.reg 15#5 = addr (builderAddr m a (builderIndexVal m a)) →
      s0.reg 16#5 = BitVec.ofNat 64 rem →
      s0.reg 17#5 = addr (withdrawalAddr a idx) →
      (∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      s0.reg 1#5 = e.cpu.reg 1#5 →
      ∃ fSail fCpu evs, SailWalk e.canRead sail0 s0 fSail fCpu evs ∧
        (∀ w, withdrawnSumLoop m a acc rem idx = .ok w →
          (fCpu.reg 10#5).toNat = Status.OK ∧
          (∀ p, fCpu.mem p = store64Mem e.cpu.mem (addr a.out)
            (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) p) ∧
          evs.flatMap Event.accesses =
            expectedLoopAccesses m a acc rem idx ++
              [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
          evs.length = expectedLoopSteps m a acc rem idx +
            (if w ≤ builderBalance m a (builderIndexVal m a) then 6 else 7)) ∧
        (withdrawnSumLoop m a acc rem idx = .error .overflow →
          (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
          (∀ p, fCpu.mem p = e.cpu.mem p) ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem idx ∧
          evs.length = expectedLoopSteps m a acc rem idx) ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
        Returned e ⟨fSail, fCpu⟩ := by
  have hmem_m := hadm.memory
  have hrp := hadm.readPerm
  have hfit_w := hent.2.2.2.2.2.2.2.2.1
  intro rem
  induction rem with
  | zero =>
    intro acc idx sail0 s0 _ hacc_lt hb0 hag0 hpc0 hmem0 hsp0 hx5 hx13 hx14 hx15 hx16 hx17 hpres0 hra0
    have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_beqLoopEnd a.preset sail0 s0 e.base (loopOff a.preset)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      (cw_l00 a.preset) (nrvc_l00 a.preset) hb0 hag0 hpl0 him hpc0
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 iBeqLoopEnd := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1_eq ▸ hag1
    have hcond : s0.reg 16#5 = 0#64 := hx16
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      have htail_pc : ∀ p : Preset, BitVec.ofNat 64 (loopOff p) + 0x22#64 = BitVec.ofNat 64 (tailOff p) :=
        fun p => by cases p <;> decide
      rw [hs1_eq, cpuStep_beqLoopEnd, ite_eq_left hcond, hpc0, BitVec.add_assoc, htail_pc]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_beqLoopEnd, hmem0]
    have hs1_reg : ∀ r, s1.reg r = s0.reg r := fun r => hs1_eq ▸ cpuStep_beqLoopEnd_reg s0 r
    obtain ⟨fSail, fCpu, evs_t, hw_t, hst_t, hmem_t, hacc_t, hlen_t, hsp_t, hret_t⟩ :=
      eval_tail e m a hent hadm htext hram hpl him hlt hacc_lt sail1 s1 hb1 hag1' hs1_pc hs1_mem
        (by rw [hs1_reg, hsp0]) (by rw [hs1_reg, hx5]) (by rw [hs1_reg, hx13])
        (by rw [hs1_reg, hx15]) (fun r hr => by rw [hs1_reg]; exact hpres0 r hr)
        (by rw [hs1_reg, hra0])
    refine ⟨fSail, fCpu, ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iBeqLoopEnd, none⟩ :: evs_t,
      GenericSailWalk.step rfl hstep0 hs1_eq hag1' hw_t, ?_, ?_, ?_, hret_t⟩
    · intro w hw; simp only [withdrawnSumLoop] at hw; cases hw
      refine ⟨hst_t, hmem_t, ?_, ?_⟩
      · simp [dataAccessesAt, expectedLoopAccesses, hacc_t]
      · simp only [List.length_cons, expectedLoopSteps, hlen_t]; omega
    · intro herr; simp [withdrawnSumLoop] at herr
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · simp [hsp0]
      · exact hsp_t ev hev
  | succ rem' ih =>
    intro acc idx sail0 s0 hsum hacc_lt hb0 hag0 hpc0 hmem0 hsp0 hx5 hx13 hx14 hx15 hx16 hx17 hpres0 hra0
    have hidx_lt : idx < withdrawalsCount m a := by omega
    have hrem_lt : rem' + 1 < 2 ^ 64 := by
      have := GetBuilderBalanceAfterWithdrawals.u64At_lt m (a.withdrawals + 16); change withdrawalsCount m a < 2 ^ 64 at this; omega
    have hwval_fit : Fits (withdrawalAddr a idx + 8) 8 := fits_wdr_field m a hfit_w hidx_lt (by decide)
    have hwamt_fit : Fits (withdrawalAddr a idx + 40) 8 := fits_wdr_field m a hfit_w hidx_lt (by decide)
    have hwval_span : canReadSpan e.canRead (addr (withdrawalAddr a idx + 8)) 8 = true :=
      canReadSpan_of_all _ 8 fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx_lt (by decide) j hj))))
    have hwamt_span : canReadSpan e.canRead (addr (withdrawalAddr a idx + 40)) 8 = true :=
      canReadSpan_of_all _ 8 fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx_lt (by decide) j hj))))
    have hwval_win : RAMWindow (addr (withdrawalAddr a idx + 8)) 8 :=
      ramWindow_8_of_pointwise hram _ hwval_fit fun j hj =>
        hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx_lt (by decide) j hj))))
    have hwamt_win : RAMWindow (addr (withdrawalAddr a idx + 40)) 8 :=
      ramWindow_8_of_pointwise hram _ hwamt_fit fun j hj =>
        hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_field m a hfit_w hidx_lt (by decide) j hj))))
    have hwval_al : (addr (withdrawalAddr a idx + 8)).toNat % 8 = 0 := by
      have hwa_al : a.withdrawals % 8 = 0 := hent.2.2.2.2.2.2.2.1
      have hwval_fit' : withdrawalAddr a idx + 8 + 8 ≤ 2 ^ 64 := hwval_fit
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      have hlt64 : withdrawalAddr a idx + 8 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]; unfold withdrawalAddr withdrawalStride at hwval_fit' ⊢; omega
    have hwamt_al : (addr (withdrawalAddr a idx + 40)).toNat % 8 = 0 := by
      have hwa_al : a.withdrawals % 8 = 0 := hent.2.2.2.2.2.2.2.1
      have hwamt_fit' : withdrawalAddr a idx + 40 + 8 ≤ 2 ^ 64 := hwamt_fit
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      have hlt64 : withdrawalAddr a idx + 40 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]; unfold withdrawalAddr withdrawalStride at hwamt_fit' ⊢; omega
    have hea_wval : addr (withdrawalAddr a idx) + (8#12 : BitVec 12).signExtend 64 =
        addr (withdrawalAddr a idx + 8) := by
      have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
      rw [h8, addr_add_nat _ _ (by unfold Fits at hwval_fit; omega)]
    have hea_wamt : addr (withdrawalAddr a idx) + (40#12 : BitVec 12).signExtend 64 =
        addr (withdrawalAddr a idx + 40) := by
      have h40 : (40#12 : BitVec 12).signExtend 64 = 40#64 := by decide
      rw [h40, addr_add_nat _ _ (by unfold Fits at hwamt_fit; omega)]
    have hea_wnext : addr (withdrawalAddr a idx) + (0x30#12 : BitVec 12).signExtend 64 =
        addr (withdrawalAddr a (idx + 1)) := by
      have h30 : (0x30#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 48 := by decide
      rw [h30]; unfold Lantern.Reference.addr withdrawalAddr withdrawalStride
      rw [← BitVec.ofNat_add]; congr 1; rw [Nat.succ_mul]; omega
    have hwval_val : read64Mem e.cpu.mem (addr (withdrawalAddr a idx + 8)) =
        BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
      have heq : read64Mem e.cpu.mem (addr (withdrawalAddr a idx + 8)) =
          read64Mem m (addr (withdrawalAddr a idx + 8)) := by simp only [read64Mem, hmem_m]
      rw [heq]; exact read64Mem_eq_ofNat_u64At m _ hwval_fit
    have hwamt_val : read64Mem e.cpu.mem (addr (withdrawalAddr a idx + 40)) =
        BitVec.ofNat 64 (withdrawalAmount m a idx) := by
      have heq : read64Mem e.cpu.mem (addr (withdrawalAddr a idx + 40)) =
          read64Mem m (addr (withdrawalAddr a idx + 40)) := by simp only [read64Mem, hmem_m]
      rw [heq]; exact read64Mem_eq_ofNat_u64At m _ hwamt_fit
    have hwval_lt : withdrawalValidatorIndex m a idx < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
    have hnvi_lt : namedValidatorIndex m a < 2 ^ 64 := namedValidatorIndex_lt m a
    have hwamt_lt : withdrawalAmount m a idx < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
    -- 0: beq a6, x0, +0x22 (not taken)
    have hpl0 : CodePlaced a.preset e.base s0.mem := hmem0 ▸ hpl
    obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_beqLoopEnd a.preset sail0 s0 e.base (loopOff a.preset)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      (cw_l00 a.preset) (nrvc_l00 a.preset) hb0 hag0 hpl0 him hpc0
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 iBeqLoopEnd := ⟨_, rfl⟩
    have hag1' : StateAgrees e.canRead sail1 s1 := hs1_eq ▸ hag1
    have hnz : s0.reg 16#5 ≠ 0#64 := by
      rw [hx16]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht; omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 4) := by
      rw [hs1_eq, cpuStep_beqLoopEnd, ite_eq_right hnz, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_beqLoopEnd, hmem0]
    have hs1_reg : ∀ r, s1.reg r = s0.reg r := fun r => hs1_eq ▸ cpuStep_beqLoopEnd_reg s0 r
    -- 1: ld t1, 8(a7)
    have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
    have hea1 : s1.reg 17#5 + (8#12 : BitVec 12).signExtend 64 = addr (withdrawalAddr a idx + 8) := by
      rw [hs1_reg, hx17]; exact hea_wval
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_i_ld_off a.preset sail1 s1 e.base (loopOff a.preset + 0x04)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      0x0088b303#32 (cw_l04 a.preset) (nrvc_l04 a.preset) 8#12 17#5 6#5 (dec_ld6_8 sail1 hb1)
      hb1 hag1' hpl1 him hs1_pc (hea1 ▸ hwval_win) (hea1 ▸ hwval_al) (hea1 ▸ hwval_span)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 iLd6_8 := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2_eq ▸ hag2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 8) := by
      rw [hs2_eq, cpuStep_ld6_8, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_ld6_8, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_x6 : s2.reg 6#5 = BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
      rw [hs2_eq, cpuStep_ld6_8, cpuPut_reg_eq _ (by decide), show s1.reg 17#5 + 8#64 = addr (withdrawalAddr a idx + 8) from by rw [hs1_reg, hx17]; simpa using hea_wval, hs1_mem]; exact hwval_val
    have hs2_other : ∀ {r : Reg}, r ≠ 6#5 → s2.reg r = s1.reg r := by
      intro r hne; by_cases hz : r = 0#5
      · subst hz; rfl
      · rw [hs2_eq, cpuStep_ld6_8, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
    -- 2: bne t1, a4, +0x12
    have hpl2 : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hpl
    obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_bne6_14 a.preset sail2 s2 e.base (loopOff a.preset + 0x08)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
      (cw_l08 a.preset) (nrvc_l08 a.preset) hb2 hag2' hpl2 him hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 iBne6_14 := ⟨_, rfl⟩
    have hag3' : StateAgrees e.canRead sail3 s3 := hs3_eq ▸ hag3
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_bne6_14, hs2_mem]
    have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => hs3_eq ▸ cpuStep_bne6_14_reg s2 r
    have ha0 : dataAccessesAt s0 iBeqLoopEnd = [] := rfl
    have ha1 : dataAccessesAt s1 iLd6_8 = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] := by
      rw [dataAccessesAt_ld, hea1]
    have ha2 : dataAccessesAt s2 iBne6_14 = [] := rfl
    -- Continuation from `loopOff + 0x3a - 0x20 = loopOff + 0x1a` (`addi a7, a7, 0x30`)
    have hcont : ∀ (sailN : SailMachine) (sN : CPU) (acc' : Nat),
        acc' < 2 ^ 64 →
        ScalarBoard sailN →
        StateAgrees e.canRead sailN sN →
        sN.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1a) →
        sN.mem = e.cpu.mem →
        sN.reg 2#5 = e.cpu.reg 2#5 →
        sN.reg 5#5 = BitVec.ofNat 64 acc' →
        sN.reg 13#5 = addr a.out →
        sN.reg 14#5 = BitVec.ofNat 64 (namedValidatorIndex m a) →
        sN.reg 15#5 = addr (builderAddr m a (builderIndexVal m a)) →
        sN.reg 16#5 = BitVec.ofNat 64 (rem' + 1) →
        sN.reg 17#5 = addr (withdrawalAddr a idx) →
        (∀ r ∈ lp64dPreservedRegs, sN.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
        sN.reg 1#5 = e.cpu.reg 1#5 →
        ∃ fSail fCpu evs_n, SailWalk e.canRead sailN sN fSail fCpu evs_n ∧
          (∀ w, withdrawnSumLoop m a acc' rem' (idx + 1) = .ok w →
            (fCpu.reg 10#5).toNat = Status.OK ∧
            (∀ p, fCpu.mem p = store64Mem e.cpu.mem (addr a.out)
              (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) p) ∧
            evs_n.flatMap Event.accesses =
              expectedLoopAccesses m a acc' rem' (idx + 1) ++
                [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
                 ⟨true, addr a.out, 8⟩] ∧
            evs_n.length = 3 + expectedLoopSteps m a acc' rem' (idx + 1) +
              (if w ≤ builderBalance m a (builderIndexVal m a) then 6 else 7)) ∧
          (withdrawnSumLoop m a acc' rem' (idx + 1) = .error .overflow →
            (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
            (∀ p, fCpu.mem p = e.cpu.mem p) ∧
            evs_n.flatMap Event.accesses = expectedLoopAccesses m a acc' rem' (idx + 1) ∧
            evs_n.length = 3 + expectedLoopSteps m a acc' rem' (idx + 1)) ∧
          (∀ ev ∈ evs_n, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
          Returned e ⟨fSail, fCpu⟩ := by
      intro sailN sN acc' hacc'_lt hbN hagN hpcN hmemN hspN hx5N hx13N hx14N hx15N hx16N hx17N hpresN hraN
      -- 7: addi a7, a7, 0x30
      have hplN : CodePlaced a.preset e.base sN.mem := hmemN ▸ hpl
      obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_i_addi a.preset sailN sN e.base (loopOff a.preset + 0x1a)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        0x03088893#32 (cw_l1a a.preset) (nrvc_l1a a.preset) 0x30#12 17#5 17#5 (by decide)
        (dec_addi17_48 sailN hbN) hbN hagN hplN him hpcN
      obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep sN iAddi17_48 := ⟨_, rfl⟩
      have hag8' : StateAgrees e.canRead sail8 s8 := hs8_eq ▸ hag8
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1e) := by
        rw [hs8_eq, cpuStep_addi17_48, cpuPut_pc, cpuAdvance_pc, hpcN, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_addi17_48, cpuPut_mem, cpuAdvance_mem, hmemN]
      have hs8_x17 : s8.reg 17#5 = addr (withdrawalAddr a (idx + 1)) := by
        rw [hs8_eq, cpuStep_addi17_48, cpuPut_reg_eq _ (by decide), hx17N]; exact hea_wnext
      have hs8_other : ∀ {r : Reg}, r ≠ 17#5 → s8.reg r = sN.reg r := by
        intro r hne; by_cases hz : r = 0#5
        · subst hz; rfl
        · rw [hs8_eq, cpuStep_addi17_48, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
      -- 8: c.addi a6, -1
      have hpl8 : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hpl
      obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_c_addi a.preset sail8 s8 e.base (loopOff a.preset + 0x1e)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        0x187d#16 (ch_l1e a.preset) (by decide) 0x3f#6 16#5 (by decide)
        (dec_caddi16_m1 sail8 hb8) hb8 hag8' hpl8 him hs8_pc
      obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 iCaddi16_m1 := ⟨_, rfl⟩
      have hag9' : StateAgrees e.canRead sail9 s9 := hs9_eq ▸ hag9
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x20) := by
        rw [hs9_eq, cpuStep_caddi16_m1, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
      have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_eq, cpuStep_caddi16_m1, cpuPut_mem, cpuAdvance_mem, hs8_mem]
      have hs9_x16 : s9.reg 16#5 = BitVec.ofNat 64 rem' := by
        rw [hs9_eq, cpuStep_caddi16_m1, cpuPut_reg_eq _ (by decide), hs8_other (by decide), hx16N]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt,
          show ((-1#64 : Addr)).toNat = 2 ^ 64 - 1 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
        have hmul : rem' + 1 + (2 ^ 64 - 1) = rem' + 2 ^ 64 := by omega
        rw [hmul, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
      have hs9_other : ∀ {r : Reg}, r ≠ 16#5 → s9.reg r = s8.reg r := by
        intro r hne; by_cases hz : r = 0#5
        · subst hz; rfl
        · rw [hs9_eq, cpuStep_caddi16_m1, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
      -- 9: c.j loop
      have hpl9 : CodePlaced a.preset e.base s9.mem := hs9_mem ▸ hpl
      obtain ⟨sail10, hstep9, hb10, hag10⟩ := step_cjLoop a.preset sail9 s9 e.base (loopOff a.preset + 0x20)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        (ch_l20 a.preset) hb9 hag9' hpl9 him hs9_pc
      obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 iCjLoop := ⟨_, rfl⟩
      have hag10' : StateAgrees e.canRead sail10 s10 := hs10_eq ▸ hag10
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
        have hcj : ∀ p : Preset, BitVec.ofNat 64 (loopOff p + 0x20) + (-0x20#64 : Addr) = BitVec.ofNat 64 (loopOff p) :=
          fun p => by cases p <;> decide
        rw [hs10_eq, cpuStep_cjLoop, hs9_pc, BitVec.add_assoc, hcj]
      have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuStep_cjLoop, hs9_mem]
      have hs10_reg : ∀ r, s10.reg r = s9.reg r := fun r => hs10_eq ▸ cpuStep_cjLoop_reg s9 r
      have hpres10 : ∀ {r : Reg}, r ≠ 16#5 → r ≠ 17#5 → s10.reg r = sN.reg r := by
        intro r hr16 hr17; rw [hs10_reg, hs9_other (r := r) hr16, hs8_other (r := r) hr17]
      obtain ⟨fSail, fCpu, evs_ih, hw_ih, hok_ih, hov_ih, hsp_ih, hret_ih⟩ :=
        ih acc' (idx + 1) sail10 s10 (by omega) hacc'_lt hb10 hag10' hs10_pc hs10_mem
          (by rw [hpres10 (by decide) (by decide), hspN])
          (by rw [hpres10 (by decide) (by decide), hx5N])
          (by rw [hpres10 (by decide) (by decide), hx13N])
          (by rw [hpres10 (by decide) (by decide), hx14N])
          (by rw [hpres10 (by decide) (by decide), hx15N])
          (by rw [hs10_reg, hs9_x16])
          (by rw [hs10_reg, hs9_other (by decide), hs8_x17])
          (fun r hr => by have hne := lp64d_preserved_ne hr; rw [hpres10 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2]; exact hpresN r hr)
          (by rw [hpres10 (by decide) (by decide), hraN])
      let evs_n : List Event := ⟨sN.pc, sN.reg 2#5, dataAccessesAt sN iAddi17_48, none⟩ ::
                   ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCaddi16_m1, none⟩ ::
                   ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCjLoop, none⟩ :: evs_ih
      refine ⟨fSail, fCpu, evs_n, ?_, ?_, ?_, ?_, hret_ih⟩
      · refine GenericSailWalk.step rfl hstep7 hs8_eq hag8' ?_
        refine GenericSailWalk.step rfl hstep8 hs9_eq hag9' ?_
        exact GenericSailWalk.step rfl hstep9 hs10_eq hag10' hw_ih
      · intro w hw
        obtain ⟨h1, h2, h3, h4⟩ := hok_ih w hw
        refine ⟨h1, h2, ?_, ?_⟩
        · simp [evs_n, dataAccessesAt, h3]
        · simp only [evs_n, List.length_cons, h4]; omega
      · intro herr
        obtain ⟨h1, h2, h3, h4⟩ := hov_ih herr
        refine ⟨h1, h2, ?_, ?_⟩
        · simp [evs_n, dataAccessesAt, h3]
        · simp only [evs_n, List.length_cons, h4]; omega
      · intro ev hev
        simp only [evs_n, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev
        · simp [hspN]
        · simp [hs8_other (r := 2#5) (by decide), hspN]
        · simp [hs9_other (r := 2#5) (by decide), hs8_other (r := 2#5) (by decide), hspN]
        · exact hsp_ih ev hev
    by_cases heq : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
    · -- Match: `bne` NOT taken
      have hcond : ¬(s2.reg 6#5 ≠ s2.reg 14#5) := by
        rw [hs2_x6, hs2_other (r := 14#5) (by decide), hs1_reg, hx14, heq]; exact fun h => h rfl
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x0c) := by
        rw [hs3_eq, cpuStep_bne6_14, ite_eq_right hcond, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
      -- 3: ld t1, 0x28(a7)
      have hpl3 : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hpl
      have hea3 : s3.reg 17#5 + (40#12 : BitVec 12).signExtend 64 = addr (withdrawalAddr a idx + 40) := by
        rw [hs3_reg, hs2_other (r := 17#5) (by decide), hs1_reg, hx17]; exact hea_wamt
      obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_i_ld_off a.preset sail3 s3 e.base (loopOff a.preset + 0x0c)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        0x0288b303#32 (cw_l0c a.preset) (nrvc_l0c a.preset) 40#12 17#5 6#5 (dec_ld6_40 sail3 hb3)
        hb3 hag3' hpl3 him hs3_pc (hea3 ▸ hwamt_win) (hea3 ▸ hwamt_al) (hea3 ▸ hwamt_span)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 iLd6_40 := ⟨_, rfl⟩
      have hag4' : StateAgrees e.canRead sail4 s4 := hs4_eq ▸ hag4
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x10) := by
        rw [hs4_eq, cpuStep_ld6_40, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_ld6_40, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_x6 : s4.reg 6#5 = BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs4_eq, cpuStep_ld6_40, cpuPut_reg_eq _ (by decide), show s3.reg 17#5 + 40#64 = addr (withdrawalAddr a idx + 40) from by rw [hs3_reg, hs2_other (r := 17#5) (by decide), hs1_reg, hx17]; simpa using hea_wamt, hs3_mem]; exact hwamt_val
      have hs4_other : ∀ {r : Reg}, r ≠ 6#5 → s4.reg r = s3.reg r := by
        intro r hne; by_cases hz : r = 0#5
        · subst hz; rfl
        · rw [hs4_eq, cpuStep_ld6_40, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
      -- 4: add t2, t0, t1
      have hpl4 : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hpl
      obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_r_alu a.preset sail4 s4 e.base (loopOff a.preset + 0x10)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        0x006283b3#32 (cw_l10 a.preset) (nrvc_l10 a.preset) 6#5 5#5 7#5 .ADD (Or.inl rfl)
        (dec_add7_5_6 sail4 hb4) hb4 hag4' hpl4 him hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iAdd7_5_6 := ⟨_, rfl⟩
      have hag5' : StateAgrees e.canRead sail5 s5 := hs5_eq ▸ hag5
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x14) := by
        rw [hs5_eq, cpuStep_add7_5_6, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_add7_5_6, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_x7 : s5.reg 7#5 = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
        rw [hs5_eq, cpuStep_add7_5_6, cpuPut_reg_eq _ (by decide),
          hs4_other (by decide), hs3_reg, hs2_other (r := 5#5) (by decide), hs1_reg, hx5, hs4_x6]
        exact (BitVec.ofNat_add _ _).symm
      have hs5_other : ∀ {r : Reg}, r ≠ 7#5 → s5.reg r = s4.reg r := by
        intro r hne; by_cases hz : r = 0#5
        · subst hz; rfl
        · rw [hs5_eq, cpuStep_add7_5_6, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
      -- 5: bltu t2, t0, +0x24
      have hpl5 : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hpl
      obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_bltuErrOv a.preset sail5 s5 e.base (loopOff a.preset + 0x14)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        (cw_l14 a.preset) (nrvc_l14 a.preset) hb5 hag5' hpl5 him hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 iBltuErrOv := ⟨_, rfl⟩
      have hag6' : StateAgrees e.canRead sail6 s6 := hs6_eq ▸ hag6
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_bltuErrOv, hs5_mem]
      have hs6_reg : ∀ r, s6.reg r = s5.reg r := fun r => hs6_eq ▸ cpuStep_bltuErrOv_reg s5 r
      have hpres6 : ∀ {r : Reg}, r ≠ 6#5 → r ≠ 7#5 → s6.reg r = s0.reg r := by
        intro r hr6 hr7
        rw [hs6_reg, hs5_other (r := r) hr7, hs4_other hr6, hs3_reg, hs2_other (r := r) hr6, hs1_reg]
      have ha3 : dataAccessesAt s3 iLd6_40 = [⟨false, addr (withdrawalAddr a idx + 40), 8⟩] := by
        rw [dataAccessesAt_ld, hea3]
      have ha4 : dataAccessesAt s4 iAdd7_5_6 = [] := rfl
      have ha5 : dataAccessesAt s5 iBltuErrOv = [] := rfl
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · -- No overflow (`bltu` NOT taken)
        have hcond_ov : ¬((s5.reg 7#5).toNat < (s5.reg 5#5).toNat) := by
          rw [hs5_x7, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (r := 5#5) (by decide),
            hs1_reg, hx5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt hacc_lt]
          omega
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x18) := by
          rw [hs6_eq, cpuStep_bltuErrOv, ite_eq_right hcond_ov, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
        -- 6: c.mv t0, t2
        have hpl6 : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hpl
        obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_cmv5_7 a.preset sail6 s6 e.base (loopOff a.preset + 0x18)
          (by cases a.preset <;> decide) (by cases a.preset <;> decide)
          (ch_l18 a.preset) hb6 hag6' hpl6 him hs6_pc
        obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 iCmv5_7 := ⟨_, rfl⟩
        have hag7' : StateAgrees e.canRead sail7 s7 := hs7_eq ▸ hag7
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1a) := by
          rw [hs7_eq, cpuStep_cmv5_7, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_cmv5_7, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_x5 : s7.reg 5#5 = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs7_eq, cpuStep_cmv5_7, cpuPut_reg_eq _ (by decide), hs6_reg, hs5_x7]
        have hs7_other : ∀ {r : Reg}, r ≠ 5#5 → s7.reg r = s6.reg r := by
          intro r hne; by_cases hz : r = 0#5
          · subst hz; rfl
          · rw [hs7_eq, cpuStep_cmv5_7, cpuPut_reg_ne _ hz hne, cpuAdvance_reg]
        have hpres7 : ∀ {r : Reg}, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s7.reg r = s0.reg r := by
          intro r hr5 hr6 hr7; rw [hs7_other (r := r) hr5, hpres6 hr6 hr7]
        have ha6 : dataAccessesAt s6 iCmv5_7 = [] := rfl
        obtain ⟨fSail, fCpu, evs_n, hw_n, hok_n, hov_n, hsp_n, hret_n⟩ :=
          hcont sail7 s7 (acc + withdrawalAmount m a idx) hov hb7 hag7' hs7_pc hs7_mem
            (by rw [hpres7 (by decide) (by decide) (by decide), hsp0])
            hs7_x5
            (by rw [hpres7 (by decide) (by decide) (by decide), hx13])
            (by rw [hpres7 (by decide) (by decide) (by decide), hx14])
            (by rw [hpres7 (by decide) (by decide) (by decide), hx15])
            (by rw [hpres7 (by decide) (by decide) (by decide), hx16])
            (by rw [hpres7 (by decide) (by decide) (by decide), hx17])
            (fun r hr => by
              have hne := lp64d_preserved_ne hr
              rw [hpres7 hne.2.1 hne.2.2.1 hne.2.2.2.1]; exact hpres0 r hr)
            (by rw [hpres7 (by decide) (by decide) (by decide), hra0])
        let evs : List Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iBeqLoopEnd, none⟩ ::
                   ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLd6_8, none⟩ ::
                   ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBne6_14, none⟩ ::
                   ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLd6_40, none⟩ ::
                   ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iAdd7_5_6, none⟩ ::
                   ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iBltuErrOv, none⟩ ::
                   ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCmv5_7, none⟩ :: evs_n
        refine ⟨fSail, fCpu, evs, ?_, ?_, ?_, ?_, hret_n⟩
        · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
          refine GenericSailWalk.step rfl hstep1 hs2_eq hag2' ?_
          refine GenericSailWalk.step rfl hstep2 hs3_eq hag3' ?_
          refine GenericSailWalk.step rfl hstep3 hs4_eq hag4' ?_
          refine GenericSailWalk.step rfl hstep4 hs5_eq hag5' ?_
          refine GenericSailWalk.step rfl hstep5 hs6_eq hag6' ?_
          exact GenericSailWalk.step rfl hstep6 hs7_eq hag7' hw_n
        · intro w hw
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw
          obtain ⟨h1, h2, h3, h4⟩ := hok_n w hw
          refine ⟨h1, h2, ?_, ?_⟩
          · simp [evs, expectedLoopAccesses, heq, hov, ha0, ha1, ha2, ha3, ha4, ha5, ha6, h3]
          · have hst_eq : expectedLoopSteps m a acc (rem' + 1) idx =
                10 + expectedLoopSteps m a (acc + withdrawalAmount m a idx) rem' (idx + 1) := by
              rw [show expectedLoopSteps m a acc (rem' + 1) idx =
                  (if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
                    let sum := acc + withdrawalAmount m a idx
                    if sum < 2 ^ 64 then 10 + expectedLoopSteps m a sum rem' (idx + 1) else 8
                  else 6 + expectedLoopSteps m a acc rem' (idx + 1)) from rfl]
              simp only [heq, hov, ↓reduceIte]
            simp only [evs, List.length_cons, h4, hst_eq]; omega
        · intro herr
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at herr
          obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
          refine ⟨h1, h2, ?_, ?_⟩
          · simp [evs, expectedLoopAccesses, heq, hov, ha0, ha1, ha2, ha3, ha4, ha5, ha6, h3]
          · have hst_eq : expectedLoopSteps m a acc (rem' + 1) idx =
                10 + expectedLoopSteps m a (acc + withdrawalAmount m a idx) rem' (idx + 1) := by
              rw [show expectedLoopSteps m a acc (rem' + 1) idx =
                  (if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
                    let sum := acc + withdrawalAmount m a idx
                    if sum < 2 ^ 64 then 10 + expectedLoopSteps m a sum rem' (idx + 1) else 8
                  else 6 + expectedLoopSteps m a acc rem' (idx + 1)) from rfl]
              simp only [heq, hov, ↓reduceIte]
            simp only [evs, List.length_cons, h4, hst_eq]; omega
        · intro ev hev
          simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
          · simp [hsp0]
          · simp [hs1_reg, hsp0]
          · simp [hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hs3_reg, hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hs4_other (r := 2#5) (by decide), hs3_reg, hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hs5_other (r := 2#5) (by decide), hs4_other (r := 2#5) (by decide), hs3_reg, hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hpres6 (r := 2#5) (by decide) (by decide), hsp0]
          · exact hsp_n ev hev
      · -- Overflow (`bltu` taken -> `errOvOff`)
        have hcond_ov : (s5.reg 7#5).toNat < (s5.reg 5#5).toNat := by
          rw [hs5_x7, hs5_other (by decide), hs4_other (by decide), hs3_reg, hs2_other (r := 5#5) (by decide),
            hs1_reg, hx5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt]
          have hge : 2 ^ 64 ≤ acc + withdrawalAmount m a idx := by omega
          have hlt2 : acc + withdrawalAmount m a idx < 2 ^ 64 + acc := by omega
          have hmod : (acc + withdrawalAmount m a idx) % 2 ^ 64 = acc + withdrawalAmount m a idx - 2 ^ 64 := by
            rw [← Nat.mod_add_div (acc + withdrawalAmount m a idx) (2 ^ 64)]
            have hd : (acc + withdrawalAmount m a idx) / 2 ^ 64 = 1 := by
              exact Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hd]; omega
          rw [hmod]; omega
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (errOvOff a.preset) := by
          have hov_pc : ∀ p : Preset, BitVec.ofNat 64 (loopOff p + 0x14) + 0x24#64 = BitVec.ofNat 64 (errOvOff p) :=
            fun p => by cases p <;> decide
          rw [hs6_eq, cpuStep_bltuErrOv, ite_eq_left hcond_ov, hs5_pc, BitVec.add_assoc, hov_pc]
        obtain ⟨fSail, fCpu, evs_e, hw_e, hst_e, hmem_e, hacc_e, hlen_e, hsp_e, hret_e⟩ :=
          eval_err_ov e m a hadm hpl him sail6 s6 hb6 hag6' hs6_pc hs6_mem
            (by rw [hpres6 (by decide) (by decide), hsp0])
            (fun r hr => by have hne := lp64d_preserved_ne hr; rw [hpres6 hne.2.2.1 hne.2.2.2.1]; exact hpres0 r hr)
            (by rw [hpres6 (by decide) (by decide), hra0])
        let evs : List Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iBeqLoopEnd, none⟩ ::
                   ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLd6_8, none⟩ ::
                   ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBne6_14, none⟩ ::
                   ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLd6_40, none⟩ ::
                   ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iAdd7_5_6, none⟩ ::
                   ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iBltuErrOv, none⟩ :: evs_e
        refine ⟨fSail, fCpu, evs, ?_, ?_, ?_, ?_, hret_e⟩
        · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
          refine GenericSailWalk.step rfl hstep1 hs2_eq hag2' ?_
          refine GenericSailWalk.step rfl hstep2 hs3_eq hag3' ?_
          refine GenericSailWalk.step rfl hstep3 hs4_eq hag4' ?_
          refine GenericSailWalk.step rfl hstep4 hs5_eq hag5' ?_
          exact GenericSailWalk.step rfl hstep5 hs6_eq hag6' hw_e
        · intro w hw; simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw; cases hw
        · intro _
          refine ⟨hst_e, hmem_e, ?_, ?_⟩
          · simp [evs, expectedLoopAccesses, heq, hov, ha0, ha1, ha2, ha3, ha4, ha5, hacc_e]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, hlen_e]; try omega
        · intro ev hev
          simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
          · simp [hsp0]
          · simp [hs1_reg, hsp0]
          · simp [hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hs3_reg, hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hs4_other (r := 2#5) (by decide), hs3_reg, hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · simp [hs5_other (r := 2#5) (by decide), hs4_other (r := 2#5) (by decide), hs3_reg, hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
          · exact hsp_e ev hev
    · -- Mismatch (`bne` taken to `loopOff + 0x1a`)
      have hcond : s2.reg 6#5 ≠ s2.reg 14#5 := by
        rw [hs2_x6, hs2_other (r := 14#5) (by decide), hs1_reg, hx14]
        intro hbv; apply heq
        have ht := congrArg BitVec.toNat hbv
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwval_lt, Nat.mod_eq_of_lt hnvi_lt] at ht
        exact ht
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1a) := by
        rw [hs3_eq, cpuStep_bne6_14, ite_eq_left hcond, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
      have hpres3 : ∀ {r : Reg}, r ≠ 6#5 → s3.reg r = s0.reg r := by
        intro r hr6; rw [hs3_reg, hs2_other (r := r) hr6, hs1_reg]
      obtain ⟨fSail, fCpu, evs_n, hw_n, hok_n, hov_n, hsp_n, hret_n⟩ :=
        hcont sail3 s3 acc hacc_lt hb3 hag3' hs3_pc hs3_mem
          (by rw [hpres3 (by decide), hsp0])
          (by rw [hpres3 (by decide), hx5])
          (by rw [hpres3 (by decide), hx13])
          (by rw [hpres3 (by decide), hx14])
          (by rw [hpres3 (by decide), hx15])
          (by rw [hpres3 (by decide), hx16])
          (by rw [hpres3 (by decide), hx17])
          (fun r hr => by have hne := lp64d_preserved_ne hr; rw [hpres3 hne.2.2.1]; exact hpres0 r hr)
          (by rw [hpres3 (by decide), hra0])
      let evs : List Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iBeqLoopEnd, none⟩ ::
                 ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLd6_8, none⟩ ::
                 ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBne6_14, none⟩ :: evs_n
      refine ⟨fSail, fCpu, evs, ?_, ?_, ?_, ?_, hret_n⟩
      · refine GenericSailWalk.step rfl hstep0 hs1_eq hag1' ?_
        refine GenericSailWalk.step rfl hstep1 hs2_eq hag2' ?_
        exact GenericSailWalk.step rfl hstep2 hs3_eq hag3' hw_n
      · intro w hw
        simp only [withdrawnSumLoop, heq, ↓reduceIte] at hw
        obtain ⟨h1, h2, h3, h4⟩ := hok_n w hw
        refine ⟨h1, h2, ?_, ?_⟩
        · simp [evs, expectedLoopAccesses, heq, ha0, ha1, ha2, h3]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · intro herr
        simp only [withdrawnSumLoop, heq, ↓reduceIte] at herr
        obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
        refine ⟨h1, h2, ?_, ?_⟩
        · simp [evs, expectedLoopAccesses, heq, ha0, ha1, ha2, h3]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev
        · simp [hsp0]
        · simp [hs1_reg, hsp0]
        · simp [hs2_other (r := 2#5) (by decide), hs1_reg, hsp0]
        · exact hsp_n ev hev

private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ sail10 s10 evs, SailPrefix e.canRead e.sail e.cpu sail10 s10 evs ∧
      ScalarBoard sail10 ∧ StateAgrees e.canRead sail10 s10 ∧
      s10.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset) ∧
      s10.mem = e.cpu.mem ∧
      s10.reg 1#5 = e.cpu.reg 1#5 ∧
      s10.reg 2#5 = e.cpu.reg 2#5 ∧
      s10.reg 10#5 = e.cpu.reg 10#5 ∧
      s10.reg 12#5 = e.cpu.reg 12#5 ∧
      s10.reg 13#5 = e.cpu.reg 13#5 ∧
      s10.reg 14#5 = BitVec.ofNat 64 (builderIndexVal m a) ∧
      s10.reg 15#5 = addr (a.state + buildersPartOffset m a) ∧
      s10.reg 16#5 = BitVec.ofNat 64 (buildersCount m a) ∧
      (∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩] ∧
      evs.length = 10 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  obtain ⟨v, _, hvp, hvImg⟩ := hfix
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hb0 : ScalarBoard e.sail := (hvImg.2.2.2.1 ▸ hadm.board).1
  have hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hvImg.2.2.2.1 ▸ hadm.board).2
  have hag0 : StateAgrees e.canRead e.sail e.cpu := hvImg.2.2.1 ▸ hadm.view
  have hmem_m := hadm.memory
  have hmem_eq : e.cpu.mem = m := funext hmem_m
  have hpc0 : e.cpu.pc = e.base + 0#64 := by rw [hadm.pc, hvImg.2.1]
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_bi : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hx10 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hadm.argRegs 0 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have hx11 : e.cpu.reg 11#5 = addr a.builderIndex := by
    simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hadm.argRegs 1 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have hx12 : e.cpu.reg 12#5 = addr a.withdrawals := by
    simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hadm.argRegs 2 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have hx13 : e.cpu.reg 13#5 = addr a.out := by
    simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hadm.argRegs 3 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have hwin_bi : RAMWindow (e.cpu.reg 11#5) 8 := by
    rw [hx11]
    exact ramWindow_8_of_pointwise hram _ hfit_bi
      (fun j hj => hadm.readPerm _ (Or.inr (Or.inr (Or.inl (within_builder_idx a hfit_bi j hj)))))
  have hal_bi : (e.cpu.reg 11#5).toNat % 8 = 0 := by
    rw [hx11]
    unfold Fits at hfit_bi
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.builderIndex < 2 ^ 64)]
    exact hent.2.2.2.2.2.1
  have hspan_bi : canReadSpan e.canRead (e.cpu.reg 11#5) 8 = true := by
    rw [hx11]
    exact canReadSpan_of_all _ 8
      (fun j hj => hadm.readPerm _ (Or.inr (Or.inr (Or.inl (within_builder_idx a hfit_bi j hj)))))
  have hoff0 : 0x00 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  obtain ⟨sail1, hstep0, hb1, hag1⟩ := step_cld14 a.preset e.sail e.cpu e.base 0x00
    hoff0 (by decide) (ch_00 a.preset) hb0 hag0 hpl him hpc0 hwin_bi hal_bi hspan_bi
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu iCld14 := ⟨_, rfl⟩
  have hag1' : StateAgrees e.canRead sail1 s1 := hs1_eq ▸ hag1
  have ha0 : dataAccessesAt e.cpu iCld14 = [⟨false, addr a.builderIndex, 8⟩] := by
    rw [dataAccessesAt_c_ld14, hx11]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by
    rw [hs1_eq, cpuStep_cld14, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_cld14, cpuPut_mem, cpuAdvance_mem]
  have hs1_x14 : s1.reg 14#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs1_eq, cpuStep_cld14, cpuPut_reg_eq _ (by decide), hx11, hmem_eq,
      read64Mem_eq_ofNat_u64At m _ hfit_bi]; rfl
  have hs1_other : ∀ {r : Reg}, r ≠ 14#5 → s1.reg r = e.cpu.reg r := by
    intro r hr; by_cases hr0 : r = 0#5
    · subst hr0; rw [hs1_eq, cpuStep_cld14]; rfl
    · rw [hs1_eq, cpuStep_cld14, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
  have hpl1 : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hpl
  have hfit_bc := fits_state_field a hfit_st _ (builders_count_offset_fits a.preset)
  have hwin_bc : RAMWindow (addr (a.state + buildersCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_bc
      (fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st _ (builders_count_offset_fits a.preset) j hj)))
  have hspan_bc : canReadSpan e.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8
      (fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st _ (builders_count_offset_fits a.preset) j hj)))
  have hal_bc : (addr (a.state + buildersCountOffset a.preset)).toNat % 8 = 0 := by
    have hst8 := hent.1
    have hfit_bc' : a.state + buildersCountOffset a.preset + 8 ≤ 2 ^ 64 := hfit_bc
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rcases hpr : a.preset with _ | _ <;> simp only [hpr, buildersCountOffset, buildersOffset] at hfit_bc' ⊢
    · rw [Nat.mod_eq_of_lt (by omega : a.state + (2737400 + 8) < 2 ^ 64)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : a.state + (10616 + 8) < 2 ^ 64)]; omega
  have hfit_bo := fits_state_field a hfit_st _ (builders_offset_fits a.preset)
  have hwin_bo : RAMWindow (addr (a.state + buildersOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hram _ hfit_bo
      (fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st _ (builders_offset_fits a.preset) j hj)))
  have hspan_bo : canReadSpan e.canRead (addr (a.state + buildersOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8
      (fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st _ (builders_offset_fits a.preset) j hj)))
  have hal_bo : (addr (a.state + buildersOffset a.preset)).toNat % 8 = 0 := by
    have hst8 := hent.1
    have hfit_bo' : a.state + buildersOffset a.preset + 8 ≤ 2 ^ 64 := hfit_bo
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rcases hpr : a.preset with _ | _ <;> simp only [hpr, buildersOffset] at hfit_bo' ⊢
    · rw [Nat.mod_eq_of_lt (by omega : a.state + 2737400 < 2 ^ 64)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : a.state + 10616 < 2 ^ 64)]; omega
  cases hp : a.preset
  · -- `.mainnet` (`bodyOff = 0x20`)
    have hpl1' : CodePlaced .mainnet e.base s1.mem := hp ▸ hpl1
    have him' : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ him
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_lui17 sail1 s1 e.base 0x02
      (by decide) (by decide) mw_02 nrvc_m02 hb1 hag1' hpl1' him' hs1_pc
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 iLui17 := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2_eq ▸ hag2
    have ha1 : dataAccessesAt s1 iLui17 = [] := rfl
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
      rw [hs2_eq, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_x17 : s2.reg 17#5 = 0x29c000#64 := by rw [hs2_eq, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
    have hs2_other : ∀ {r : Reg}, r ≠ 17#5 → s2.reg r = s1.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs2_eq, cpuStep_lui17]; rfl
      · rw [hs2_eq, cpuStep_lui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl2 : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ (hp ▸ hpl)
    obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_i_addi .mainnet sail2 s2 e.base 0x06
      (by decide) (by decide) _ mw_06 nrvc_m06 0x500#12 17#5 17#5 (by decide)
      (dec_addi17_500 sail2 hb2) hb2 hag2' hpl2 him' hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 (iAddi17 0x500#12) := ⟨_, rfl⟩
    have hag3' : StateAgrees e.canRead sail3 s3 := hs3_eq ▸ hag3
    have ha2 : dataAccessesAt s2 (iAddi17 0x500#12) = [] := rfl
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
      rw [hs3_eq, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_x17 : s3.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
      rw [hs3_eq, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hs2_x17]; decide
    have hs3_other : ∀ {r : Reg}, r ≠ 17#5 → s3.reg r = s2.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs3_eq, cpuStep_addi17]; rfl
      · rw [hs3_eq, cpuStep_addi17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl3 : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ (hp ▸ hpl)
    obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_c_add .mainnet sail3 s3 e.base 0x0a
      (by decide) (by decide) _ mh_0a (by decide) 17#5 10#5 (by decide) (by decide)
      (dec_cadd17_10 sail3 hb3) hb3 hag3' hpl3 him' hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 iCadd17_10 := ⟨_, rfl⟩
    have hag4' : StateAgrees e.canRead sail4 s4 := hs4_eq ▸ hag4
    have ha3 : dataAccessesAt s3 iCadd17_10 = [] := rfl
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs4_eq, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_x17 : s4.reg 17#5 = addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs4_eq, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide), hs3_x17,
        hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10]
      simp only [addr, Lantern.Reference.addr]; rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
    have hs4_other : ∀ {r : Reg}, r ≠ 17#5 → s4.reg r = s3.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs4_eq, cpuStep_cadd17_10]; rfl
      · rw [hs4_eq, cpuStep_cadd17_10, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl4 : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ (hp ▸ hpl)
    have hs4_addr_bc : s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
        addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs4_x17]; simp
    obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_i_ld_off .mainnet sail4 s4 e.base 0x0c
      (by decide) (by decide) _ mw_0c nrvc_m0c 0#12 17#5 16#5
      (dec_ld16_17 sail4 hb4) hb4 hag4' hpl4 him' hs4_pc
      (by rw [hs4_addr_bc]; exact hp ▸ hwin_bc)
      (by rw [hs4_addr_bc]; exact hp ▸ hal_bc)
      (by rw [hs4_addr_bc]; exact hp ▸ hspan_bc)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iLd16_17 := ⟨_, rfl⟩
    have hag5' : StateAgrees e.canRead sail5 s5 := hs5_eq ▸ hag5
    have ha4 : dataAccessesAt s4 iLd16_17 = [⟨false, addr (a.state + buildersCountOffset .mainnet), 8⟩] := by
      rw [dataAccessesAt_ld, hs4_addr_bc]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs5_eq, cpuStep_ld16_17, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_ld16_17, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_x16 : s5.reg 16#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs5_eq, cpuStep_ld16_17, cpuPut_reg_eq _ (by decide), hs4_addr_bc, hs4_mem, hmem_eq]
      have hfit_bc' := hp ▸ hfit_bc
      rw [read64Mem_eq_ofNat_u64At m _ hfit_bc']; simp [buildersCount, hp]
    have hs5_other : ∀ {r : Reg}, r ≠ 16#5 → s5.reg r = s4.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs5_eq, cpuStep_ld16_17]; rfl
      · rw [hs5_eq, cpuStep_ld16_17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl5 : CodePlaced .mainnet e.base s5.mem := hs5_mem ▸ (hp ▸ hpl)
    obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_lui17 sail5 s5 e.base 0x10
      (by decide) (by decide) mw_10 nrvc_m10 hb5 hag5' hpl5 him' hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 iLui17 := ⟨_, rfl⟩
    have hag6' : StateAgrees e.canRead sail6 s6 := hs6_eq ▸ hag6
    have ha5 : dataAccessesAt s5 iLui17 = [] := rfl
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs6_eq, cpuStep_lui17, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_lui17, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_x17 : s6.reg 17#5 = 0x29c000#64 := by rw [hs6_eq, cpuStep_lui17, cpuPut_reg_eq _ (by decide)]
    have hs6_other : ∀ {r : Reg}, r ≠ 17#5 → s6.reg r = s5.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs6_eq, cpuStep_lui17]; rfl
      · rw [hs6_eq, cpuStep_lui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl6 : CodePlaced .mainnet e.base s6.mem := hs6_mem ▸ (hp ▸ hpl)
    obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_i_addi .mainnet sail6 s6 e.base 0x14
      (by decide) (by decide) _ mw_14 nrvc_m14 0x4f8#12 17#5 17#5 (by decide)
      (dec_addi17_4f8 sail6 hb6) hb6 hag6' hpl6 him' hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 (iAddi17 0x4f8#12) := ⟨_, rfl⟩
    have hag7' : StateAgrees e.canRead sail7 s7 := hs7_eq ▸ hag7
    have ha6 : dataAccessesAt s6 (iAddi17 0x4f8#12) = [] := rfl
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by
      rw [hs7_eq, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_x17 : s7.reg 17#5 = BitVec.ofNat 64 (buildersOffset .mainnet) := by
      rw [hs7_eq, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hs6_x17]; decide
    have hs7_other : ∀ {r : Reg}, r ≠ 17#5 → s7.reg r = s6.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs7_eq, cpuStep_addi17]; rfl
      · rw [hs7_eq, cpuStep_addi17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl7 : CodePlaced .mainnet e.base s7.mem := hs7_mem ▸ (hp ▸ hpl)
    obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_c_add .mainnet sail7 s7 e.base 0x18
      (by decide) (by decide) _ mh_18 (by decide) 17#5 10#5 (by decide) (by decide)
      (dec_cadd17_10 sail7 hb7) hb7 hag7' hpl7 him' hs7_pc
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 iCadd17_10 := ⟨_, rfl⟩
    have hag8' : StateAgrees e.canRead sail8 s8 := hs8_eq ▸ hag8
    have ha7 : dataAccessesAt s7 iCadd17_10 = [] := rfl
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
      rw [hs8_eq, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_x17 : s8.reg 17#5 = addr (a.state + buildersOffset .mainnet) := by
      rw [hs8_eq, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide), hs7_x17,
        hs7_other (by decide), hs6_other (by decide), hs5_other (by decide),
        hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10]
      simp only [addr, Lantern.Reference.addr]; rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
    have hs8_other : ∀ {r : Reg}, r ≠ 17#5 → s8.reg r = s7.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs8_eq, cpuStep_cadd17_10]; rfl
      · rw [hs8_eq, cpuStep_cadd17_10, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl8 : CodePlaced .mainnet e.base s8.mem := hs8_mem ▸ (hp ▸ hpl)
    have hs8_addr_bo : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
        addr (a.state + buildersOffset .mainnet) := by
      rw [hs8_x17]; simp
    obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_i_ld_off .mainnet sail8 s8 e.base 0x1a
      (by decide) (by decide) _ mw_1a nrvc_m1a 0#12 17#5 15#5
      (dec_ld15_17 sail8 hb8) hb8 hag8' hpl8 him' hs8_pc
      (by rw [hs8_addr_bo]; exact hp ▸ hwin_bo)
      (by rw [hs8_addr_bo]; exact hp ▸ hal_bo)
      (by rw [hs8_addr_bo]; exact hp ▸ hspan_bo)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 iLd15_17 := ⟨_, rfl⟩
    have hag9' : StateAgrees e.canRead sail9 s9 := hs9_eq ▸ hag9
    have ha8 : dataAccessesAt s8 iLd15_17 = [⟨false, addr (a.state + buildersOffset .mainnet), 8⟩] := by
      rw [dataAccessesAt_ld, hs8_addr_bo]
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1e := by
      rw [hs9_eq, cpuStep_ld15_17, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_eq, cpuStep_ld15_17, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_x15 : s9.reg 15#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs9_eq, cpuStep_ld15_17, cpuPut_reg_eq _ (by decide), hs8_addr_bo, hs8_mem, hmem_eq]
      have hfit_bo' := hp ▸ hfit_bo
      rw [read64Mem_eq_ofNat_u64At m _ hfit_bo']; simp [buildersPartOffset, hp]
    have hs9_other : ∀ {r : Reg}, r ≠ 15#5 → s9.reg r = s8.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs9_eq, cpuStep_ld15_17]; rfl
      · rw [hs9_eq, cpuStep_ld15_17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl9 : CodePlaced .mainnet e.base s9.mem := hs9_mem ▸ (hp ▸ hpl)
    obtain ⟨sail10, hstep9, hb10, hag10⟩ := step_c_add .mainnet sail9 s9 e.base 0x1e
      (by decide) (by decide) _ mh_1e (by decide) 15#5 10#5 (by decide) (by decide)
      (dec_cadd15_10 sail9 hb9) hb9 hag9' hpl9 him' hs9_pc
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 iCadd15_10 := ⟨_, rfl⟩
    have hag10' : StateAgrees e.canRead sail10 s10 := hs10_eq ▸ hag10
    have ha9 : dataAccessesAt s9 iCadd15_10 = [] := rfl
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (bodyOff .mainnet) := by
      rw [hs10_eq, cpuStep_cadd15_10, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuStep_cadd15_10, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_other : ∀ {r : Reg}, r ≠ 15#5 → s10.reg r = s9.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs10_eq, cpuStep_cadd15_10]; rfl
      · rw [hs10_eq, cpuStep_cadd15_10, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpass_low : ∀ {r : Reg}, r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → r ≠ 17#5 → s10.reg r = e.cpu.reg r := by
      intro r h14 h15 h16 h17
      rw [hs10_other h15, hs9_other h15, hs8_other h17, hs7_other h17, hs6_other h17,
        hs5_other h16, hs4_other h17, hs3_other h17, hs2_other h17, hs1_other h14]
    have hs10_x15 : s10.reg 15#5 = addr (a.state + buildersPartOffset m a) := by
      rw [hs10_eq, cpuStep_cadd15_10, cpuPut_reg_eq _ (by decide), hs9_x15,
        hs9_other (by decide), hs8_other (by decide), hs7_other (by decide),
        hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
        hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10]
      simp only [addr, Lantern.Reference.addr]; rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
    have hs10_x14 : s10.reg 14#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs10_other (by decide), hs9_other (by decide), hs8_other (by decide), hs7_other (by decide),
        hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide),
        hs2_other (by decide), hs1_x14]
    have hs10_x16 : s10.reg 16#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs10_other (by decide), hs9_other (by decide), hs8_other (by decide), hs7_other (by decide),
        hs6_other (by decide), hs5_x16]
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCld14, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLui17, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iAddi17 0x500#12), none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCadd17_10, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLd16_17, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLui17, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iAddi17 0x4f8#12), none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCadd17_10, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd15_17, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCadd15_10, none⟩]
    refine ⟨sail10, s10, evs, ?_, hb10, hag10', hp ▸ hs10_pc, hs10_mem,
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hs10_x14, hs10_x15, hs10_x16, ?_, ?_, rfl, ?_⟩
    · refine SailPrefix.step rfl hstep0 hs1_eq hag1'
        (SailPrefix.step rfl hstep1 hs2_eq hag2'
        (SailPrefix.step rfl hstep2 hs3_eq hag3'
        (SailPrefix.step rfl hstep3 hs4_eq hag4'
        (SailPrefix.step rfl hstep4 hs5_eq hag5'
        (SailPrefix.step rfl hstep5 hs6_eq hag6'
        (SailPrefix.step rfl hstep6 hs7_eq hag7'
        (SailPrefix.step rfl hstep7 hs8_eq hag8'
        (SailPrefix.step rfl hstep8 hs9_eq hag9'
        (SailPrefix.step rfl hstep9 hs10_eq hag10' SailPrefix.nil)))))))))
    · intro r hr; have hne := lp64d_preserved_ne hr
      exact hpass_low hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2
    · simp only [evs, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9,
        List.append_nil, List.nil_append, List.cons_append]
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, hs1_other (r := 2#5) (by decide)⟩
      · exact ⟨rfl, by rw [hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
  · -- `.minimal` (`bodyOff = 0x1c`)
    have hpl1' : CodePlaced .minimal e.base s1.mem := hp ▸ hpl1
    have him' : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ him
    obtain ⟨sail2, hstep1, hb2, hag2⟩ := step_clui17 sail1 s1 e.base 0x02
      (by decide) (by decide) nh_02 hb1 hag1' hpl1' him' hs1_pc
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 iClui17 := ⟨_, rfl⟩
    have hag2' : StateAgrees e.canRead sail2 s2 := hs2_eq ▸ hag2
    have ha1 : dataAccessesAt s1 iClui17 = [] := rfl
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x04 := by
      rw [hs2_eq, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_x17 : s2.reg 17#5 = 0x3000#64 := by rw [hs2_eq, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
    have hs2_other : ∀ {r : Reg}, r ≠ 17#5 → s2.reg r = s1.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs2_eq, cpuStep_clui17]; rfl
      · rw [hs2_eq, cpuStep_clui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl2 : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ (hp ▸ hpl)
    obtain ⟨sail3, hstep2, hb3, hag3⟩ := step_i_addi .minimal sail2 s2 e.base 0x04
      (by decide) (by decide) _ nw_04 nrvc_n04 0x980#12 17#5 17#5 (by decide)
      (dec_addi17_980 sail2 hb2) hb2 hag2' hpl2 him' hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 (iAddi17 0x980#12) := ⟨_, rfl⟩
    have hag3' : StateAgrees e.canRead sail3 s3 := hs3_eq ▸ hag3
    have ha2 : dataAccessesAt s2 (iAddi17 0x980#12) = [] := rfl
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs3_eq, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_x17 : s3.reg 17#5 = BitVec.ofNat 64 (buildersCountOffset .minimal) := by
      rw [hs3_eq, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hs2_x17]; decide
    have hs3_other : ∀ {r : Reg}, r ≠ 17#5 → s3.reg r = s2.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs3_eq, cpuStep_addi17]; rfl
      · rw [hs3_eq, cpuStep_addi17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl3 : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ (hp ▸ hpl)
    obtain ⟨sail4, hstep3, hb4, hag4⟩ := step_c_add .minimal sail3 s3 e.base 0x08
      (by decide) (by decide) _ nh_08 (by decide) 17#5 10#5 (by decide) (by decide)
      (dec_cadd17_10 sail3 hb3) hb3 hag3' hpl3 him' hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 iCadd17_10 := ⟨_, rfl⟩
    have hag4' : StateAgrees e.canRead sail4 s4 := hs4_eq ▸ hag4
    have ha3 : dataAccessesAt s3 iCadd17_10 = [] := rfl
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0a := by
      rw [hs4_eq, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_x17 : s4.reg 17#5 = addr (a.state + buildersCountOffset .minimal) := by
      rw [hs4_eq, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide), hs3_x17,
        hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10]
      simp only [addr, Lantern.Reference.addr]; rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
    have hs4_other : ∀ {r : Reg}, r ≠ 17#5 → s4.reg r = s3.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs4_eq, cpuStep_cadd17_10]; rfl
      · rw [hs4_eq, cpuStep_cadd17_10, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl4 : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ (hp ▸ hpl)
    have hs4_addr_bc : s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
        addr (a.state + buildersCountOffset .minimal) := by
      rw [hs4_x17]; simp
    obtain ⟨sail5, hstep4, hb5, hag5⟩ := step_i_ld_off .minimal sail4 s4 e.base 0x0a
      (by decide) (by decide) _ nw_0a nrvc_n0a 0#12 17#5 16#5
      (dec_ld16_17 sail4 hb4) hb4 hag4' hpl4 him' hs4_pc
      (by rw [hs4_addr_bc]; exact hp ▸ hwin_bc)
      (by rw [hs4_addr_bc]; exact hp ▸ hal_bc)
      (by rw [hs4_addr_bc]; exact hp ▸ hspan_bc)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iLd16_17 := ⟨_, rfl⟩
    have hag5' : StateAgrees e.canRead sail5 s5 := hs5_eq ▸ hag5
    have ha4 : dataAccessesAt s4 iLd16_17 = [⟨false, addr (a.state + buildersCountOffset .minimal), 8⟩] := by
      rw [dataAccessesAt_ld, hs4_addr_bc]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs5_eq, cpuStep_ld16_17, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_ld16_17, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_x16 : s5.reg 16#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs5_eq, cpuStep_ld16_17, cpuPut_reg_eq _ (by decide), hs4_addr_bc, hs4_mem, hmem_eq]
      have hfit_bc' := hp ▸ hfit_bc
      rw [read64Mem_eq_ofNat_u64At m _ hfit_bc']; simp [buildersCount, hp]
    have hs5_other : ∀ {r : Reg}, r ≠ 16#5 → s5.reg r = s4.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs5_eq, cpuStep_ld16_17]; rfl
      · rw [hs5_eq, cpuStep_ld16_17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl5 : CodePlaced .minimal e.base s5.mem := hs5_mem ▸ (hp ▸ hpl)
    obtain ⟨sail6, hstep5, hb6, hag6⟩ := step_clui17 sail5 s5 e.base 0x0e
      (by decide) (by decide) nh_0e hb5 hag5' hpl5 him' hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 iClui17 := ⟨_, rfl⟩
    have hag6' : StateAgrees e.canRead sail6 s6 := hs6_eq ▸ hag6
    have ha5 : dataAccessesAt s5 iClui17 = [] := rfl
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs6_eq, cpuStep_clui17, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_clui17, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_x17 : s6.reg 17#5 = 0x3000#64 := by rw [hs6_eq, cpuStep_clui17, cpuPut_reg_eq _ (by decide)]
    have hs6_other : ∀ {r : Reg}, r ≠ 17#5 → s6.reg r = s5.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs6_eq, cpuStep_clui17]; rfl
      · rw [hs6_eq, cpuStep_clui17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl6 : CodePlaced .minimal e.base s6.mem := hs6_mem ▸ (hp ▸ hpl)
    obtain ⟨sail7, hstep6, hb7, hag7⟩ := step_i_addi .minimal sail6 s6 e.base 0x10
      (by decide) (by decide) _ nw_10 nrvc_n10 0x978#12 17#5 17#5 (by decide)
      (dec_addi17_978 sail6 hb6) hb6 hag6' hpl6 him' hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 (iAddi17 0x978#12) := ⟨_, rfl⟩
    have hag7' : StateAgrees e.canRead sail7 s7 := hs7_eq ▸ hag7
    have ha6 : dataAccessesAt s6 (iAddi17 0x978#12) = [] := rfl
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs7_eq, cpuStep_addi17, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_addi17, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_x17 : s7.reg 17#5 = BitVec.ofNat 64 (buildersOffset .minimal) := by
      rw [hs7_eq, cpuStep_addi17, cpuPut_reg_eq _ (by decide), hs6_x17]; decide
    have hs7_other : ∀ {r : Reg}, r ≠ 17#5 → s7.reg r = s6.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs7_eq, cpuStep_addi17]; rfl
      · rw [hs7_eq, cpuStep_addi17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl7 : CodePlaced .minimal e.base s7.mem := hs7_mem ▸ (hp ▸ hpl)
    obtain ⟨sail8, hstep7, hb8, hag8⟩ := step_c_add .minimal sail7 s7 e.base 0x14
      (by decide) (by decide) _ nh_14 (by decide) 17#5 10#5 (by decide) (by decide)
      (dec_cadd17_10 sail7 hb7) hb7 hag7' hpl7 him' hs7_pc
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 iCadd17_10 := ⟨_, rfl⟩
    have hag8' : StateAgrees e.canRead sail8 s8 := hs8_eq ▸ hag8
    have ha7 : dataAccessesAt s7 iCadd17_10 = [] := rfl
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x16 := by
      rw [hs8_eq, cpuStep_cadd17_10, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_cadd17_10, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_x17 : s8.reg 17#5 = addr (a.state + buildersOffset .minimal) := by
      rw [hs8_eq, cpuStep_cadd17_10, cpuPut_reg_eq _ (by decide), hs7_x17,
        hs7_other (by decide), hs6_other (by decide), hs5_other (by decide),
        hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10]
      simp only [addr, Lantern.Reference.addr]; rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
    have hs8_other : ∀ {r : Reg}, r ≠ 17#5 → s8.reg r = s7.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs8_eq, cpuStep_cadd17_10]; rfl
      · rw [hs8_eq, cpuStep_cadd17_10, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl8 : CodePlaced .minimal e.base s8.mem := hs8_mem ▸ (hp ▸ hpl)
    have hs8_addr_bo : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
        addr (a.state + buildersOffset .minimal) := by
      rw [hs8_x17]; simp
    obtain ⟨sail9, hstep8, hb9, hag9⟩ := step_i_ld_off .minimal sail8 s8 e.base 0x16
      (by decide) (by decide) _ nw_16 nrvc_n16 0#12 17#5 15#5
      (dec_ld15_17 sail8 hb8) hb8 hag8' hpl8 him' hs8_pc
      (by rw [hs8_addr_bo]; exact hp ▸ hwin_bo)
      (by rw [hs8_addr_bo]; exact hp ▸ hal_bo)
      (by rw [hs8_addr_bo]; exact hp ▸ hspan_bo)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 iLd15_17 := ⟨_, rfl⟩
    have hag9' : StateAgrees e.canRead sail9 s9 := hs9_eq ▸ hag9
    have ha8 : dataAccessesAt s8 iLd15_17 = [⟨false, addr (a.state + buildersOffset .minimal), 8⟩] := by
      rw [dataAccessesAt_ld, hs8_addr_bo]
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1a := by
      rw [hs9_eq, cpuStep_ld15_17, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_eq, cpuStep_ld15_17, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_x15 : s9.reg 15#5 = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs9_eq, cpuStep_ld15_17, cpuPut_reg_eq _ (by decide), hs8_addr_bo, hs8_mem, hmem_eq]
      have hfit_bo' := hp ▸ hfit_bo
      rw [read64Mem_eq_ofNat_u64At m _ hfit_bo']; simp [buildersPartOffset, hp]
    have hs9_other : ∀ {r : Reg}, r ≠ 15#5 → s9.reg r = s8.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs9_eq, cpuStep_ld15_17]; rfl
      · rw [hs9_eq, cpuStep_ld15_17, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl9 : CodePlaced .minimal e.base s9.mem := hs9_mem ▸ (hp ▸ hpl)
    obtain ⟨sail10, hstep9, hb10, hag10⟩ := step_c_add .minimal sail9 s9 e.base 0x1a
      (by decide) (by decide) _ nh_1a (by decide) 15#5 10#5 (by decide) (by decide)
      (dec_cadd15_10 sail9 hb9) hb9 hag9' hpl9 him' hs9_pc
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 iCadd15_10 := ⟨_, rfl⟩
    have hag10' : StateAgrees e.canRead sail10 s10 := hs10_eq ▸ hag10
    have ha9 : dataAccessesAt s9 iCadd15_10 = [] := rfl
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (bodyOff .minimal) := by
      rw [hs10_eq, cpuStep_cadd15_10, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuStep_cadd15_10, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_other : ∀ {r : Reg}, r ≠ 15#5 → s10.reg r = s9.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs10_eq, cpuStep_cadd15_10]; rfl
      · rw [hs10_eq, cpuStep_cadd15_10, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpass_low : ∀ {r : Reg}, r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → r ≠ 17#5 → s10.reg r = e.cpu.reg r := by
      intro r h14 h15 h16 h17
      rw [hs10_other h15, hs9_other h15, hs8_other h17, hs7_other h17, hs6_other h17,
        hs5_other h16, hs4_other h17, hs3_other h17, hs2_other h17, hs1_other h14]
    have hs10_x15 : s10.reg 15#5 = addr (a.state + buildersPartOffset m a) := by
      rw [hs10_eq, cpuStep_cadd15_10, cpuPut_reg_eq _ (by decide), hs9_x15,
        hs9_other (by decide), hs8_other (by decide), hs7_other (by decide),
        hs6_other (by decide), hs5_other (by decide), hs4_other (by decide),
        hs3_other (by decide), hs2_other (by decide), hs1_other (by decide), hx10]
      simp only [addr, Lantern.Reference.addr]; rw [BitVec.add_comm]; exact (BitVec.ofNat_add _ _).symm
    have hs10_x14 : s10.reg 14#5 = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs10_other (by decide), hs9_other (by decide), hs8_other (by decide), hs7_other (by decide),
        hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide),
        hs2_other (by decide), hs1_x14]
    have hs10_x16 : s10.reg 16#5 = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs10_other (by decide), hs9_other (by decide), hs8_other (by decide), hs7_other (by decide),
        hs6_other (by decide), hs5_x16]
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCld14, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iClui17, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iAddi17 0x980#12), none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCadd17_10, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iLd16_17, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iClui17, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iAddi17 0x978#12), none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCadd17_10, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd15_17, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCadd15_10, none⟩]
    refine ⟨sail10, s10, evs, ?_, hb10, hag10', hp ▸ hs10_pc, hs10_mem,
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hpass_low (by decide) (by decide) (by decide) (by decide),
      hs10_x14, hs10_x15, hs10_x16, ?_, ?_, rfl, ?_⟩
    · refine SailPrefix.step rfl hstep0 hs1_eq hag1'
        (SailPrefix.step rfl hstep1 hs2_eq hag2'
        (SailPrefix.step rfl hstep2 hs3_eq hag3'
        (SailPrefix.step rfl hstep3 hs4_eq hag4'
        (SailPrefix.step rfl hstep4 hs5_eq hag5'
        (SailPrefix.step rfl hstep5 hs6_eq hag6'
        (SailPrefix.step rfl hstep6 hs7_eq hag7'
        (SailPrefix.step rfl hstep7 hs8_eq hag8'
        (SailPrefix.step rfl hstep8 hs9_eq hag9'
        (SailPrefix.step rfl hstep9 hs10_eq hag10' SailPrefix.nil)))))))))
    · intro r hr; have hne := lp64d_preserved_ne hr
      exact hpass_low hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2
    · simp only [evs, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9,
        List.append_nil, List.nil_append, List.cons_append]
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, hs1_other (r := 2#5) (by decide)⟩
      · exact ⟨rfl, by rw [hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩
      · exact ⟨rfl, by rw [hs9_other (by decide), hs8_other (by decide), hs7_other (by decide), hs6_other (by decide), hs5_other (by decide), hs4_other (by decide), hs3_other (by decide), hs2_other (by decide), hs1_other (by decide)]⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  obtain ⟨v, _, hvp, hvImg⟩ := hfix
  have htext : e.textBytes = fetchTextBytes a.preset := by
    rw [hvImg.1, hvp]
  have hpl : CodePlaced a.preset e.base e.cpu.mem := by
    have hp := hvImg.2.2.2.2.1 ▸ hadm.placed; rwa [hvp] at hp
  have him : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hvImg.2.2.2.2.2.1 ▸ hadm.imageRead; rwa [hvp] at hi
  have hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hvImg.2.2.2.1 ▸ hadm.board).2
  have hmem_m := hadm.memory
  have hmem_eq : e.cpu.mem = m := funext hmem_m
  have hrp := hadm.readPerm
  have hwp := hadm.writePerm
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_bld : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_bi : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hw8_ent : a.withdrawals % 8 = 0 := hent.2.2.2.2.2.2.2.1
  have hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals) := hent.2.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.2.2.1
  have hfit_wc := fits_wdr_cnt m a hfit_w
  obtain ⟨sail10, s10, evs_p, hpre_p, hb10, hag10, hpc10, hmem10, h10_ra, h10_sp, h10_a0, h10_a2, h10_a3,
    h10_x14, h10_x15, h10_x16, h10_pres, hacc_p, hlen_p, hsp_p⟩ :=
    eval_prefix e m a hent ⟨v, ‹_›, hvp, hvImg⟩ hadm
  have hpl10 : CodePlaced a.preset e.base s10.mem := hmem10 ▸ hpl
  have hoff10 : bodyOff a.preset + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hev10 : bodyOff a.preset % 2 = 0 := by cases a.preset <;> decide
  obtain ⟨sail11, hstep10, hb11, hag11⟩ := step_bgeuErrIdx a.preset sail10 s10 e.base (bodyOff a.preset)
    hoff10 hev10 (cw_b00 a.preset) (nrvc_b00 a.preset) hb10 hag10 hpl10 him hpc10
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : CPU, s11 = cpuStep s10 iBgeuErrIdx := ⟨_, rfl⟩
  have hag11' : StateAgrees e.canRead sail11 s11 := hs11_eq ▸ hag11
  have ha10 : dataAccessesAt s10 iBgeuErrIdx = [] := rfl
  have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_eq, cpuStep_bgeuErrIdx, hmem10]
  have hs11_reg : ∀ r, s11.reg r = s10.reg r := fun r => by rw [hs11_eq, cpuStep_bgeuErrIdx_reg]
  have hbidx_lt : builderIndexVal m a < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m a.builderIndex
  have hbcnt_lt : buildersCount m a < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m (a.state + buildersCountOffset a.preset)
  have hpre_reads : ∀ da ∈ [⟨false, addr a.builderIndex, 8⟩,
      ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
      ⟨false, addr (a.state + buildersOffset a.preset), 8⟩],
      da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
    intro da hda
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inr (Or.inl (within_builder_idx a hfit_bi j hj)))
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inl (within_state_field a hfit_st _ (builders_count_offset_fits a.preset) j hj)
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inl (within_state_field a hfit_st _ (builders_offset_fits a.preset) j hj)
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · -- `builderIndexVal < buildersCount`: fall through to `bodyOff + 0x04`
    have hcond : ¬(s10.reg 16#5).toNat ≤ (s10.reg 14#5).toNat := by
      rw [h10_x14, h10_x16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbidx_lt, Nat.mod_eq_of_lt hbcnt_lt]; omega
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x04) := by
      rw [hs11_eq, cpuStep_bgeuErrIdx, ite_eq_right hcond, cpuAdvance_pc, hpc10, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hpl11 : CodePlaced a.preset e.base s11.mem := hs11_mem ▸ hpl
    have hoff11 : bodyOff a.preset + 0x04 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev11 : (bodyOff a.preset + 0x04) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail12, hstep11, hb12, hag12⟩ := step_i_addi a.preset sail11 s11 e.base (bodyOff a.preset + 0x04)
      hoff11 hev11 _ (cw_b04 a.preset) (nrvc_b04 a.preset) 0x060#12 0#5 16#5 (by decide)
      (dec_addi16_96 sail11 hb11) hb11 hag11' hpl11 him hs11_pc
    obtain ⟨s12, hs12_eq⟩ : ∃ s12 : CPU, s12 = cpuStep s11 iAddi16_96 := ⟨_, rfl⟩
    have hag12' : StateAgrees e.canRead sail12 s12 := hs12_eq ▸ hag12
    have ha11 : dataAccessesAt s11 iAddi16_96 = [] := rfl
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x08) := by
      rw [hs12_eq, cpuStep_addi16_96, cpuPut_pc, cpuAdvance_pc, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12_eq, cpuStep_addi16_96, cpuPut_mem, cpuAdvance_mem, hs11_mem]
    have hs12_x16 : s12.reg 16#5 = 96#64 := by
      rw [hs12_eq, cpuStep_addi16_96, cpuPut_reg_eq _ (by decide)]; rfl
    have hs12_other : ∀ {r : Reg}, r ≠ 16#5 → s12.reg r = s11.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs12_eq, cpuStep_addi16_96]; rfl
      · rw [hs12_eq, cpuStep_addi16_96, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl12 : CodePlaced a.preset e.base s12.mem := hs12_mem ▸ hpl
    have hoff12 : bodyOff a.preset + 0x08 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev12 : (bodyOff a.preset + 0x08) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail13, hstep12, hb13, hag13⟩ := step_mul16 a.preset sail12 s12 e.base (bodyOff a.preset + 0x08)
      hoff12 hev12 (cw_b08 a.preset) (nrvc_b08 a.preset) hb12 hag12' hpl12 him hs12_pc
    obtain ⟨s13, hs13_eq⟩ : ∃ s13 : CPU, s13 = cpuStep s12 iMul16 := ⟨_, rfl⟩
    have hag13' : StateAgrees e.canRead sail13 s13 := hs13_eq ▸ hag13
    have ha12 : dataAccessesAt s12 iMul16 = [] := rfl
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x0c) := by
      rw [hs13_eq, cpuStep_mul16, cpuPut_pc, cpuAdvance_pc, hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13_eq, cpuStep_mul16, cpuPut_mem, cpuAdvance_mem, hs12_mem]
    have hs13_x16 : s13.reg 16#5 = BitVec.ofNat 64 (builderIndexVal m a * builderMemBytes) := by
      rw [hs13_eq, cpuStep_mul16, cpuPut_reg_eq _ (by decide), hs12_other (by decide), hs11_reg, h10_x14, hs12_x16]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbidx_lt, builderMemBytes]
      rw [Nat.mod_eq_of_lt (by decide : 96 < 2 ^ 64), Nat.mod_mod]
    have hs13_other : ∀ {r : Reg}, r ≠ 16#5 → s13.reg r = s12.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs13_eq, cpuStep_mul16]; rfl
      · rw [hs13_eq, cpuStep_mul16, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl13 : CodePlaced a.preset e.base s13.mem := hs13_mem ▸ hpl
    have hoff13 : bodyOff a.preset + 0x0c + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev13 : (bodyOff a.preset + 0x0c) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail14, hstep13, hb14, hag14⟩ := step_c_add a.preset sail13 s13 e.base (bodyOff a.preset + 0x0c)
      hoff13 hev13 _ (ch_b0c a.preset) (by decide) 15#5 16#5 (by decide) (by decide)
      (dec_cadd15_16 sail13 hb13) hb13 hag13' hpl13 him hs13_pc
    obtain ⟨s14, hs14_eq⟩ : ∃ s14 : CPU, s14 = cpuStep s13 iCadd15_16 := ⟨_, rfl⟩
    have hag14' : StateAgrees e.canRead sail14 s14 := hs14_eq ▸ hag14
    have ha13 : dataAccessesAt s13 iCadd15_16 = [] := rfl
    have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x0e) := by
      rw [hs14_eq, cpuStep_cadd15_16, cpuPut_pc, cpuAdvance_pc, hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs14_mem : s14.mem = e.cpu.mem := by rw [hs14_eq, cpuStep_cadd15_16, cpuPut_mem, cpuAdvance_mem, hs13_mem]
    have hs14_x15 : s14.reg 15#5 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs14_eq, cpuStep_cadd15_16, cpuPut_reg_eq _ (by decide), hs13_other (by decide),
        hs12_other (by decide), hs11_reg, h10_x15, hs13_x16]
      dsimp only [builderAddr, addr, Lantern.Reference.addr, builderMemBytes]
      rw [← BitVec.ofNat_add, Nat.mul_comm (builderIndexVal m a) 96]
    have hs14_other : ∀ {r : Reg}, r ≠ 15#5 → s14.reg r = s13.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs14_eq, cpuStep_cadd15_16]; rfl
      · rw [hs14_eq, cpuStep_cadd15_16, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl14 : CodePlaced a.preset e.base s14.mem := hs14_mem ▸ hpl
    have hoff14 : bodyOff a.preset + 0x0e + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev14 : (bodyOff a.preset + 0x0e) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail15, hstep14, hb15, hag15⟩ := step_c_li a.preset sail14 s14 e.base (bodyOff a.preset + 0x0e)
      hoff14 hev14 _ (ch_b0e a.preset) (by decide) 1#6 5#5 (by decide)
      (dec_cli5_1 sail14 hb14) hb14 hag14' hpl14 him hs14_pc
    obtain ⟨s15, hs15_eq⟩ : ∃ s15 : CPU, s15 = cpuStep s14 iCli5_1 := ⟨_, rfl⟩
    have hag15' : StateAgrees e.canRead sail15 s15 := hs15_eq ▸ hag15
    have ha14 : dataAccessesAt s14 iCli5_1 = [] := rfl
    have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x10) := by
      rw [hs15_eq, cpuStep_cli5_1, cpuPut_pc, cpuAdvance_pc, hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs15_mem : s15.mem = e.cpu.mem := by rw [hs15_eq, cpuStep_cli5_1, cpuPut_mem, cpuAdvance_mem, hs14_mem]
    have hs15_x5 : s15.reg 5#5 = 1#64 := by rw [hs15_eq, cpuStep_cli5_1, cpuPut_reg_eq _ (by decide)]
    have hs15_other : ∀ {r : Reg}, r ≠ 5#5 → s15.reg r = s14.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs15_eq, cpuStep_cli5_1]; rfl
      · rw [hs15_eq, cpuStep_cli5_1, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl15 : CodePlaced a.preset e.base s15.mem := hs15_mem ▸ hpl
    have hoff15 : bodyOff a.preset + 0x10 + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev15 : (bodyOff a.preset + 0x10) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail16, hstep15, hb16, hag16⟩ := step_cslli5_40 a.preset sail15 s15 e.base (bodyOff a.preset + 0x10)
      hoff15 hev15 (ch_b10 a.preset) hb15 hag15' hpl15 him hs15_pc
    obtain ⟨s16, hs16_eq⟩ : ∃ s16 : CPU, s16 = cpuStep s15 iCslli5_40 := ⟨_, rfl⟩
    have hag16' : StateAgrees e.canRead sail16 s16 := hs16_eq ▸ hag16
    have ha15 : dataAccessesAt s15 iCslli5_40 = [] := rfl
    have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x12) := by
      rw [hs16_eq, cpuStep_cslli5_40, cpuPut_pc, cpuAdvance_pc, hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs16_mem : s16.mem = e.cpu.mem := by rw [hs16_eq, cpuStep_cslli5_40, cpuPut_mem, cpuAdvance_mem, hs15_mem]
    have hs16_x5 : s16.reg 5#5 = 0x10000000000#64 := by
      rw [hs16_eq, cpuStep_cslli5_40, cpuPut_reg_eq _ (by decide), hs15_x5]; decide
    have hs16_other : ∀ {r : Reg}, r ≠ 5#5 → s16.reg r = s15.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs16_eq, cpuStep_cslli5_40]; rfl
      · rw [hs16_eq, cpuStep_cslli5_40, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl16 : CodePlaced a.preset e.base s16.mem := hs16_mem ▸ hpl
    have hoff16 : bodyOff a.preset + 0x12 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev16 : (bodyOff a.preset + 0x12) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail17, hstep16, hb17, hag17⟩ := step_r_alu a.preset sail16 s16 e.base (bodyOff a.preset + 0x12)
      hoff16 hev16 _ (cw_b12 a.preset) (nrvc_b12 a.preset) 5#5 14#5 14#5 .OR (Or.inr (Or.inr rfl))
      (dec_or14_5 sail16 hb16) hb16 hag16' hpl16 him hs16_pc
    obtain ⟨s17, hs17_eq⟩ : ∃ s17 : CPU, s17 = cpuStep s16 iOr14_5 := ⟨_, rfl⟩
    have hag17' : StateAgrees e.canRead sail17 s17 := hs17_eq ▸ hag17
    have ha16 : dataAccessesAt s16 iOr14_5 = [] := rfl
    have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x16) := by
      rw [hs17_eq, cpuStep_or14_5, cpuPut_pc, cpuAdvance_pc, hs16_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs17_mem : s17.mem = e.cpu.mem := by rw [hs17_eq, cpuStep_or14_5, cpuPut_mem, cpuAdvance_mem, hs16_mem]
    have hs17_x14 : s17.reg 14#5 = BitVec.ofNat 64 (namedValidatorIndex m a) := by
      rw [hs17_eq, cpuStep_or14_5, cpuPut_reg_eq _ (by decide),
        hs16_other (by decide), hs15_other (by decide), hs14_other (by decide),
        hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_x14, hs16_x5]
      exact namedValidatorIndex_bv m a
    have hs17_other : ∀ {r : Reg}, r ≠ 14#5 → s17.reg r = s16.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs17_eq, cpuStep_or14_5]; rfl
      · rw [hs17_eq, cpuStep_or14_5, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl17 : CodePlaced a.preset e.base s17.mem := hs17_mem ▸ hpl
    have hoff17 : bodyOff a.preset + 0x16 + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev17 : (bodyOff a.preset + 0x16) % 2 = 0 := by cases a.preset <;> decide
    have hs17_x12 : s17.reg 12#5 = addr a.withdrawals := by
      rw [hs17_other (by decide), hs16_other (by decide), hs15_other (by decide),
        hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_a2]
      simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hadm.argRegs 2 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
    have hs17_addr_wc : s17.reg 12#5 + (0x010#12 : BitVec 12).signExtend 64 = addr (a.withdrawals + 16) := by
      rw [hs17_x12]
      have h16 : (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 := rfl
      rw [h16]; unfold Fits at hfit_wc; exact addr_add_nat a.withdrawals 16 (by omega)
    have hwin_wc : RAMWindow (addr (a.withdrawals + 16)) 8 :=
      ramWindow_8_of_pointwise hram _ hfit_wc
        (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))))
    have hal_wc : (addr (a.withdrawals + 16)).toNat % 8 = 0 := by
      have hfit_wc' : a.withdrawals + 16 + 8 ≤ 2 ^ 64 := hfit_wc
      have hw_lt : a.withdrawals + 16 < 2 ^ 64 := by omega
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; omega
    have hspan_wc : canReadSpan e.canRead (addr (a.withdrawals + 16)) 8 = true :=
      canReadSpan_of_all _ 8
        (fun j hj => hrp _ (Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))))
    obtain ⟨sail18, hstep17, hb18, hag18⟩ := step_i_ld_off a.preset sail17 s17 e.base (bodyOff a.preset + 0x16)
      hoff17 hev17 _ (cw_b16 a.preset) (nrvc_b16 a.preset) 0x010#12 12#5 16#5
      (dec_ld16_12 sail17 hb17) hb17 hag17' hpl17 him hs17_pc
      (by rw [hs17_addr_wc]; exact hwin_wc) (by rw [hs17_addr_wc]; exact hal_wc) (by rw [hs17_addr_wc]; exact hspan_wc)
    obtain ⟨s18, hs18_eq⟩ : ∃ s18 : CPU, s18 = cpuStep s17 iLd16_12 := ⟨_, rfl⟩
    have hag18' : StateAgrees e.canRead sail18 s18 := hs18_eq ▸ hag18
    have ha17 : dataAccessesAt s17 iLd16_12 = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
      rw [dataAccessesAt_ld, hs17_addr_wc]
    have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x1a) := by
      rw [hs18_eq, cpuStep_ld16_12, cpuPut_pc, cpuAdvance_pc, hs17_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs18_mem : s18.mem = e.cpu.mem := by rw [hs18_eq, cpuStep_ld16_12, cpuPut_mem, cpuAdvance_mem, hs17_mem]
    have hs18_x16 : s18.reg 16#5 = BitVec.ofNat 64 (withdrawalsCount m a) := by
      rw [hs18_eq, cpuStep_ld16_12, cpuPut_reg_eq _ (by decide),
        show s17.reg 12#5 + 0x10#64 = addr (a.withdrawals + 16) from by simpa using hs17_addr_wc,
        hs17_mem, hmem_eq, read64Mem_eq_ofNat_u64At m _ hfit_wc]; rfl
    have hs18_other : ∀ {r : Reg}, r ≠ 16#5 → s18.reg r = s17.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs18_eq, cpuStep_ld16_12]; rfl
      · rw [hs18_eq, cpuStep_ld16_12, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl18 : CodePlaced a.preset e.base s18.mem := hs18_mem ▸ hpl
    have hoff18 : bodyOff a.preset + 0x1a + 4 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev18 : (bodyOff a.preset + 0x1a) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail19, hstep18, hb19, hag19⟩ := step_i_addi a.preset sail18 s18 e.base (bodyOff a.preset + 0x1a)
      hoff18 hev18 _ (cw_b1a a.preset) (nrvc_b1a a.preset) 0x018#12 12#5 17#5 (by decide)
      (dec_addi17_24 sail18 hb18) hb18 hag18' hpl18 him hs18_pc
    obtain ⟨s19, hs19_eq⟩ : ∃ s19 : CPU, s19 = cpuStep s18 iAddi17_24 := ⟨_, rfl⟩
    have hag19' : StateAgrees e.canRead sail19 s19 := hs19_eq ▸ hag19
    have ha18 : dataAccessesAt s18 iAddi17_24 = [] := rfl
    have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (bodyOff a.preset + 0x1e) := by
      rw [hs19_eq, cpuStep_addi17_24, cpuPut_pc, cpuAdvance_pc, hs18_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; try (congr 2; omega)
    have hs19_mem : s19.mem = e.cpu.mem := by rw [hs19_eq, cpuStep_addi17_24, cpuPut_mem, cpuAdvance_mem, hs18_mem]
    have hs19_x17 : s19.reg 17#5 = addr (withdrawalAddr a 0) := by
      rw [hs19_eq, cpuStep_addi17_24, cpuPut_reg_eq _ (by decide), hs18_other (by decide), hs17_x12]
      dsimp only [withdrawalAddr, withdrawalStride, addr, Lantern.Reference.addr]
      rw [Nat.zero_mul, Nat.add_zero]; exact (BitVec.ofNat_add _ _).symm
    have hs19_other : ∀ {r : Reg}, r ≠ 17#5 → s19.reg r = s18.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs19_eq, cpuStep_addi17_24]; rfl
      · rw [hs19_eq, cpuStep_addi17_24, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpl19 : CodePlaced a.preset e.base s19.mem := hs19_mem ▸ hpl
    have hoff19 : bodyOff a.preset + 0x1e + 2 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
    have hev19 : (bodyOff a.preset + 0x1e) % 2 = 0 := by cases a.preset <;> decide
    obtain ⟨sail20, hstep19, hb20, hag20⟩ := step_c_li a.preset sail19 s19 e.base (bodyOff a.preset + 0x1e)
      hoff19 hev19 _ (ch_b1e a.preset) (by decide) 0#6 5#5 (by decide)
      (dec_cli5_0 sail19 hb19) hb19 hag19' hpl19 him hs19_pc
    obtain ⟨s20, hs20_eq⟩ : ∃ s20 : CPU, s20 = cpuStep s19 iCli5_0 := ⟨_, rfl⟩
    have hag20' : StateAgrees e.canRead sail20 s20 := hs20_eq ▸ hag20
    have ha19 : dataAccessesAt s19 iCli5_0 = [] := rfl
    have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
      have hloop_pc : ∀ p : Preset, BitVec.ofNat 64 (bodyOff p + 0x1e) + 2#64 = BitVec.ofNat 64 (loopOff p) :=
        fun p => by cases p <;> decide
      rw [hs20_eq, cpuStep_cli5_0, cpuPut_pc, cpuAdvance_pc, hs19_pc, BitVec.add_assoc, hloop_pc]
    have hs20_mem : s20.mem = e.cpu.mem := by rw [hs20_eq, cpuStep_cli5_0, cpuPut_mem, cpuAdvance_mem, hs19_mem]
    have hs20_x5 : s20.reg 5#5 = BitVec.ofNat 64 0 := by
      rw [hs20_eq, cpuStep_cli5_0, cpuPut_reg_eq _ (by decide)]
    have hs20_other : ∀ {r : Reg}, r ≠ 5#5 → s20.reg r = s19.reg r := by
      intro r hr; by_cases hr0 : r = 0#5
      · subst hr0; rw [hs20_eq, cpuStep_cli5_0]; rfl
      · rw [hs20_eq, cpuStep_cli5_0, cpuPut_reg_ne _ hr0 hr, cpuAdvance_reg]
    have hpass20 : ∀ {r : Reg}, r ≠ 5#5 → r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → r ≠ 17#5 → s20.reg r = s10.reg r := by
      intro r h5 h14 h15 h16 h17
      rw [hs20_other h5, hs19_other h17, hs18_other h16, hs17_other h14, hs16_other h5, hs15_other h5,
        hs14_other h15, hs13_other h16, hs12_other h16, hs11_reg]
    obtain ⟨fSail, fCpu, evs_l, hw_l, hok_l, hov_l, hsp_l, hret_l⟩ :=
      eval_loop e m a hent hadm htext hram hpl him hlt (withdrawalsCount m a) 0 0 sail20 s20
        (Nat.zero_add _) (by decide) hb20 hag20' hs20_pc hs20_mem
        (by rw [hpass20 (by decide) (by decide) (by decide) (by decide) (by decide), h10_sp])
        hs20_x5
        (by rw [hpass20 (by decide) (by decide) (by decide) (by decide) (by decide), h10_a3]
            simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hadm.argRegs 3 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList]))
        (by rw [hs20_other (by decide), hs19_other (by decide), hs18_other (by decide), hs17_x14])
        (by rw [hs20_other (by decide), hs19_other (by decide), hs18_other (by decide), hs17_other (by decide),
              hs16_other (by decide), hs15_other (by decide), hs14_x15])
        (by rw [hs20_other (by decide), hs19_other (by decide), hs18_x16])
        (by rw [hs20_other (by decide), hs19_x17])
        (fun r hr => by
          have hne := lp64d_preserved_ne hr
          rw [hpass20 hne.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2]
          exact h10_pres r hr)
        (by rw [hpass20 (by decide) (by decide) (by decide) (by decide) (by decide), h10_ra])
    let evs_m : List Event :=
      [⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iBgeuErrIdx, none⟩,
       ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iAddi16_96, none⟩,
       ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 iMul16, none⟩,
       ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 iCadd15_16, none⟩,
       ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 iCli5_1, none⟩,
       ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 iCslli5_40, none⟩,
       ⟨s16.pc, s16.reg 2#5, dataAccessesAt s16 iOr14_5, none⟩,
       ⟨s17.pc, s17.reg 2#5, dataAccessesAt s17 iLd16_12, none⟩,
       ⟨s18.pc, s18.reg 2#5, dataAccessesAt s18 iAddi17_24, none⟩,
       ⟨s19.pc, s19.reg 2#5, dataAccessesAt s19 iCli5_0, none⟩]
    let preMid : SailPrefix e.canRead sail10 s10 sail20 s20 evs_m :=
      SailPrefix.step rfl hstep10 hs11_eq hag11'
      (SailPrefix.step rfl hstep11 hs12_eq hag12'
      (SailPrefix.step rfl hstep12 hs13_eq hag13'
      (SailPrefix.step rfl hstep13 hs14_eq hag14'
      (SailPrefix.step rfl hstep14 hs15_eq hag15'
      (SailPrefix.step rfl hstep15 hs16_eq hag16'
      (SailPrefix.step rfl hstep16 hs17_eq hag17'
      (SailPrefix.step rfl hstep17 hs18_eq hag18'
      (SailPrefix.step rfl hstep18 hs19_eq hag19'
      (SailPrefix.step rfl hstep19 hs20_eq hag20' SailPrefix.nil)))))))))
    let evs := evs_p ++ (evs_m ++ evs_l)
    have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
      sailPrefix_append_walk hpre_p (sailPrefix_append_walk preMid hw_l)
    have hevs_tgt : ∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5 := by
      intro ev hev
      simp only [evs, List.mem_append] at hev
      rcases hev with hev | (hev | hev)
      · exact hsp_p ev hev
      · simp only [evs_m, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, h10_sp⟩
        · exact ⟨rfl, by rw [hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs15_other (by decide), hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs16_other (by decide), hs15_other (by decide), hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs17_other (by decide), hs16_other (by decide), hs15_other (by decide), hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs18_other (by decide), hs17_other (by decide), hs16_other (by decide), hs15_other (by decide), hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
        · exact ⟨rfl, by rw [hs19_other (by decide), hs18_other (by decide), hs17_other (by decide), hs16_other (by decide), hs15_other (by decide), hs14_other (by decide), hs13_other (by decide), hs12_other (by decide), hs11_reg, h10_sp]⟩
      · exact hsp_l ev hev
    have hcalls : Contract.calls e evs = [] := by
      unfold Contract.calls; rw [List.filterMap_eq_nil_iff]
      intro ev hev; simp [(hevs_tgt ev hev).1]
    have hstack : Contract.stackUse e evs = 0 := by
      unfold Contract.stackUse
      have hzero : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5) →
          (xs.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max 0 = 0 := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          have hx : (e.cpu.reg 2#5 - x.sp).toNat = 0 := by rw [hxs x (by simp)]; simp [BitVec.sub_self]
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
      intro da hda
      unfold expectedAccesses at hda
      simp only [hlt, ↓reduceIte] at hda
      cases hexp : expectedWithdrawn m a <;> simp only [hexp] at hda
      · simp only [List.mem_append, List.mem_singleton] at hda
        rcases hda with (h | rfl) | h
        · have hr := hpre_reads da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · refine ⟨(fun _ p hp => ?_), (fun hw => by cases hw)⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))
        · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
          exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
      · simp only [List.mem_append] at hda
        rcases hda with ((h | h) | h) | h
        · have hr := hpre_reads da h; exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · simp only [List.mem_singleton] at h; subst h
          refine ⟨(fun _ p hp => ?_), (fun hw => by cases hw)⟩
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (within_wdr_cnt m a hfit_w j hj)))
        · have hr := hreads_loop (withdrawalsCount m a) 0 0 (by omega) da h
          exact ⟨fun _ => hr.2, fun hw => by rw [hr.1] at hw; cases hw⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · refine ⟨(fun _ p hp => ?_), (fun hw => by cases hw)⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inl (within_builder_bal m a hfit_bld hlt j hj))
          · refine ⟨(fun hw => by cases hw), (fun _ p hp => ?_)⟩
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact within_out a hfit_out j hj
    have hacc_pre : evs.flatMap Event.accesses =
        ([⟨false, addr a.builderIndex, 8⟩,
          ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
          ⟨false, addr (a.state + buildersOffset a.preset), 8⟩] ++
         [⟨false, addr (a.withdrawals + 16), 8⟩]) ++ evs_l.flatMap Event.accesses := by
      have hm : evs_m.flatMap Event.accesses = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
        simp only [evs_m, List.flatMap_cons, List.flatMap_nil, ha10, ha11, ha12, ha13, ha14, ha15, ha16,
          ha17, ha18, ha19, List.append_nil, List.nil_append]
      simp only [evs, List.flatMap_append, hacc_p, hm, List.append_assoc]
    have hlen_pre : evs.length = 20 + evs_l.length := by
      have hm : evs_m.length = 10 := rfl
      simp only [evs, List.length_append, hlen_p, hm]; omega
    have hcore :
        evs.flatMap Event.accesses = expectedAccesses m a ∧
        evs.length = expectedSteps m a ∧
        spec.result m a (fCpu.reg 10#5).toNat fCpu.mem ∧
        (∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p → fCpu.mem p = m p) := by
      cases hexp : expectedWithdrawn m a with
      | error err =>
        have hov_eq : expectedWithdrawn m a = .error .overflow :=
          (withdrawnSumLoop_error_eq hexp).symm ▸ hexp
        obtain ⟨hst_f, hmem_f, hacc_f, hlen_f⟩ := hov_l hov_eq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hlt, hov_eq]
        · rw [hlen_pre, hlen_f]; unfold expectedSteps; simp [hlt, hov_eq]
        · exact spec_result_of_cases (fun hge => by omega) (fun _ _ => ⟨hst_f, fun j hj => by rw [hmem_f, hmem_m]⟩)
            (fun w _ hw => by rw [hov_eq] at hw; cases hw)
        · intro p _ _ _; rw [hmem_f, hmem_m p]
      | ok w =>
        obtain ⟨hst_f, hmem_f, hacc_f, hlen_f⟩ := hok_l w hexp
        have hsat_lt : saturatingSubNat (builderBalance m a (builderIndexVal m a)) w < 2 ^ 64 := by
          unfold saturatingSubNat
          have := GetBuilderBalanceAfterWithdrawals.u64At_lt m (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)
          change builderBalance m a (builderIndexVal m a) < 2 ^ 64 at this
          split <;> omega
        have hmem_ok : HoldsU64 fCpu.mem a.out
            (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
          refine ⟨hsat_lt, ?_⟩
          have hu_eq : u64At fCpu.mem a.out =
              u64At (store64Mem m (addr a.out)
                (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w))) a.out := by
            apply u64At_eq_of_agree; intro j _; rw [hmem_f, hmem_eq]
          rw [hu_eq, u64At_store64Mem m a.out _ hfit_out, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsat_lt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc_pre, hacc_f]; unfold expectedAccesses; simp [hlt, hexp]
        · rw [hlen_pre, hlen_f]; unfold expectedSteps; simp [hlt, hexp]
          split <;> omega
        · exact spec_result_of_cases (fun hge => by omega)
            (fun _ herr => by rw [hexp] at herr; cases herr)
            (fun w' _ hw' => by rw [hexp] at hw'; cases hw'; exact ⟨hst_f, hmem_ok⟩)
        · intro p hnw _ _; rw [hmem_f, hmem_eq, store64Mem_outside m a.out _ hfit_out p hnw]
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
            have hst0 := (hok_l w hexp).1
            exact absurd hst0 hnz
        noFailedEffects := fun _ => by simp [project]
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetBuilderBalanceAfterWithdrawals.spec]
        stack := by simp [project, hstack, spec, GetBuilderBalanceAfterWithdrawals.spec]
        steps := by simp only [project, hlen_eq]; exact expectedSteps_bound m a }
    exact ⟨fSail, fCpu, evs, hwalk, hacc_eq, hlen_eq, hguar, hret_l⟩
  · -- `buildersCount ≤ builderIndexVal`: branch taken to `errIdxOff`
    have hge : buildersCount m a ≤ builderIndexVal m a := Nat.le_of_not_lt hlt
    have hcond : (s10.reg 16#5).toNat ≤ (s10.reg 14#5).toNat := by
      rw [h10_x14, h10_x16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbidx_lt, Nat.mod_eq_of_lt hbcnt_lt]; exact hge
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (errIdxOff a.preset) := by
      have hidx_pc : ∀ p : Preset, BitVec.ofNat 64 (bodyOff p) + 0x5c#64 = BitVec.ofNat 64 (errIdxOff p) :=
        fun p => by cases p <;> decide
      rw [hs11_eq, cpuStep_bgeuErrIdx, ite_eq_left hcond, hpc10, BitVec.add_assoc, hidx_pc]
    obtain ⟨fSail, fCpu, evs_e, hw_e, hst_e, hmem_e, hacc_e, hlen_e, hsp_e, hret_e⟩ :=
      eval_err_idx e m a hadm hpl him sail11 s11 hb11 hag11' hs11_pc hs11_mem
        (by rw [hs11_reg, h10_sp])
        (fun r hr => by rw [hs11_reg]; exact h10_pres r hr)
        (by rw [hs11_reg, h10_ra])
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iBgeuErrIdx, none⟩
    let evs := evs_p ++ (ev10 :: evs_e)
    have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
      sailPrefix_append_walk hpre_p (GenericSailWalk.step rfl hstep10 hs11_eq hag11' hw_e)
    have hevs_tgt : ∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5 := by
      intro ev hev
      simp only [evs, List.mem_append, List.mem_cons] at hev
      rcases hev with hev | rfl | hev
      · exact hsp_p ev hev
      · exact ⟨rfl, h10_sp⟩
      · exact hsp_e ev hev
    have hcalls : Contract.calls e evs = [] := by
      unfold Contract.calls; rw [List.filterMap_eq_nil_iff]
      intro ev hev; simp [(hevs_tgt ev hev).1]
    have hstack : Contract.stackUse e evs = 0 := by
      unfold Contract.stackUse
      have hzero : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5) →
          (xs.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max 0 = 0 := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          have hx : (e.cpu.reg 2#5 - x.sp).toNat = 0 := by rw [hxs x (by simp)]; simp [BitVec.sub_self]
          simp only [List.map_cons, List.foldl_cons, hx, Nat.max_self]
          exact ih (fun y hy => hxs y (by simp [hy]))
      exact hzero evs (fun ev hev => (hevs_tgt ev hev).2)
    have hacc_eq : evs.flatMap Event.accesses = expectedAccesses m a := by
      simp only [evs, List.flatMap_append, List.flatMap_cons, hacc_p, hacc_e, ev10, ha10,
        List.append_nil]
      unfold expectedAccesses; simp [hlt]
    have hlen_eq : evs.length = expectedSteps m a := by
      simp only [evs, List.length_append, List.length_cons, hlen_p, hlen_e]
      unfold expectedSteps; simp [hlt]
    have hres : spec.result m a (fCpu.reg 10#5).toNat fCpu.mem :=
      spec_result_of_cases (fun _ => ⟨hst_e, fun j hj => by rw [hmem_e, hmem_m]⟩)
        (fun hlt' _ => absurd hlt' hlt) (fun _ hlt' _ => absurd hlt' hlt)
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e fCpu evs) :=
      { result := hres
        writes := fun p hp => by
          simp only [project, dataBytes, hacc_eq, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, _⟩
          unfold expectedAccesses at hda_mem; simp only [hlt, ↓reduceIte] at hda_mem
          have hr := (hpre_reads da hda_mem).1; rw [hr] at hda_w; cases hda_w
        reads := fun p hp => by
          simp only [project, dataBytes, hacc_eq, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, _⟩, hp_da⟩
          unfold expectedAccesses at hda_mem; simp only [hlt, ↓reduceIte] at hda_mem
          exact Or.inl ((hpre_reads da hda_mem).2 p hp_da)
        unchanged := fun p _ _ _ => by dsimp only [project]; rw [hmem_e, hmem_m p]
        rollback := fun _ p _ => by change fCpu.mem p = m p; rw [hmem_e, hmem_m p]
        noFailedEffects := fun _ => by simp [project]
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetBuilderBalanceAfterWithdrawals.spec]
        stack := by simp [project, hstack, spec, GetBuilderBalanceAfterWithdrawals.spec]
        steps := by simp only [project, hlen_eq]; exact expectedSteps_bound m a }
    exact ⟨fSail, fCpu, evs, hwalk, hacc_eq, hlen_eq, hguar, hret_e⟩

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
  have hfit_bld : Fits (a.state + buildersPartOffset m₁ a) (builderMemBytes * buildersCount m₁ a) := hent1.2.2.2.2.1
  have hfit_bi : Fits a.builderIndex 8 := hent1.2.2.2.2.2.2.1
  have hfit_w : Fits a.withdrawals (withdrawalsBytes m₁ a.withdrawals) := hent1.2.2.2.2.2.2.2.2.1
  have hbidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inl (within_builder_idx a hfit_bi j hj)))) not_false
  have hnvi_eq : namedValidatorIndex m₁ a = namedValidatorIndex m₂ a := by
    simp only [namedValidatorIndex, hbidx_eq]
  have hbcnt_eq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (builders_count_offset_fits a.preset) j hj)) not_false
  have hbo_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (builders_offset_fits a.preset) j hj)) not_false
  have hba_eq : builderAddr m₁ a (builderIndexVal m₁ a) = builderAddr m₂ a (builderIndexVal m₂ a) := by
    unfold builderAddr; rw [hbo_eq, hbidx_eq]
  have hwc_eq : withdrawalsCount m₁ a = withdrawalsCount m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (Or.inr (within_wdr_cnt m₁ a hfit_w j hj)))) not_false
  by_cases hlt : builderIndexVal m₁ a < buildersCount m₁ a
  · have hlt2 : builderIndexVal m₂ a < buildersCount m₂ a := by rw [← hbidx_eq, ← hbcnt_eq]; exact hlt
    have hbb_eq : builderBalance m₁ a (builderIndexVal m₁ a) = builderBalance m₂ a (builderIndexVal m₂ a) := by
      unfold builderBalance; rw [← hba_eq]
      apply u64At_eq_of_agree; intro j hj
      exact hmem_agree _ (Or.inr (Or.inl (within_builder_bal m₁ a hfit_bld hlt j hj))) not_false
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
          withdrawnSumLoop, withdrawnSumLoop, hwi_eq idx hidx, hnvi_eq, hwa_eq idx hidx]
        by_cases heq : withdrawalValidatorIndex m₂ a idx = namedValidatorIndex m₂ a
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
      rw [hacc1, hacc2]; unfold expectedAccesses
      simp only [hlt, hlt2, ↓reduceIte, ← hwc_eq, hlA, hexp_eq, hba_eq]
    have hlen_eq : evs1.length = evs2.length := by
      rw [hlen1, hlen2]; unfold expectedSteps
      simp only [hlt, hlt2, ↓reduceIte, ← hwc_eq, hlS, hexp_eq, hbb_eq]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
    · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
    · change Contract.calls e₁ evs1 = Contract.calls e₂ evs2
      have hc1 : Contract.calls e₁ evs1 = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun c hc => by simpa [project, spec, GetBuilderBalanceAfterWithdrawals.spec] using hguar1.calls c hc)
      have hc2 : Contract.calls e₂ evs2 = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun c hc => by simpa [project, spec, GetBuilderBalanceAfterWithdrawals.spec] using hguar2.calls c hc)
      rw [hc1, hc2]
    · dsimp only [project]; exact hlen_eq
  · have hlt2 : ¬(builderIndexVal m₂ a < buildersCount m₂ a) := by rw [← hbidx_eq, ← hbcnt_eq]; exact hlt
    have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
      rw [hacc1, hacc2]; unfold expectedAccesses; simp [hlt, hlt2]
    have hlen_eq : evs1.length = evs2.length := by
      rw [hlen1, hlen2]; unfold expectedSteps; simp [hlt, hlt2]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
    · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
    · change Contract.calls e₁ evs1 = Contract.calls e₂ evs2
      have hc1 : Contract.calls e₁ evs1 = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun c hc => by simpa [project, spec, GetBuilderBalanceAfterWithdrawals.spec] using hguar1.calls c hc)
      have hc2 : Contract.calls e₂ evs2 = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun c hc => by simpa [project, spec, GetBuilderBalanceAfterWithdrawals.spec] using hguar2.calls c hc)
      rw [hc1, hc2]
    · dsimp only [project]; exact hlen_eq

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wRa   : Addr := 0x80004000#64

private def wArgs : Args where
  preset := .minimal
  state := 0x80020000
  builderIndex := 0x80030000
  withdrawals := 0x80038000
  out := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + buildersOffset .minimal then 0x88#8
  else if p.toNat = wArgs.state + buildersOffset .minimal + 1 then 0x29#8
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
  ((insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal))
    0x80030000 8)
    0x80038000 24)
    0x80040000 8).insert
      (wArgs.state + buildersOffset .minimal) 0x88#8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x29#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.builderIndex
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
     (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) ||
     (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ||
     (0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private def wSail : SailMachine := scalarStateInit wBase wRegFn wInitMem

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

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  have hpt : presetTextBytes .minimal = 124 := by decide
  have hft : fetchTextBytes .minimal = 126 := by decide
  have hbs : beaconStateMinBytes .minimal = 0x2988 := by decide
  have hbo : buildersOffset .minimal = 0x2978 := by decide
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  rw [hft, hbs] at hp
  have hrange : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 126) ∨
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 0x2988) ∨
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ∨
      (0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) ∨
      (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
  dsimp only [wInitMem, wRefMem]
  rw [show (((insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal))
    0x80030000 8)
    0x80038000 24)
    0x80040000 8).insert
      (wArgs.state + buildersOffset .minimal) 0x88#8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x29#8).get? p.toNat =
    (((insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal))
    0x80030000 8)
    0x80038000 24)
    0x80040000 8).insert
      (wArgs.state + buildersOffset .minimal) 0x88#8).insert
      (wArgs.state + buildersOffset .minimal + 1) 0x29#8)[p.toNat]? from rfl]
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases h1 : wArgs.state + buildersOffset .minimal + 1 = p.toNat
  · have h1b : (wArgs.state + buildersOffset .minimal + 1 == p.toNat) = true := by simp [h1]
    have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      rw [hpt, hbo] at *; dsimp only [wArgs] at h1; omega
    have hnot0 : p.toNat ≠ wArgs.state + buildersOffset .minimal := by omega
    simp [hnotCode, hnot0, h1]
  · have h1b : (wArgs.state + buildersOffset .minimal + 1 == p.toNat) = false :=
      Bool.eq_false_iff.mpr (fun h => h1 (beq_iff_eq.mp h))
    rw [h1b]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Std.ExtHashMap.getElem?_insert]
    by_cases h0 : wArgs.state + buildersOffset .minimal = p.toNat
    · have h0b : (wArgs.state + buildersOffset .minimal == p.toNat) = true := by simp [h0]
      have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        rw [hpt, hbo] at *; dsimp only [wArgs] at h0; omega
      simp [hnotCode, h0]
    · have h0b : (wArgs.state + buildersOffset .minimal == p.toNat) = false :=
        Bool.eq_false_iff.mpr (fun h => h0 (beq_iff_eq.mp h))
      rw [h0b]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (insertZeros (insertZeros (insertZeros (insertZeros (insertZeros
        (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
        (0x80001000 + presetTextBytes .minimal) 2)
        0x80020000 (beaconStateMinBytes .minimal))
        0x80030000 8)
        0x80038000 24)
        0x80040000 8).get? p.toNat = _
      rw [insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertCode_get]
      rcases hrange with hp_text | hp_st | hp_bi | hp_w | hp_out
      · by_cases hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal
        · have hc' : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 124 := hpt ▸ hc
          have hn4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
          have hn38 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
          have hn30 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
          have hn20 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
            rw [hbs]; omega
          have hnt2 : ¬(0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
              p.toNat < 0x80001000 + presetTextBytes .minimal + 2) := by rw [hpt]; omega
          simp [hn4, hn38, hn30, hn20, hnt2, hc]
        · have hpad : 0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
              p.toNat < 0x80001000 + presetTextBytes .minimal + 2 := by rw [hpt] at hc ⊢; omega
          have hn4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by rw [hpt] at hpad; omega
          have hn38 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by rw [hpt] at hpad; omega
          have hn30 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by rw [hpt] at hpad; omega
          have hn20 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
            rw [hbs, hpt] at *; omega
          simp [hn4, hn38, hn30, hn20, hpad, hc, Ne.symm h0, Ne.symm h1]
      · have hst' : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal := hbs ▸ hp_st
        have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          rw [hpt]; omega
        have hn4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have hn38 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
        have hn30 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp [hn4, hn38, hn30, hst', hnotCode, Ne.symm h0, Ne.symm h1]
      · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          rw [hpt]; omega
        have hn4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        have hn38 : ¬(0x80038000 ≤ p.toNat ∧ p.toNat < 0x80038000 + 24) := by omega
        simp [hn4, hn38, hp_bi, hnotCode, Ne.symm h0, Ne.symm h1]
      · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          rw [hpt]; omega
        have hn4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        simp [hn4, hp_w, hnotCode, Ne.symm h0, Ne.symm h1]
      · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          rw [hpt]; omega
        simp [hp_out, hnotCode, Ne.symm h0, Ne.symm h1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hbpo : buildersPartOffset wRefMem wArgs = 0x2988 := by
    have h0 : wRefMem (addr (wArgs.state + buildersOffset .minimal)) = 0x88#8 := by
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.state + buildersOffset .minimal)).toNat ∧
          (addr (wArgs.state + buildersOffset .minimal)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 124 := by decide
        rw [hsz]; unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hpos : (addr (wArgs.state + buildersOffset .minimal)).toNat = wArgs.state + buildersOffset .minimal := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      dsimp only [wRefMem]; rw [ite_eq_right hnotCode, ite_eq_left hpos]
    have h1 : wRefMem (addr (wArgs.state + buildersOffset .minimal + 1)) = 0x29#8 := by
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.state + buildersOffset .minimal + 1)).toNat ∧
          (addr (wArgs.state + buildersOffset .minimal + 1)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 124 := by decide
        rw [hsz]; unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.state + buildersOffset .minimal + 1)).toNat ≠ wArgs.state + buildersOffset .minimal := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hpos : (addr (wArgs.state + buildersOffset .minimal + 1)).toNat = wArgs.state + buildersOffset .minimal + 1 := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      dsimp only [wRefMem]; rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_left hpos]
    have hzero : ∀ k, 2 ≤ k → k < 8 → wRefMem (addr (wArgs.state + buildersOffset .minimal + k)) = 0#8 := by
      intro k hk1 hk2
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.state + buildersOffset .minimal + k)).toNat ∧
          (addr (wArgs.state + buildersOffset .minimal + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 124 := by decide
        rw [hsz]; unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.state + buildersOffset .minimal + k)).toNat ≠ wArgs.state + buildersOffset .minimal := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot1 : (addr (wArgs.state + buildersOffset .minimal + k)).toNat ≠ wArgs.state + buildersOffset .minimal + 1 := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      dsimp only [wRefMem]; rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1]
    have h2 := hzero 2 (by decide) (by decide); have h3 := hzero 3 (by decide) (by decide)
    have h4 := hzero 4 (by decide) (by decide); have h5 := hzero 5 (by decide) (by decide)
    have h6 := hzero 6 (by decide) (by decide); have h7 := hzero 7 (by decide) (by decide)
    change readLE wRefMem (wArgs.state + buildersOffset .minimal) 8 = 0x2988
    unfold readLE byteAt; rw [h0]; unfold readLE byteAt; rw [h1]
    unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
    unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
    unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
    rfl
  have hbcnt : buildersCount wRefMem wArgs = 0 := by
    have hzero : ∀ k, k < 8 → wRefMem (addr (wArgs.state + buildersCountOffset .minimal + k)) = 0#8 := by
      intro k hk
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.state + buildersCountOffset .minimal + k)).toNat ∧
          (addr (wArgs.state + buildersCountOffset .minimal + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 124 := by decide
        rw [hsz]; unfold wArgs buildersCountOffset buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.state + buildersCountOffset .minimal + k)).toNat ≠ wArgs.state + buildersOffset .minimal := by
        unfold wArgs buildersCountOffset buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot1 : (addr (wArgs.state + buildersCountOffset .minimal + k)).toNat ≠ wArgs.state + buildersOffset .minimal + 1 := by
        unfold wArgs buildersCountOffset buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      dsimp only [wRefMem]; rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1]
    have h0 : wRefMem (addr (wArgs.state + buildersCountOffset .minimal)) = 0#8 := by simpa using hzero 0 (by decide)
    have h1 := hzero 1 (by decide); have h2 := hzero 2 (by decide); have h3 := hzero 3 (by decide)
    have h4 := hzero 4 (by decide); have h5 := hzero 5 (by decide); have h6 := hzero 6 (by decide)
    have h7 := hzero 7 (by decide)
    change readLE wRefMem (wArgs.state + buildersCountOffset .minimal) 8 = 0
    unfold readLE byteAt; rw [h0]; unfold readLE byteAt; rw [h1]
    unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
    unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
    unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
    rfl
  have hwc : withdrawalsCount wRefMem wArgs = 0 := by
    have hzero : ∀ k, k < 8 → wRefMem (addr (wArgs.withdrawals + 16 + k)) = 0#8 := by
      intro k hk
      have hnotCode : ¬(0x80001000 ≤ (addr (wArgs.withdrawals + 16 + k)).toNat ∧
          (addr (wArgs.withdrawals + 16 + k)).toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 124 := by decide
        rw [hsz]; unfold wArgs; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot0 : (addr (wArgs.withdrawals + 16 + k)).toNat ≠ wArgs.state + buildersOffset .minimal := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot1 : (addr (wArgs.withdrawals + 16 + k)).toNat ≠ wArgs.state + buildersOffset .minimal + 1 := by
        unfold wArgs buildersOffset; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      dsimp only [wRefMem]; rw [ite_eq_right hnotCode, ite_eq_right hnot0, ite_eq_right hnot1]
    have h0 : wRefMem (addr (wArgs.withdrawals + 16)) = 0#8 := by simpa using hzero 0 (by decide)
    have h1 := hzero 1 (by decide); have h2 := hzero 2 (by decide); have h3 := hzero 3 (by decide)
    have h4 := hzero 4 (by decide); have h5 := hzero 5 (by decide); have h6 := hzero 6 (by decide)
    have h7 := hzero 7 (by decide)
    change readLE wRefMem (wArgs.withdrawals + 16) 8 = 0
    unfold readLE byteAt; rw [h0]; unfold readLE byteAt; rw [h1]
    unfold readLE byteAt; rw [h2]; unfold readLE byteAt; rw [h3]
    unfold readLE byteAt; rw [h4]; unfold readLE byteAt; rw [h5]
    unfold readLE byteAt; rw [h6]; unfold readLE byteAt; rw [h7]
    rfl
  have hEnt : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide,
      by decide, ?_, by decide, by unfold Fits; decide, ?_⟩
    · rw [hbpo]; try decide
    · rw [hbpo]; try decide
    · rw [hbpo, hbcnt]; unfold Fits; decide
    · unfold Fits withdrawalsBytes
      change wArgs.withdrawals + (24 + withdrawalsCount wRefMem wArgs * withdrawalStride) ≤ 2 ^ 64
      rw [hwc]; decide
    · unfold Apart withdrawalsBytes
      change Apart wArgs.out 8 wArgs.state (beaconStateMinBytes wArgs.preset) ∧
        Apart wArgs.out 8 (wArgs.state + buildersPartOffset wRefMem wArgs) (builderMemBytes * buildersCount wRefMem wArgs) ∧
        Apart wArgs.out 8 wArgs.builderIndex 8 ∧
        Apart wArgs.out 8 wArgs.withdrawals (24 + withdrawalsCount wRefMem wArgs * withdrawalStride)
      rw [hbpo, hbcnt, hwc]; unfold Apart builderMemBytes withdrawalStride beaconStateMinBytes; dsimp only [wArgs]; decide
  have wSail_regs : RegistersAgree wSail wCPU :=
    scalarStateInit_regsAgree wCPU wInitMem
  have wSail_ram : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hBoardW : wEnv.board := by
    refine ⟨scalarStateInit_board wBase wRegFn wInitMem, fun q hq => ?_⟩
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hfsz : fetchTextBytes .minimal = 126 := by decide
    have hbsz : beaconStateMinBytes .minimal = 0x2988 := by decide
    rw [hfsz, hbsz] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : CodePlaced .minimal wEnv.base wEnv.cpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : presetTextBytes .minimal = 124 := by decide
    have hi' : i < 124 := hsz ▸ hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 124 := by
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
  have hv0 : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have hImgW : HasImage wEnv ⟨none, .minimal, some .gloas, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨wEnv, wRefMem, wArgs, hEnt, ⟨⟨⟨_, hv0, hImgW⟩, ?_⟩, ⟨_, hv0, rfl, hImgW⟩⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, GetBuilderBalanceAfterWithdrawals.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, wArgs,
        GetBuilderBalanceAfterWithdrawals.argsList, addr, Lantern.Reference.addr]
  · intro x hx
    simp only [argsList, GetBuilderBalanceAfterWithdrawals.argsList,
      wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp; exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp; simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hsz : fetchTextBytes .minimal = 126 := by decide
    simp only [wEnv] at hImg; rw [hwb, hsz] at hImg
    omega
  · intro p hp; exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes .minimal) p ∨
      Within (wArgs.state + buildersPartOffset wRefMem wArgs) (builderMemBytes * buildersCount wRefMem wArgs) p ∨
      Within wArgs.builderIndex 8 p ∨
      Within wArgs.withdrawals (withdrawalsBytes wRefMem wArgs.withdrawals) p at hp
    have hwb : withdrawalsBytes wRefMem wArgs.withdrawals = 24 := by
      unfold withdrawalsBytes
      change 24 + withdrawalsCount wRefMem wArgs * withdrawalStride = 24
      rw [hwc]; decide
    rw [hbpo, hbcnt, hwb] at hp
    rcases hp with hp | hp | hp | hp
    · unfold Within at hp; simp [wArgs] at hp; exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))
    · unfold Within builderMemBytes at hp; simp [wArgs] at hp; omega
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

end Lantern.RISCV64.lantern_get_builder_balance_after_withdrawals
