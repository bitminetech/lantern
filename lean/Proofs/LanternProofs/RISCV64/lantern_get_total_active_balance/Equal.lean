import LanternReference.ActiveInputs
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.GetTotalActiveBalance
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_epoch_at_slotImage
import LanternModels.RISCV64.lantern_get_current_epochImage
import LanternModels.RISCV64.lantern_get_total_active_balanceImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_compute_epoch_at_slot.Equal
import LanternProofs.RISCV64.lantern_get_current_epoch.Equal

/-!
# RISC-V Formal Verification of `lantern_get_total_active_balance`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetTotalActiveBalance.spec` (backed by
`EthLib.Consensus.Accessors.getTotalActiveBalance`) across `.mainnet` and `.minimal`
presets and all 8 forks (`phase0`..`gloas`) on RISC-V (`linux` and `macos`).
-/

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.RISCV64.lantern_get_total_active_balance

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_total_active_balance
open Lantern.Reference
open Lantern.Reference.GetTotalActiveBalance
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetTotalActiveBalance.spec
abbrev argsList := Lantern.Reference.GetTotalActiveBalance.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  67 + 11 * validatorsCount m a

/-! ## Text Image & Relocation Resolution -/

def presetTextBytes : Preset → Nat
  | .mainnet => 230
  | .minimal => 226

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

private theorem presetTextBytes_eq :
    presetTextBytes .mainnet = bytes0.size ∧ presetTextBytes .minimal = bytes1.size :=
  ⟨rfl, rfl⟩

def postOff : Preset → Nat
  | .mainnet => 0x4a
  | .minimal => 0x46

def loopOff (p : Preset) : Nat := postOff p + 0x12
def tailOff (p : Preset) : Nat := postOff p + 0x36
def okEpiOff (p : Preset) : Nat := tailOff p + 0x12
def errOff (p : Preset) : Nat := postOff p + 0x80
def overflowOff (p : Preset) : Nat := postOff p + 0x64

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| (0x00000097#32 : BitVec 32)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| (0x000080e7#32 : BitVec 32)

/-- Unlinked-call patched byte at offset `i` (independent of `hi1`/`lo1`). -/
def rawLinkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    match p with
    | .mainnet => bytes0[i]?.getD 0
    | .minimal => bytes1[i]?.getD 0
  let q := postOff p
  let patched : UInt8 :=
    if i = q + 0x09 then 0xec
    else if i = q + 0x0b then 0x06
    else if i = q + 0x10 then 0x9d
    else if i = q + 0x1f then 0xe8
    else if i = q + 0x23 then 0xf6
    else if i = q + 0x29 then 0xee
    else if i = q + 0x2b then 0x02
    else if i = q + 0x34 then 0xf9
    else if i = q + 0x35 then 0xfd
    else if i = q + 0x3f then 0xe3
    else raw
  BitVec.ofNat 8 patched.toNat

/-- Linked byte at offset `i`, resolving `R_RISCV_CALL_PLT` at `+0x20` and internal branches/jumps. -/
def linkedByte (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12) (i : Nat) : BitVec 8 :=
  let w32 := auipcWord hi1
  let w36 := jalrWord lo1
  if i = 0x20 then w32.extractLsb' 0 8
  else if i = 0x21 then w32.extractLsb' 8 8
  else if i = 0x22 then w32.extractLsb' 16 8
  else if i = 0x23 then w32.extractLsb' 24 8
  else if i = 0x24 then w36.extractLsb' 0 8
  else if i = 0x25 then w36.extractLsb' 8 8
  else if i = 0x26 then w36.extractLsb' 16 8
  else if i = 0x27 then w36.extractLsb' 24 8
  else rawLinkedByte p i

private theorem linkedByte_ne (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (i : Nat)
    (h : i < 0x20 ∨ 0x28 ≤ i) :
    linkedByte p hi lo i = rawLinkedByte p i := by
  unfold linkedByte
  have h20 : i ≠ 0x20 := by omega
  have h21 : i ≠ 0x21 := by omega
  have h22 : i ≠ 0x22 := by omega
  have h23 : i ≠ 0x23 := by omega
  have h24 : i ≠ 0x24 := by omega
  have h25 : i ≠ 0x25 := by omega
  have h26 : i ≠ 0x26 := by omega
  have h27 : i ≠ 0x27 := by omega
  simp only [h20, h21, h22, h23, h24, h25, h26, h27, ↓reduceIte]

set_option maxRecDepth 200000 in
private theorem relocs_check :
    relocations0 = [
      ⟨0x20, "lantern_get_current_epoch", "R_RISCV_CALL_PLT"⟩,
      ⟨0x52, ".local+0xca", "R_RISCV_BRANCH"⟩,
      ⟨0x5a, ".local+0x80", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x68, ".local+0x78", "R_RISCV_BRANCH"⟩,
      ⟨0x6c, ".local+0x78", "R_RISCV_BRANCH"⟩,
      ⟨0x72, ".local+0xae", "R_RISCV_BRANCH"⟩,
      ⟨0x7e, ".local+0x5c", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x88, ".local+0x8e", "R_RISCV_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0x20, "lantern_get_current_epoch", "R_RISCV_CALL_PLT"⟩,
      ⟨0x4e, ".local+0xc6", "R_RISCV_BRANCH"⟩,
      ⟨0x56, ".local+0x7c", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x64, ".local+0x74", "R_RISCV_BRANCH"⟩,
      ⟨0x68, ".local+0x74", "R_RISCV_BRANCH"⟩,
      ⟨0x6e, ".local+0xaa", "R_RISCV_BRANCH"⟩,
      ⟨0x7a, ".local+0x58", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x84, ".local+0x8a", "R_RISCV_BRANCH"⟩
    ] ∧
    bytes0.size = 230 ∧ bytes1.size = 226 :=
  ⟨rfl, rfl, by decide, by decide⟩

private def rHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawLinkedByte p (off + 1)).append (rawLinkedByte p off)

private def rWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawLinkedByte p (off + 3)).append (rawLinkedByte p (off + 2))).append
    (rawLinkedByte p (off + 1))).append (rawLinkedByte p off)

private def lHalf (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12) (off : Nat) : BitVec 16 :=
  (linkedByte p hi1 lo1 (off + 1)).append (linkedByte p hi1 lo1 off)

private def lWord (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12) (off : Nat) : BitVec 32 :=
  (((linkedByte p hi1 lo1 (off + 3)).append (linkedByte p hi1 lo1 (off + 2))).append
    (linkedByte p hi1 lo1 (off + 1))).append (linkedByte p hi1 lo1 off)

private theorem lHalf_eq_rHalf (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12) (off : Nat)
    (h : off + 1 < 0x20 ∨ 0x28 ≤ off) :
    lHalf p hi1 lo1 off = rHalf p off := by
  unfold lHalf rHalf
  rw [linkedByte_ne p hi1 lo1 (off + 1) (by omega), linkedByte_ne p hi1 lo1 off (by omega)]

private theorem lWord_eq_rWord (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12) (off : Nat)
    (h : off + 3 < 0x20 ∨ 0x28 ≤ off) :
    lWord p hi1 lo1 off = rWord p off := by
  unfold lWord rWord
  rw [linkedByte_ne p hi1 lo1 (off + 3) (by omega), linkedByte_ne p hi1 lo1 (off + 2) (by omega),
      linkedByte_ne p hi1 lo1 (off + 1) (by omega), linkedByte_ne p hi1 lo1 off (by omega)]

/-! ### Exact Byte Checks -/

private theorem ch_p0  (p : Preset) : rHalf p 0x00 = 0x7159#16 := by cases p <;> decide
private theorem ch_p1  (p : Preset) : rHalf p 0x02 = 0xe806#16 := by cases p <;> decide
private theorem ch_p2  (p : Preset) : rHalf p 0x04 = 0xec26#16 := by cases p <;> decide
private theorem ch_p3  (p : Preset) : rHalf p 0x06 = 0xf04a#16 := by cases p <;> decide
private theorem ch_p4  (p : Preset) : rHalf p 0x08 = 0xf44e#16 := by cases p <;> decide
private theorem ch_p5  (p : Preset) : rHalf p 0x0a = 0xf852#16 := by cases p <;> decide
private theorem ch_p6  (p : Preset) : rHalf p 0x0c = 0xfc56#16 := by cases p <;> decide
private theorem ch_p7  (p : Preset) : rHalf p 0x0e = 0xe0da#16 := by cases p <;> decide
private theorem ch_p8  (p : Preset) : rHalf p 0x10 = 0xe4de#16 := by cases p <;> decide
private theorem ch_p9  (p : Preset) : rHalf p 0x12 = 0xe8e2#16 := by cases p <;> decide
private theorem ch_p10 (p : Preset) : rHalf p 0x14 = 0xece6#16 := by cases p <;> decide
private theorem ch_p11 (p : Preset) : rHalf p 0x16 = 0xf0ea#16 := by cases p <;> decide
private theorem ch_p12 (p : Preset) : rHalf p 0x18 = 0x84aa#16 := by cases p <;> decide
private theorem ch_p13 (p : Preset) : rHalf p 0x1a = 0x892e#16 := by cases p <;> decide
private theorem ch_p14 (p : Preset) : rHalf p 0x1c = 0x89b2#16 := by cases p <;> decide
private theorem ch_p15 (p : Preset) : rHalf p 0x1e = 0x858a#16 := by cases p <;> decide

private theorem ch_p18 (p : Preset) : rWord p 0x28 = 0x00093283#32 := by cases p <;> decide
private theorem ch_p19 (p : Preset) : rHalf p 0x2c = 0x12e1#16     := by cases p <;> decide

private theorem mw_2e : rWord .mainnet 0x2e = 0x000808b7#32 := by decide
private theorem mw_32 : rWord .mainnet 0x32 = 0x13088893#32 := by decide
private theorem mh_36 : rHalf .mainnet 0x36 = 0x98a6#16     := by decide
private theorem mw_38 : rWord .mainnet 0x38 = 0x0008b583#32 := by decide
private theorem mw_3c : rWord .mainnet 0x3c = 0x000808b7#32 := by decide
private theorem mw_40 : rWord .mainnet 0x40 = 0x12888893#32 := by decide
private theorem mh_44 : rHalf .mainnet 0x44 = 0x98a6#16     := by decide
private theorem mw_46 : rWord .mainnet 0x46 = 0x0008b503#32 := by decide

private theorem nh_2e : rHalf .minimal 0x2e = 0x6885#16     := by decide
private theorem nw_30 : rWord .minimal 0x30 = 0x13088893#32 := by decide
private theorem nh_34 : rHalf .minimal 0x34 = 0x98a6#16     := by decide
private theorem nw_36 : rWord .minimal 0x36 = 0x0008b583#32 := by decide
private theorem nh_3a : rHalf .minimal 0x3a = 0x6885#16     := by decide
private theorem nw_3c : rWord .minimal 0x3c = 0x12888893#32 := by decide
private theorem nh_40 : rHalf .minimal 0x40 = 0x98a6#16     := by decide
private theorem nw_42 : rWord .minimal 0x42 = 0x0008b503#32 := by decide

private theorem ch_q00 (p : Preset) : rHalf p (postOff p)        = 0x9526#16     := by cases p <;> decide
private theorem cw_q02 (p : Preset) : rWord p (postOff p + 0x02) = 0x00359313#32 := by cases p <;> decide
private theorem ch_q06 (p : Preset) : rHalf p (postOff p + 0x06) = 0x0361#16     := by cases p <;> decide
private theorem cw_q08 (p : Preset) : rWord p (postOff p + 0x08) = 0x0662ec63#32 := by cases p <;> decide
private theorem ch_q0c (p : Preset) : rHalf p (postOff p + 0x0c) = 0x6f82#16     := by cases p <;> decide
private theorem ch_q0e (p : Preset) : rHalf p (postOff p + 0x0e) = 0x4601#16     := by cases p <;> decide
private theorem ch_q10 (p : Preset) : rHalf p (postOff p + 0x10) = 0xc19d#16     := by cases p <;> decide

private theorem cw_lp00 (p : Preset) : rWord p (loopOff p)        = 0x06853283#32 := by cases p <;> decide
private theorem cw_lp04 (p : Preset) : rWord p (loopOff p + 0x04) = 0x07053303#32 := by cases p <;> decide
private theorem cw_lp08 (p : Preset) : rWord p (loopOff p + 0x08) = 0x05053383#32 := by cases p <;> decide
private theorem cw_lp0c (p : Preset) : rWord p (loopOff p + 0x0c) = 0x005fe863#32 := by cases p <;> decide
private theorem cw_lp10 (p : Preset) : rWord p (loopOff p + 0x10) = 0x006ff663#32 := by cases p <;> decide
private theorem ch_lp14 (p : Preset) : rHalf p (loopOff p + 0x14) = 0x93b2#16 := by cases p <;> decide
private theorem cw_lp16 (p : Preset) : rWord p (loopOff p + 0x16) = 0x02c3ee63#32 := by cases p <;> decide
private theorem ch_lp1a (p : Preset) : rHalf p (loopOff p + 0x1a) = 0x861e#16 := by cases p <;> decide
private theorem cw_lp1c (p : Preset) : rWord p (loopOff p + 0x1c) = 0x08050513#32 := by cases p <;> decide
private theorem ch_lp20 (p : Preset) : rHalf p (loopOff p + 0x20) = 0x15fd#16 := by cases p <;> decide
private theorem ch_lp22 (p : Preset) : rHalf p (loopOff p + 0x22) = 0xfdf9#16 := by cases p <;> decide

private theorem cw_tl00 (p : Preset) : rWord p (tailOff p)        = 0x3b9ad2b7#32 := by cases p <;> decide
private theorem cw_tl04 (p : Preset) : rWord p (tailOff p + 0x04) = 0xa0028293#32 := by cases p <;> decide
private theorem cw_tl08 (p : Preset) : rWord p (tailOff p + 0x08) = 0x00c2e363#32 := by cases p <;> decide
private theorem ch_tl0c (p : Preset) : rHalf p (tailOff p + 0x0c) = 0x8616#16     := by cases p <;> decide
private theorem cw_tl0e (p : Preset) : rWord p (tailOff p + 0x0e) = 0x00c9b023#32 := by cases p <;> decide

private theorem ch_ok0  (p : Preset) : rHalf p (okEpiOff p) = 0x4501#16 := by cases p <;> decide
private theorem ch_err0 (p : Preset) : rHalf p (errOff p)   = 0x4505#16 := by cases p <;> decide


private inductive Exit
  | ok | overflow | tooSmall

private def epilogueOff (p : Preset) : Exit → Nat
  | .ok => okEpiOff p
  | .overflow => overflowOff p
  | .tooSmall => errOff p

private def exitImm : Exit → BitVec 6
  | .ok => 0#6
  | .overflow => 4#6
  | .tooSmall => 1#6

private def exitWord : Exit → BitVec 16
  | .ok => 0x4501#16
  | .overflow => 0x4511#16
  | .tooSmall => 0x4505#16

private theorem ch_exit (p : Preset) (kind : Exit) :
    rHalf p (epilogueOff p kind) = exitWord kind := by cases p <;> cases kind <;> decide

private theorem ch_epi_00 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x02) = 0x60c2#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_02 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x04) = 0x64e2#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_04 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x06) = 0x7902#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_06 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x08) = 0x79a2#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_08 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x0a) = 0x7a42#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_0a (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x0c) = 0x7ae2#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_0c (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x0e) = 0x6b06#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_0e (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x10) = 0x6ba6#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_10 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x12) = 0x6c46#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_12 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x14) = 0x6ce6#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_14 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x16) = 0x7d06#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_16 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x18) = 0x6165#16 := by cases p <;> cases kind <;> decide
private theorem ch_epi_18 (p : Preset) (kind : Exit) : rHalf p (epilogueOff p kind + 0x1a) = 0x8082#16 := by cases p <;> cases kind <;> decide

/-! ## Decoded Instructions -/

private abbrev iSubSp112 : instruction := .Make_instruction_C (.C_ADDI16SP 0x39#6)
private abbrev iAddSp112 : instruction := .Make_instruction_C (.C_ADDI16SP 0x07#6)
private abbrev iSdsp (u6 : BitVec 6) (r : BitVec 5) : instruction := .Make_instruction_C (.C_SDSP (u6, .Regidx r))
private abbrev iLdsp (u6 : BitVec 6) (r : BitVec 5) : instruction := .Make_instruction_C (.C_LDSP (u6, .Regidx r))
private abbrev iCmv (rd rs : BitVec 5) : instruction := .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs))
abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
abbrev iJalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
abbrev iLd (imm12 : BitVec 12) (rs1 rd : BitVec 5) : instruction :=
  .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
private abbrev iCaddi (imm6 : BitVec 6) (rd : BitVec 5) : instruction := .Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
private abbrev iLui (imm20 : BitVec 20) (rd : BitVec 5) : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx rd, .LUI))
private abbrev iClui1 : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi (imm12 : BitVec 12) (rs1 rd : BitVec 5) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))
private abbrev iCadd (rd rs2 : BitVec 5) : instruction := .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs2))
private abbrev iSlli3 : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 11#5, .Regidx 6#5, .SLLI))
private abbrev iBltu (imm13 : BitVec 13) (rs1 rs2 : BitVec 5) : instruction :=
  .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU))
abbrev iBgeu (imm13 : BitVec 13) (rs1 rs2 : BitVec 5) : instruction :=
  .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU))
private abbrev iCli (imm6 : BitVec 6) (rd : BitVec 5) : instruction := .Make_instruction_C (.C_LI (imm6, .Regidx rd))
private abbrev iBeqzEmpty : instruction := .Make_instruction_C (.C_BEQZ (0x13#8, .Cregidx 3#3))
private abbrev iBnezLoop  : instruction := .Make_instruction_C (.C_BNEZ (0xef#8, .Cregidx 3#3))
private abbrev iSdOut : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 19#5, 8))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

-- Callee 1 (`lantern_get_current_epoch`) and Callee 3 (`lantern_compute_epoch_at_slot`) instructions
private abbrev c1Inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev c1Inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev c1Inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev c1Inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev c1Inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))

private abbrev c3Inst0 : instruction := .Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))
private abbrev c3Inst1 (p : Preset) : instruction :=
  .Make_instruction_C (.C_SRLI (if p = .mainnet then 5#6 else 3#6, ⟨4#3⟩))
private abbrev c3Inst2 : instruction := .Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨4#3⟩))
private abbrev c3Inst3 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))

/-! ### Bitvector / Decode Helpers -/

private theorem sp_ne_val (r : BitVec 5) (h : r ≠ 2#5) : (regidx.Regidx r != sp) = true := by
  rw [show sp = .Regidx 2#5 from rfl, bne_regidx]; simpa using h

private theorem zreg_ne_val (r : BitVec 5) (h : r ≠ 0#5) : (regidx.Regidx r != zreg) = true := by
  rw [show zreg = .Regidx 0#5 from rfl, bne_regidx]; simpa using h

private theorem dec_subSp112 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7159#16).run m = .ok iSubSp112 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSubSp112
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare,
    show sp = .Regidx 2#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_addSp112 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6165#16).run m = .ok iAddSp112 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddSp112
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare,
    show sp = .Regidx 2#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_sdsp_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe806#16).run m = .ok (iSdsp 2#6 1#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xec26#16).run m = .ok (iSdsp 3#6 9#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf04a#16).run m = .ok (iSdsp 4#6 18#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_40 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf44e#16).run m = .ok (iSdsp 5#6 19#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf852#16).run m = .ok (iSdsp 6#6 20#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_56 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xfc56#16).run m = .ok (iSdsp 7#6 21#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_64 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe0da#16).run m = .ok (iSdsp 8#6 22#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_72 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe4de#16).run m = .ok (iSdsp 9#6 23#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe8e2#16).run m = .ok (iSdsp 10#6 24#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_88 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xece6#16).run m = .ok (iSdsp 11#6 25#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp_96 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf0ea#16).run m = .ok (iSdsp 12#6 26#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ldsp_0_31 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6f82#16).run m = .ok (iLdsp 0#6 31#5) m := by
  have hne : (regidx.Regidx 31#5 != zreg) = true := zreg_ne_val 31#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x60c2#16).run m = .ok (iLdsp 2#6 1#5) m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := zreg_ne_val 1#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x64e2#16).run m = .ok (iLdsp 3#6 9#5) m := by
  have hne : (regidx.Regidx 9#5 != zreg) = true := zreg_ne_val 9#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7902#16).run m = .ok (iLdsp 4#6 18#5) m := by
  have hne : (regidx.Regidx 18#5 != zreg) = true := zreg_ne_val 18#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_40 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x79a2#16).run m = .ok (iLdsp 5#6 19#5) m := by
  have hne : (regidx.Regidx 19#5 != zreg) = true := zreg_ne_val 19#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7a42#16).run m = .ok (iLdsp 6#6 20#5) m := by
  have hne : (regidx.Regidx 20#5 != zreg) = true := zreg_ne_val 20#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_56 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7ae2#16).run m = .ok (iLdsp 7#6 21#5) m := by
  have hne : (regidx.Regidx 21#5 != zreg) = true := zreg_ne_val 21#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_64 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6b06#16).run m = .ok (iLdsp 8#6 22#5) m := by
  have hne : (regidx.Regidx 22#5 != zreg) = true := zreg_ne_val 22#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_72 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6ba6#16).run m = .ok (iLdsp 9#6 23#5) m := by
  have hne : (regidx.Regidx 23#5 != zreg) = true := zreg_ne_val 23#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6c46#16).run m = .ok (iLdsp 10#6 24#5) m := by
  have hne : (regidx.Regidx 24#5 != zreg) = true := zreg_ne_val 24#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_88 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6ce6#16).run m = .ok (iLdsp 11#6 25#5) m := by
  have hne : (regidx.Regidx 25#5 != zreg) = true := zreg_ne_val 25#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp_96 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7d06#16).run m = .ok (iLdsp 12#6 26#5) m := by
  have hne : (regidx.Regidx 26#5 != zreg) = true := zreg_ne_val 26#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cmv_9_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x84aa#16).run m = .ok (iCmv 9#5 10#5) m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := zreg_ne_val 10#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cmv_18_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x892e#16).run m = .ok (iCmv 18#5 11#5) m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := zreg_ne_val 11#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cmv_19_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x89b2#16).run m = .ok (iCmv 19#5 12#5) m := by
  have hne : (regidx.Regidx 12#5 != zreg) = true := zreg_ne_val 12#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cmv_12_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x861e#16).run m = .ok (iCmv 12#5 7#5) m := by
  have hne : (regidx.Regidx 7#5 != zreg) = true := zreg_ne_val 7#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cmv_11_2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x858a#16).run m = .ok (iCmv 11#5 2#5) m := by
  have hne : (regidx.Regidx 2#5 != zreg) = true := zreg_ne_val 2#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cmv_12_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8616#16).run m = .ok (iCmv 12#5 5#5) m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := zreg_ne_val 5#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd_17_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98a6#16).run m = .ok (iCadd 17#5 9#5) m := by
  have hne : (regidx.Regidx 9#5 != zreg) = true := zreg_ne_val 9#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd_10_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9526#16).run m = .ok (iCadd 10#5 9#5) m := by
  have hne : (regidx.Regidx 9#5 != zreg) = true := zreg_ne_val 9#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd_7_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x93b2#16).run m = .ok (iCadd 7#5 12#5) m := by
  have hne : (regidx.Regidx 12#5 != zreg) = true := zreg_ne_val 12#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddi_5_m8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x12e1#16).run m = .ok (iCaddi 0x38#6 5#5) m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := zreg_ne_val 5#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddi_6_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0361#16).run m = .ok (iCaddi 0x18#6 6#5) m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := zreg_ne_val 6#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddi_11_m1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x15fd#16).run m = .ok (iCaddi 0x3f#6 11#5) m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := zreg_ne_val 11#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_clui1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok iClui1 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := sp_ne_val 17#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iClui1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli_0_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4601#16).run m = .ok (iCli 0#6 12#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli_0_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (iCli 0#6 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli_1_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok (iCli 1#6 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli_4_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok (iCli 4#6 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_beqzEmpty (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc19d#16).run m = .ok iBeqzEmpty m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqzEmpty
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_bnezLoop (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xfdf9#16).run m = .ok iBnezLoop m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBnezLoop
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := zreg_ne_val 1#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

-- 32-bit instruction decodes
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_0_18_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00093283#32).run m = .ok (iLd 0#12 18#5 5#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_0_17_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b583#32).run m = .ok (iLd 0#12 17#5 11#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_0_17_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b503#32).run m = .ok (iLd 0#12 17#5 10#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_104 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06853283#32).run m = .ok (iLd 0x068#12 10#5 5#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_112 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07053303#32).run m = .ok (iLd 0x070#12 10#5 6#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05053383#32).run m = .ok (iLd 0x050#12 10#5 7#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000808b7#32).run m = .ok (iLui 0x00080#20 17#5) m := by
  unfold ext_decode encdec_backwards iLui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_luiMin (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3b9ad2b7#32).run m = .ok (iLui 0x3b9ad#20 5#5) m := by
  unfold ext_decode encdec_backwards iLui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_130 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x13088893#32).run m = .ok (iAddi 0x130#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_128 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x12888893#32).run m = .ok (iAddi 0x128#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_080 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08050513#32).run m = .ok (iAddi 0x080#12 10#5 10#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_min (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xa0028293#32).run m = .ok (iAddi 0xa00#12 5#5 5#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00359313#32).run m = .ok iSlli3 m := by
  unfold ext_decode encdec_backwards iSlli3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_small (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0662ec63#32).run m = .ok (iBltu 120#13 5#5 6#5) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_skip (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x005fe863#32).run m = .ok (iBltu 16#13 31#5 5#5) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_overflow (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02c3ee63#32).run m = .ok (iBltu 60#13 7#5 12#5) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu_skip (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x006ff663#32).run m = .ok (iBgeu 12#13 31#5 6#5) m := by
  unfold ext_decode encdec_backwards iBgeu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_clamp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c2e363#32).run m = .ok (iBltu 6#13 5#5 12#5) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sdOut (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c9b023#32).run m = .ok iSdOut m := by
  unfold ext_decode encdec_backwards iSdOut
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

-- AUIPC / JALR bitvector helpers (from `lantern_get_previous_epoch`)
private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  have h1 : (auipcWord hi20).toNat = (hi20.setWidth 32 <<< 12).toNat ||| 0x97 := rfl
  have h2 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; simpa using or_add_of_lt (a := hi20.toNat) (b := 0x97) (k := 12) (by omega)

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  have hdisj : (jalrWord lo12).toNat = (lo12.signExtend 32 <<< 20).toNat ||| 0x80e7 := rfl
  have hsh : (lo12.signExtend 32 <<< 20).toNat = lo12.toNat * 1048576 := by
    have hlt : lo12.toNat < 4096 := lo12.isLt
    rw [BitVec.toNat_shiftLeft]
    have hse0 : BitVec.setWidth 12 (lo12.signExtend 32) = lo12 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp [BitVec.getElem_setWidth, BitVec.getElem_signExtend, hi, show i < 32 by omega]
    have hse : (lo12.signExtend 32).toNat % 4096 = lo12.toNat := by
      have h' := congrArg BitVec.toNat hse0
      simpa [BitVec.toNat_setWidth, show (2 ^ 12 : Nat) = 4096 by decide] using h'
    have hmul : (lo12.signExtend 32).toNat * 2 ^ 20 = ((lo12.signExtend 32).toNat <<< 20) :=
      (Nat.shiftLeft_eq _ 20).symm
    have hmod : ((lo12.signExtend 32).toNat <<< 20) % 2 ^ 32 = lo12.toNat * 2 ^ 20 := by
      rw [← hmul]
      calc ((lo12.signExtend 32).toNat * 2 ^ 20) % 2 ^ 32
          = (((lo12.signExtend 32).toNat * 2 ^ 20) % (4096 * 2 ^ 20)) := rfl
        _ = ((lo12.signExtend 32).toNat % 4096) * 2 ^ 20 := by rw [Nat.mul_mod_mul_right]
        _ = lo12.toNat * 2 ^ 20 := by rw [hse]
    simpa [Nat.shiftLeft_eq] using hmod
  rw [hdisj, hsh]; simpa using or_add_of_lt (a := lo12.toNat) (b := 0x80e7) (k := 20) (by omega)

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hhi : hi < 12) (hlo : lo ≤ hi) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo = Sail.BitVec.extractLsb (0x97#32 : BitVec 32) hi lo := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo = hi20.toNat * (4096 / 2 ^ lo) + (0x97 >>> lo) := by
    have hpow : 2 ^ lo ∣ 4096 := by rw [show (4096 : Nat) = 2 ^ 12 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨q, hq⟩
    have hq' : 4096 / 2 ^ lo = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [hq', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hq]
    rw [show hi20.toNat * (2 ^ lo * q) + 0x97 = 2 ^ lo * (hi20.toNat * q) + 0x97 by
      rw [Nat.mul_left_comm]]
    rw [Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 4096 / 2 ^ lo := by
    have hpow : 2 ^ lo * 2 ^ (hi - lo + 1) ∣ 4096 := by
      rw [← Nat.pow_add, show (4096 : Nat) = 2 ^ 12 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨q, hq⟩; refine ⟨q, ?_⟩
    rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem auipc_extract_31_12 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 31 12 = hi20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  have : (hi20.toNat * 4096 + 0x97) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hhi : hi < 20) (hlo : lo ≤ hi) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo = Sail.BitVec.extractLsb (0x80e7#32 : BitVec 32) hi lo := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x80e7) >>> lo = lo12.toNat * (1048576 / 2 ^ lo) + (0x80e7 >>> lo) := by
    have hpow : 2 ^ lo ∣ 1048576 := by rw [show (1048576 : Nat) = 2 ^ 20 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨q, hq⟩
    have hq' : 1048576 / 2 ^ lo = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [hq', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hq]
    rw [show lo12.toNat * (2 ^ lo * q) + 0x80e7 = 2 ^ lo * (lo12.toNat * q) + 0x80e7 by
      rw [Nat.mul_left_comm]]
    rw [Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 1048576 / 2 ^ lo := by
    have hpow : 2 ^ lo * 2 ^ (hi - lo + 1) ∣ 1048576 := by
      rw [← Nat.pow_add, show (1048576 : Nat) = 2 ^ 20 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨q, hq⟩; refine ⟨q, ?_⟩
    rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem jalr_extract_31_20 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 31 20 = lo12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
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
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 24595 % 2 ^ 15 % 4096 = 19 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ 15 % 4096 = 0x97 := by
    have : 2 ^ 15 = 4096 * 8 := by decide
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
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 0x00033 % 2 ^ 20 % 4096 = 0x33 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ 20 % 4096 = 0x97 := by
    have : 2 ^ 20 = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]; omega
  rw [h1, h2] at h; omega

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

theorem dec_auipc (hi20 : BitVec 20) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (auipcWord hi20)).run s = .ok (iAuipc hi20) s := by
  unfold ext_decode encdec_backwards iAuipc
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, Helpers.run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_jalr (lo12 : BitVec 12) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (jalrWord lo12)).run s = .ok (iJalr lo12) s := by
  unfold ext_decode encdec_backwards iJalr
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, Helpers.run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem dec_c1_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok c1Inst0 s := by
  have hne : (regidx.Regidx 2#5 != zreg) = true := zreg_ne_val 2#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards c1Inst0
  simp (config := {decide := true}) [run_andM, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, hne]

private theorem dec_c1_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok c1Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c1Inst1
  simp (config := {decide := true}) [run_andM, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c1_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03050513#32).run s = .ok c1Inst2 s := by
  unfold ext_decode encdec_backwards c1Inst2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, Helpers.run_encdec_reg_ok, Helpers.run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c1_5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok c1Inst5 s := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := zreg_ne_val 1#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards c1Inst5
  simp (config := {decide := true}) [run_andM, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, hne]

private theorem dec_c1_6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok c1Inst6 s := by
  have hne : (regidx.Regidx 2#5 != zreg) = true := zreg_ne_val 2#5 (by decide)
  unfold ext_decode_compressed encdec_compressed_backwards c1Inst6
  simp (config := {decide := true}) [run_andM, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, hne]

private theorem dec_c3_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6110#16).run s = .ok c3Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c3Inst0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_1_mainnet (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8215#16).run s = .ok (c3Inst1 .mainnet) s := by
  unfold ext_decode_compressed encdec_compressed_backwards c3Inst1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_1_minimal (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x820d#16).run s = .ok (c3Inst1 .minimal) s := by
  unfold ext_decode_compressed encdec_compressed_backwards c3Inst1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok c3Inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c3Inst2
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok c3Inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c3Inst3
  simp (config := {decide := true}) [run_andM, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Contract Setup: `dataAccessesAt`, `targetAt`, `cpuStep`, `SailDWalk`, `HasCalleePreset` -/

def memWrite64 : Lantern.Reference.Memory → Addr → BitVec 64 → Lantern.Reference.Memory :=
  _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (uimm6, _)) =>
      [{ write := true, address := s.reg 2#5 + BitVec.ofNat 64 (8 * uimm6.toNat), bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (uimm6, _)) =>
      [{ write := false, address := s.reg 2#5 + BitVec.ofNat 64 (8 * uimm6.toNat), bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, _, .Regidx rs1, 8)) =>
      [{ write := true, address := s.reg rs1, bytes := 8 }]
  | i => _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses i s

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP imm6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm6 +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (uimm6, .Regidx rs2)) =>
      { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * uimm6.toNat)) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (uimm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * uimm6.toNat)))
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
          pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_U (.UTYPE (imm20, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm20 +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 <<< sh.toNat)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (0x13#8, .Cregidx 3#3)) =>
      { s with pc := if s.reg 11#5 = 0#64 then s.pc + 38#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_BNEZ (0xef#8, .Cregidx 3#3)) =>
      { s with pc := if s.reg 11#5 ≠ 0#64 then s.pc + (-34#64 : Addr) else (cpuAdvance s 2).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 19#5, 8)) =>
      { cpuAdvance s 4 with mem := memWrite64 s.mem (s.reg 19#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  -- Callers use the same Sail walk and architectural projection.
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 5#3, 6#8)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 2#5 + 24#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 5#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_C (.C_BNEZ (12#8, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 24#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_C (.C_BNEZ (24#8, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 48#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx rd, true)) =>
      cpuPut (cpuAdvance s 4) rd (if s.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else
        BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat))
  | .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 7#5, .Regidx 5#5,
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 7#5).toNat * (s.reg 6#5).toNat) % 2^64))
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 13#5, 8)) =>
      { cpuAdvance s 4 with mem := memWrite64 s.mem (s.reg 13#5) (s.reg 5#5) }
  -- Consolidation churn callers.
  | .Make_instruction_C (.C_BNEZ (19#8, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 38#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_BNEZ (14#8, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 28#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 - s.reg 6#5)
  -- Instructions in the Gloas builder quorum caller.
  | .Make_instruction_C (.C_BNEZ (17#8, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 34#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx 5#5, .Regidx 5#5, .SRLI)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 >>> sh.toNat)
  | .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 5#5, .Regidx rd, op)) =>
      cpuPut (cpuAdvance s 4) rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg 5#5) (s.reg 6#5) op.result_part)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx 7#5, .BNE)) =>
      { s with pc := if s.reg 7#5 ≠ 0#64 then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 9#5, 8)) =>
      { cpuAdvance s 4 with mem := memWrite64 s.mem (s.reg 9#5) (s.reg 5#5) }
  -- Base reward and the Newton square-root loop.
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 2#8)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 2#5 + 8#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 2#8)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5 + 8#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_C (.C_SLLI (15#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 15)
  | .Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, true)) =>
      cpuPut (cpuAdvance s 4) 6#5 (if s.reg 5#5 = 0#64 then 0xffffffffffffffff#64 else
        BitVec.ofNat 64 ((s.reg 6#5).toNat / (s.reg 5#5).toNat))
  | .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 7#5, 8)) =>
      { cpuAdvance s 4 with mem := memWrite64 s.mem (s.reg 7#5) (s.reg 6#5) }
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE)) =>
      { s with pc := if s.reg 12#5 ≠ s.reg 13#5 then s.pc + 14#64 else s.pc + 4#64 }
  | .Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true)) =>
      cpuPut (cpuAdvance s 4) 15#5 (if s.reg 13#5 = 0#64 then 0xffffffffffffffff#64 else
        BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 13#5).toNat))
  | .Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 15#5 >>> 1)
  | .Make_instruction_C (.C_J 0x7f8#11) =>
      { s with pc := s.pc + (-16#21 : BitVec 21).signExtend 64 }
  | i => _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU i s

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

theorem isCall_not_isRet {i : instruction} (hc : isCall i = true) : isRet i = false := by
  cases i with
  | Make_instruction_J _ => simp [isRet]
  | _ => simp [isCall] at hc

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
      exact ⟨(EStateM.Result.ok.inj hRun₂).2, hCpu₁.trans hCpu₂.symm, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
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
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₁ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₁; cases hNot₁
  | step hNot₁ hNotRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNot₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

def LinkedAt (e : Env) (p : Preset) (c1Base c3Base : Addr) : Prop :=
  ∃ hi1 hi3 : BitVec 20, ∃ lo1 lo3 : BitVec 12,
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (e.base + 0x20#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
    (c1Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base ∧
    e.placed = (RAMWindow e.base (fetchTextBytes p) ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < presetTextBytes p, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i) ∧
    RAMWindow c1Base 24 ∧ c1Base.toNat % 4 = 0 ∧
    (∀ j < 24, e.canRead (c1Base + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within c1Base.toNat 24 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
      e.cpu.mem (c1Base + BitVec.ofNat 64 i) =
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
    RAMWindow c3Base 12 ∧ c3Base.toNat % 4 = 0 ∧
    (∀ j < 12, e.canRead (c3Base + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within c3Base.toNat 12 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬Within c1Base.toNat 24 q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      e.cpu.mem (c3Base + BitVec.ofNat 64 i) =
        (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = fetchTextBytes p ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ c1Base c3Base : Addr, LinkedAt e p c1Base c3Base

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def FullArgumentPlacement (e : Env) (a : Args) : Prop :=
  RAMWindow (addr a.state) a.stateBytes ∧ RAMWindow (addr a.scratch) a.scratchBytes ∧
  (∀ q, argumentByte a q → ¬stack e q) ∧
  (∀ q, Within a.scratch a.scratchBytes q → ¬image e q) ∧
  (∀ q, Within a.state a.stateBytes q → e.canRead q 1 = true) ∧
  (∀ q, Within a.scratch a.scratchBytes q → e.canRead q 1 = true ∧ e.canWrite q 1 = true)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset ∧ FullArgumentPlacement e a }


/-! ## Memory & Step Helpers -/

private theorem memWrite64_eq_c1 :
    memWrite64 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem := rfl

private theorem memWrite64_outside (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : Fits base.toNat 8) (q : Addr) (hq : ¬Within base.toNat 8 q) :
    memWrite64 m base v q = m q := by
  have h0 := store64Mem_outside m base.toNat v hfit q hq
  change store64Mem m base v q = m q
  rw [show base = addr base.toNat from by apply BitVec.eq_of_toNat_eq; simp [addr]]
  exact h0

private theorem u64At_memWrite64 (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : Fits base.toNat 8) :
    u64At (memWrite64 m base v) base.toNat = v.toNat := by
  have h1 := u64At_store64Mem m base.toNat v hfit
  rw [show addr base.toNat = base from by apply BitVec.eq_of_toNat_eq; simp [addr]] at h1
  exact h1

private theorem read64Mem_memWrite64_self (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : Fits base.toNat 8) :
    read64Mem (memWrite64 m base v) base = v := by
  have hu := u64At_memWrite64 m base v hfit
  have h1 := read64Mem_eq_u64At (memWrite64 m base v) base.toNat hfit
  rw [show addr base.toNat = base from by apply BitVec.eq_of_toNat_eq; simp [addr]] at h1
  apply BitVec.eq_of_toNat_eq; omega

private theorem read64Mem_eq_of_agree (mem : Lantern.Reference.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (hfit : Fits a 8) (hagree : ∀ p, Within a 8 p → mem p = m p) :
    read64Mem mem (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := read64Mem_eq_u64At mem a hfit
  have h2 : u64At mem a = u64At m a := by
    have hb : ∀ j < 8, mem (BitVec.ofNat 64 (a + j)) = m (BitVec.ofNat 64 (a + j)) := fun j hj => by
      apply hagree; unfold Within; unfold Fits at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have b0 := hb 0 (by omega); simp only [Nat.add_zero] at b0
    have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega); have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
    simp only [u64At, readLE, byteAt, addr, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt m a)]

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem word32_of_bytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with hc | hc | hc | hc
  · simp [show i < 8 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem mod2_of_mod4_even {base : Addr} (h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]; omega

private theorem is_aligned4_false_of_mod4_eq2 {a : Addr} (h2 : a.toNat % 4 = 2) :
    is_aligned_vaddr (.Virtaddr a) 4 = false := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  have ht : (Int.ofNat a.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (a.toNat % 4) := Int.ofNat_tmod a.toNat 4
  rw [ht, h2]; decide

private theorem mod4_eq2_of_base {base : Addr} (h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 4 = 2) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 2 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]; omega

private theorem canReadSpan_of_forall {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa [BitVec.add_zero] using h 0 (Nat.zero_lt_succ n),
      ih (a + 1#64) fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (1 + j) (by omega)⟩

private theorem span_from_base {canRead : Addr → Nat → Bool}
    (base : Addr) (off len lim : Nat) (_hwrap : base.toNat + off + lim ≤ 2 ^ 64)
    (hCR : ∀ i < len, canRead (base + BitVec.ofNat 64 i) 1 = true)
    (hle : off + lim ≤ len) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true := by
  apply canReadSpan_of_forall; intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCR (off + j) (by omega)

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) : ({ s with pc := p } : CPU).reg r = s.reg r := rfl
private theorem cpu_with_pc_mem (s : CPU) (p : Addr) : ({ s with pc := p } : CPU).mem = s.mem := rfl
private theorem cpuAdvance_mem (s : CPU) (n : Nat) : (cpuAdvance s n).mem = s.mem := rfl
private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) : (cpuAdvance s n).reg r = s.reg r := rfl
private theorem cpuPut_eq_writeRegCpu : cpuPut = writeRegCpu := rfl
private theorem with_regs_reg (p : Addr) (s : CPU) (m : Lantern.Reference.Memory) (r : Reg) :
    ({ pc := p, regs := s.regs, mem := m } : CPU).reg r = s.reg r := rfl

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hpc0 : a[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hpc0

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmask : (18446744073709551614#64 : BitVec 64)[i] = true := by
      have h1 : (18446744073709551614#64 : BitVec 64) = ~~~(1#64 : BitVec 64) := by decide
      rw [h1, BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      have htb : Nat.testBit 1 i = false := by
        cases i with | zero => contradiction | succ n => simp [Nat.testBit_succ]
      change Nat.testBit 1 i = false at htb; simp [htb]
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmask]

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq; change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt; rw [or_add_of_lt hlt]; omega
  dsimp only [isRVC, Functions.not]; rw [hextr]; rfl

private theorem isRVC_of_low_ne3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 ≠ 3) :
    isRVC (b1.append b0) = true := by
  have hne : Sail.BitVec.extractLsb (b1.append b0) 1 0 ≠ 3#2 := by
    intro heq; have hnat := congrArg BitVec.toNat heq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = (3#2 : BitVec 2).toNat at hnat
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_append, Nat.shiftLeft_eq] at hnat
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt; rw [or_add_of_lt hlt] at hnat
    have hpow2 : (2 ^ 2 : Nat) = 4 := rfl; have hpow8 : (2 ^ 8 : Nat) = 256 := rfl
    rw [hpow2, hpow8] at hnat; omega
  dsimp only [isRVC, Functions.not]
  cases hcmp : (Sail.BitVec.extractLsb (b1.append b0) 1 0 == 3#2)
  · rfl
  · exact absurd (beq_iff_eq.mp hcmp) hne

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19; rw [getLsbD_bvAppend]; simp
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  change (BitVec.signExtend 64 (hi20.append 0#12)).getLsbD k = (BitVec.signExtend 64 hi20 <<< 12).getLsbD k
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, getLsbD_bvAppend]
  by_cases h12 : k < 12
  · simp [hk, h12, show k < 32 by omega]
  · by_cases h32 : k < 32
    · simp [hk, h12, h32, show k - 12 < 20 by omega, show k - 12 < 64 by omega]
    · simp [hk, h12, show ¬(k < 20 + 12) by omega, show ¬(k - 12 < 20) by omega, show k - 12 < 64 by omega, hmsb]

private theorem read16_of_mem (s : CPU) (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((byteAt (off + 1)).append (byteAt off)) :=
  readValue_code_2 s base textLen byteAt off hoff hCode

private theorem read32_of_mem (s : CPU) (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((byteAt (off + 3)).append (byteAt (off + 2))).append
        (byteAt (off + 1))).append (byteAt off)) :=
  readValue_code_4 s base textLen byteAt off hoff hCode

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s bytes with mem := memWrite64 s.mem a v } := by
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
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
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
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]; exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Helpers.RegistersAgree.writeGpr (hregsNext.next target) d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢; simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]; rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · rw [cpu_with_pc_mem, cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]; simp only [setPC, setNextPC, writeGpr]; split <;> rfl
    exact agree.ram.of_mem_eq hmem

/-! ## Generic 2-byte and 4-byte Step Helpers -/

theorem step_rvc_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst exp : instruction) (rd : Reg) (val : Addr)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd val))
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd val) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    rw [hPc]; exact hWin.offset (hOk4 hRem)
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

theorem step_rvc_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (lbase rd : Reg) (imm : BitVec 12)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx lbase, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinL : RAMWindow (s.reg lbase + imm.signExtend 64) 8)
    (hAlignL : (s.reg lbase + imm.signExtend 64).toNat % 8 = 0)
    (hCanL : canReadSpan canRead (s.reg lbase + imm.signExtend 64) 8 = true)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg lbase + imm.signExtend 64))) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    rw [hPc]; exact hWin.offset (hOk4 hRem)
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  let exp : instruction := .Make_instruction_L (.LOAD (imm, .Regidx lbase, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexec := execute_LOAD8_RAM next s lbase rd imm
    (hBoard.of_system (SystemRegistersAgree.setNextPC m _))
    (hAgree.regs.next _) (hAgree.ram.of_mem_eq rfl) hWinL hAlignL hCanL
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd _ hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

theorem step_rvc_store8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (src sbase : Reg) (imm : BitVec 12)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx sbase, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinS : RAMWindow (s.reg sbase + imm.signExtend 64) 8)
    (hAlignS : (s.reg sbase + imm.signExtend 64).toNat % 8 = 0)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg sbase + imm.signExtend 64) (s.reg src) } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    rw [hPc]; exact hWin.offset (hOk4 hRem)
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src sbase imm hWinS hAlignS hexpand
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

theorem step_rvc_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0x8082#16)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.reg 1#5 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    rw [hPc]; exact hWin.offset (hOk4 hRem)
  have hread : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 _ (lookup_setNextPC m _) hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 iRet exp (s.reg 1#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 0x8082#16 hread (by decide) iRet (dec_ret m hBoard) hret, hboard', hagree'⟩

theorem step_rvc_jr_win4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0x8082#16)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.reg 1#5 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hread : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 _ (lookup_setNextPC m _) hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 iRet exp (s.reg 1#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 0x8082#16 hread (by decide) iRet (dec_ret m hBoard) hret, hboard', hagree'⟩

private theorem step_rvc_beqz_empty {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0xc19d#16) :
    ∃ m', stepScalar.run m = .ok (some iBeqzEmpty) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBeqzEmpty) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hPc]; exact hWin.offset (by omega)
  have hread : readValue s.mem s.pc 2 = 0xc19d#16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hbytes]
  let imm9 : BitVec 9 := (0x13#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 11#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBeqzEmpty).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBeqzEmpty, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 38#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 11#5 = 0#64) then setNextPC next (s.pc + 38#64) else next) := by
    have he := run_BTYPE_BEQ next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 11#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 11#5 = 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 iBeqzEmpty exp (decide (s.reg 11#5 = 0#64)) (s.pc + 38#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 11#5 = 0#64) = true then s.pc + 38#64 else pc' } = cpuStep s iBeqzEmpty := by
    dsimp only [cpuStep]; by_cases hc : s.reg 11#5 = 0#64 <;> simp [hc, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    0xc19d#16 hread (by decide) iBeqzEmpty (dec_beqzEmpty m hBoard) hret, hboard', hagree'⟩

private theorem step_rvc_bnez_loop {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0xfdf9#16) :
    ∃ m', stepScalar.run m = .ok (some iBnezLoop) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBnezLoop) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hPc]; exact hWin.offset (by omega)
  have hread : readValue s.mem s.pc 2 = 0xfdf9#16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hbytes]
  let imm9 : BitVec 9 := (0xef#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 11#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBnezLoop).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBnezLoop, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = (-34#64 : Addr) := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 11#5 ≠ 0#64) then setNextPC next (s.pc + (-34#64 : Addr)) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 11#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 11#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 iBnezLoop exp (decide (s.reg 11#5 ≠ 0#64)) (s.pc + (-34#64 : Addr)) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 11#5 ≠ 0#64) = true then s.pc + (-34#64 : Addr) else pc' } = cpuStep s iBnezLoop := by
    dsimp only [cpuStep]; by_cases hc : s.reg 11#5 ≠ 0#64 <;> simp [hc, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4
    0xfdf9#16 hread (by decide) iBnezLoop (dec_bnezLoop m hBoard) hret, hboard', hagree'⟩

theorem step_base_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hi20 : BitVec 20)
    (hb0 : byteAt off = (auipcWord hi20).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (auipcWord hi20).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (auipcWord hi20).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (auipcWord hi20).extractLsb' 24 8) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi20)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = auipcWord hi20 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (auipcWord hi20).extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hread2]; change (((auipcWord hi20).extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
    have h01 : ((auipcWord hi20).extractLsb' 0 16).extractLsb' 0 2 = (auipcWord hi20).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
    have hop : (auipcWord hi20).extractLsb' 0 2 = 3#2 := by
      simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using auipc_extract_lt12 hi20 1 0 (by omega) (by omega)
    simp [h01, hop]
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi20
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (iAuipc hi20) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    (auipcWord hi20) hread4 hrvc (iAuipc hi20) (dec_auipc hi20 m hBoard) hret, hboard', hagree'⟩

theorem step_base_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (lo12 : BitVec 12)
    (hb0 : byteAt off = (jalrWord lo12).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (jalrWord lo12).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (jalrWord lo12).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (jalrWord lo12).extractLsb' 24 8)
    (hx2 : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo12)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := s.reg 1#5 + lo12.signExtend 64 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = jalrWord lo12 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (jalrWord lo12).extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hread2]; change (((jalrWord lo12).extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
    have h01 : ((jalrWord lo12).extractLsb' 0 16).extractLsb' 0 2 = (jalrWord lo12).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
    have hop : (jalrWord lo12).extractLsb' 0 2 = 3#2 := by
      simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using jalr_extract_lt20 lo12 1 0 (by omega) (by omega)
    simp [h01, hop]
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jalr m s hAgree hBoard 4 lo12 1#5 1#5 hx2
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    (jalrWord lo12) hread4 hrvc (iJalr lo12) (dec_jalr lo12 m hBoard) hret, hboard', hagree'⟩

theorem step_base_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32)
    (hb0 : byteAt off = w32.extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = w32.extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = w32.extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = w32.extractLsb' 24 8)
    (hrvc : isRVC (w32.extractLsb' 0 16) = false)
    (inst : instruction) (hdec : (ext_decode w32).run m = .ok inst m)
    (rd : Reg) (val : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd val) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = w32.extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hAgree hBoard 4 inst rd val hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    w32 hread4 (hread2 ▸ hrvc) inst hdec hret, hboard', hagree'⟩

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem step_base_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32)
    (hb0 : byteAt off = w32.extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = w32.extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = w32.extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = w32.extractLsb' 24 8)
    (hrvc : isRVC (w32.extractLsb' 0 16) = false)
    (imm12 : BitVec 12) (rs1 rd : BitVec 5)
    (hdec : (ext_decode w32).run m = .ok (iLd imm12 rs1 rd) m)
    (hWinL : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8)
    (hAlignL : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0)
    (hCanL : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLd imm12 rs1 rd)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) := by
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iLd imm12 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) :=
    execute_LOAD8_RAM next s rs1 rd imm12
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hAgree.regs.next pc') (hAgree.ram.of_mem_eq rfl) hWinL hAlignL hCanL
  exact step_base_gpr m s hBoard hAgree base textLen byteAt off hoff hWin hBase4 ho2
    hSpan4 hSpan2a hSpan2b hCode hPc w32 hb0 hb1 hb2 hb3 hrvc (iLd imm12 rs1 rd) hdec rd _ hexec

private theorem step_base_store8_out {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hb0 : byteAt off = (0x00c9b023#32 : BitVec 32).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (0x00c9b023#32 : BitVec 32).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (0x00c9b023#32 : BitVec 32).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (0x00c9b023#32 : BitVec 32).extractLsb' 24 8)
    (hWinS : RAMWindow (s.reg 19#5) 8) (hAlignS : (s.reg 19#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdOut) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdOut) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = 0x00c9b023#32 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (0x00c9b023#32 : BitVec 32).extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hread2]; decide
  have hWinS' : RAMWindow (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using hWinS
  have hAlignS' : (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using hAlignS
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_store_8 m s hAgree hBoard 12#5 19#5 0#12 hWinS' hAlignS'
  have heq_cpu :
      { s with
        pc := (cpuAdvance s 4).pc
        mem := fun p =>
          if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 7#64 then (s.reg 12#5).extractLsb' 56 8
          else if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 6#64 then (s.reg 12#5).extractLsb' 48 8
          else if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 5#64 then (s.reg 12#5).extractLsb' 40 8
          else if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 4#64 then (s.reg 12#5).extractLsb' 32 8
          else if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 3#64 then (s.reg 12#5).extractLsb' 24 8
          else if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 2#64 then (s.reg 12#5).extractLsb' 16 8
          else if p = (s.reg 19#5 + (0#12 : BitVec 12).signExtend 64) + 1#64 then (s.reg 12#5).extractLsb' 8 8
          else if p = s.reg 19#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 12#5).extractLsb' 0 8
          else s.mem p } = cpuStep s iSdOut := by
    simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hag'' : StateAgrees canRead m' (cpuStep s iSdOut) := heq_cpu ▸ hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    0x00c9b023#32 hread4 hrvc iSdOut (dec_sdOut m hBoard) hret, hboard', hag''⟩

private theorem step_base_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32)
    (hb0 : byteAt off = w32.extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = w32.extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = w32.extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = w32.extractLsb' 24 8)
    (hrvc : isRVC (w32.extractLsb' 0 16) = false)
    (imm13 : BitVec 13) (rs1 rs2 : BitVec 5)
    (hdec : (ext_decode w32).run m = .ok (iBltu imm13 rs1 rs2) m)
    (haligned : Sail.BitVec.access (s.pc + imm13.signExtend 64) 0 = 0#1) :
    ∃ m', stepScalar.run m = .ok (some (iBltu imm13 rs1 rs2)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBltu imm13 rs1 rs2)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = w32.extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec0 := exec_BLTU next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')).bare imm13 rs2 rs1 haligned
  have hexec : (executeSupported (iBltu imm13 rs1 rs2)).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs1).toNat < (s.reg rs2).toNat) = true then
          setNextPC next (s.pc + imm13.signExtend 64)
        else next) := by
    simpa [iBltu, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 (iBltu imm13 rs1 rs2) (decide ((s.reg rs1).toNat < (s.reg rs2).toNat))
      (s.pc + imm13.signExtend 64) hexec
  have hcpu : { s with pc := if decide ((s.reg rs1).toNat < (s.reg rs2).toNat) = true
        then s.pc + imm13.signExtend 64 else pc' } = cpuStep s (iBltu imm13 rs1 rs2) := by
    dsimp only [cpuStep]; by_cases hcmp : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    w32 hread4 (hread2 ▸ hrvc) (iBltu imm13 rs1 rs2) hdec hret, hboard', hagree'⟩

theorem step_base_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32)
    (hb0 : byteAt off = w32.extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = w32.extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = w32.extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = w32.extractLsb' 24 8)
    (hrvc : isRVC (w32.extractLsb' 0 16) = false)
    (imm13 : BitVec 13) (rs1 rs2 : BitVec 5)
    (hdec : (ext_decode w32).run m = .ok (iBgeu imm13 rs1 rs2) m)
    (haligned : (imm13.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iBgeu imm13 rs1 rs2)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBgeu imm13 rs1 rs2)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = w32.extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec0 := run_BTYPE_BGEU next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 imm13 haligned hm2
  have hexec : (executeSupported (iBgeu imm13 rs1 rs2)).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true then
          setNextPC next (s.pc + imm13.signExtend 64)
        else next) := by
    dsimp only [iBgeu]
    change (executeSupported (.Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)))).run next = _
    rw [hexec0]
    by_cases hcmp : (s.reg rs2).toNat ≤ (s.reg rs1).toNat
    · simp [hcmp]
    · simp [hcmp]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 (iBgeu imm13 rs1 rs2) (decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat))
      (s.pc + imm13.signExtend 64) hexec
  have hcpu : { s with pc := if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true
        then s.pc + imm13.signExtend 64 else pc' } = cpuStep s (iBgeu imm13 rs1 rs2) := by
    dsimp only [cpuStep]; by_cases hcmp : (s.reg rs2).toNat ≤ (s.reg rs1).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    w32 hread4 (hread2 ▸ hrvc) (iBgeu imm13 rs1 rs2) hdec hret, hboard', hagree'⟩

/-! ## Callee `lantern_get_current_epoch` + `lantern_compute_epoch_at_slot` -/

private theorem and_not1_of_even {x : Addr} (hx : x.toNat % 2 = 0) : x &&& ~~~(1 : Addr) = x := by
  have hmask : ~~~(1 : Addr) = 18446744073709551614#64 := by decide
  rw [hmask]; apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and]
  cases i with
  | zero =>
    have hx0 : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hx]
    have hm0 : (18446744073709551614#64 : BitVec 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; decide
    rw [hx0, hm0]; rfl
  | succ k =>
    have hm : (18446744073709551614#64 : BitVec 64)[k + 1] = true := by
      rw [← hmask, BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      simp [Nat.testBit_succ]
    rw [hm, Bool.and_true]

private theorem cpuStep_ret_even (s : CPU) (h : (s.reg 1#5).toNat % 2 = 0) :
    cpuStep s iRet = { s with pc := s.reg 1#5 } := by
  change { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } = { s with pc := s.reg 1#5 }
  rw [and_not1_of_even h]

private theorem read64Mem_eq_of_mem_agree (m1 m2 : Lantern.Reference.Memory) (b : Addr)
    (hfit : Fits b.toNat 8) (h : ∀ q, Within b.toNat 8 q → m1 q = m2 q) :
    read64Mem m1 b = read64Mem m2 b := by
  have hb : ∀ j < 8, m1 (b + BitVec.ofNat 64 j) = m2 (b + BitVec.ofNat 64 j) := fun j hj => by
    apply h; unfold Within; unfold Fits at hfit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
  simp only [read64Mem, h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem linkedByte_of_rWord (p : Preset) (hi1 : BitVec 20) (lo1 : BitVec 12) (off : Nat)
    (h : 0x28 ≤ off) (w : BitVec 32) (hw : rWord p off = w) :
    linkedByte p hi1 lo1 off = w.extractLsb' 0 8 ∧
    linkedByte p hi1 lo1 (off + 1) = w.extractLsb' 8 8 ∧
    linkedByte p hi1 lo1 (off + 2) = w.extractLsb' 16 8 ∧
    linkedByte p hi1 lo1 (off + 3) = w.extractLsb' 24 8 := by
  rw [linkedByte_ne p hi1 lo1 off (by omega), linkedByte_ne p hi1 lo1 (off + 1) (by omega),
    linkedByte_ne p hi1 lo1 (off + 2) (by omega), linkedByte_ne p hi1 lo1 (off + 3) (by omega), ← hw]
  unfold rWord
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : i < 8 := by omega
    simp only [BitVec.getLsbD_extractLsb', getLsbD_bvAppend, Nat.zero_add, h1, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : i < 8 := by omega
    have h2 : ¬(8 + i < 8) := by omega
    have h4 : 8 + i - 8 = i := by omega
    simp only [BitVec.getLsbD_extractLsb', getLsbD_bvAppend, h1, h2, h4, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : i < 8 := by omega
    have h2 : ¬(16 + i < 8) := by omega
    have h3 : ¬(16 + i - 8 < 8) := by omega
    have h5 : 16 + i - 8 - 8 = i := by omega
    simp only [BitVec.getLsbD_extractLsb', getLsbD_bvAppend, h1, h2, h3, h5, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : i < 8 := by omega
    have h2 : ¬(24 + i < 8) := by omega
    have h3 : ¬(24 + i - 8 < 8) := by omega
    have h4 : ¬(24 + i - 8 - 8 < 8) := by omega
    have h6 : 24 + i - 8 - 8 - 8 = i := by omega
    simp only [BitVec.getLsbD_extractLsb', getLsbD_bvAppend, h1, h2, h3, h4, h6, decide_true, Bool.true_and, ↓reduceIte]

private theorem c1_store64Mem_eq_memWrite64 :
    _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem = memWrite64 := rfl

private theorem c3_cpuPut_eq_writeRegCpu :
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut = writeRegCpu := rfl

private theorem c3_memRead64_eq (mem : Lantern.Reference.Memory) (a : Addr) :
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64 mem a = read64Mem mem a := by
  have ha21 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have ha41 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha42 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha61 : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead32,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead16,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead8,
    read64Mem, ha21, ha41, ha42, ha61]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) (j : Nat), j < 64 →
      (BitVec.append (BitVec.append (BitVec.append x7 x6) (BitVec.append x5 x4))
        (BitVec.append (BitVec.append x3 x2) (BitVec.append x1 x0))).getLsbD j =
      ((((((((x7.append x6).append x5).append x4).append x3).append x2).append x1).append x0)).getLsbD j := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 j hj
    simp only [getLsbD_bvAppend]
    have h_cases : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
        (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by omega
    rcases h_cases with hc | hc | hc | hc | hc | hc | hc | hc
    · simp [show j < 8 by omega, show j < 16 by omega, show j < 32 by omega]
    · simp [show ¬(j < 8) by omega, show j < 16 by omega, show j < 32 by omega, show j - 8 < 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 16) by omega, show j < 32 by omega,
        show ¬(j - 8 < 8) by omega, show j - 8 - 8 < 8 by omega, show j - 16 = j - 8 - 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 16) by omega, show j < 32 by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
        show j - 8 - 8 - 8 < 8 by omega, show j - 16 - 8 = j - 8 - 8 - 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show j - 32 < 16 by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show j - 32 < 8 by omega, show j - 8 - 8 - 8 - 8 = j - 32 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show j - 32 < 16 by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 32 < 8) by omega, show j - 32 - 8 < 8 by omega,
        show j - 8 - 8 - 8 - 8 - 8 = j - 32 - 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show ¬(j - 32 < 16) by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show j - 32 - 16 < 8 by omega, show j - 8 - 8 - 8 - 8 - 8 - 8 = j - 32 - 16 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show ¬(j - 32 < 16) by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 32 - 16 < 8) by omega,
        show j - 8 - 8 - 8 - 8 - 8 - 8 - 8 = j - 32 - 16 - 8 by omega]
  exact hb _ _ _ _ _ _ _ _ i hi

set_option maxHeartbeats 1200000 in
private theorem c1_run_enter_c3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset)
    (c1Base c3Base : Addr) (hi3 : BitVec 20) (lo3 : BitVec 12) (raRet : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hCode1 : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
      s.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCode3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      s.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    (hReach3 : (c1Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base)
    (hPc : s.pc = c1Base) (hRa : s.reg 1#5 = raRet)
    (hSpWin1 : RAMWindow (s.reg 2#5 - 16#64) 8) (hSpAlign1 : (s.reg 2#5 - 16#64).toNat % 8 = 0)
    (hSpDisjCode : ∀ addr, Within (s.reg 2#5 - 16#64).toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr) :
    ∃ m5 cs5 evs1,
      (∀ mPost sPost evsPost,
        SailDWalk canRead 2 m5 cs5 mPost sPost evsPost →
        SailDWalk canRead 1 m s mPost sPost (evs1 ++ evsPost)) ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 cs5 ∧
      cs5.pc = c3Base ∧ cs5.reg 1#5 = c1Base + BitVec.ofNat 64 16 ∧
      cs5.reg 2#5 = s.reg 2#5 - 16#64 ∧ cs5.reg 10#5 = s.reg 10#5 + 48#64 ∧
      cs5.reg 11#5 = s.reg 11#5 ∧
      (∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 2#5 → cs5.reg r = s.reg r) ∧
      (∀ q, ¬Within (s.reg 2#5 - 16#64).toNat 8 q → cs5.mem q = s.mem q) ∧
      (∀ i < 22, cs5.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
      (∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
        cs5.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec) ∧
      read64Mem cs5.mem (s.reg 2#5 - 16#64) = raRet ∧
      evs1.length = 5 ∧
      evs1.map Event.pc = [c1Base, c1Base + 2#64, c1Base + 4#64, c1Base + 8#64, c1Base + 12#64] ∧
      evs1.filterMap Event.target = [c3Base] ∧
      (∀ ev ∈ evs1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64) ∧
      ((evs1.flatMap Event.accesses).filter fun da => da.write == false) = [] ∧
      ((evs1.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, s.reg 2#5 - 16#64, 8⟩] := by
  have hc1_sz : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl
  have hc3_sz : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size = 10 := by cases p <;> rfl
  have hSub16 : s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64 = s.reg 2#5 - 16#64 := by
    rw [show (0x30#6 : BitVec 6).signExtend 64 = (-16#64 : BitVec 64) from by decide, ← BitVec.sub_eq_add_neg]
  have hWin1' : RAMWindow c1Base 22 := by simpa [BitVec.add_zero] using hWin1.offset (k := 0) (size := 22) (by omega)
  have hSp1 : ∀ i < 24, (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega),
      Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega)]
  have hSp3 : ∀ i < 12, (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega),
      Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega)]
  have hSpan1 : ∀ off lim, off + lim ≤ 24 → canReadSpan canRead (c1Base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => span_from_base c1Base off 24 lim (by have := hWin1.noWrap; unfold Fits at this; omega) hCR1 hle
  have hCode1_0 : ∀ i < 22, s.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i :=
    fun i hi => hCode1 i (hc1_sz ▸ hi)
  -- Step c1.0: c.addi sp, -16
  obtain ⟨cs1, hcs1_val⟩ : ∃ cs1, cs1 = cpuStep s c1Inst0 := ⟨_, rfl⟩
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m s hBoard hAgree c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 0 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hPc]; simpa [BitVec.add_zero] using hSpan1 0 2 (by decide))
    (fun _ => by rw [hPc]; simpa [BitVec.add_zero] using hSpan1 0 4 (by decide))
    hCode1_0 (by rw [hPc, BitVec.add_zero]) 0x1141#16
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst0 (.Make_instruction_I (.ITYPE ((0x30#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) (dec_c1_0 m hBoard)
    (by dsimp only [executeSupported, executeScalar]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
        ((0x30#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
      dsimp only at he
      rw [show ((0x30#6 : BitVec 6).signExtend 12).signExtend 64 = (0x30#6 : BitVec 6).signExtend 64 from by decide] at he
      exact he)
  have hcs1_def : cs1 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := by
    rw [hcs1_val]; rfl
  have ha1' : StateAgrees canRead m1 cs1 := hcs1_def.symm ▸ ha1
  have hcs1_pc : cs1.pc = c1Base + BitVec.ofNat 64 2 := by
    rw [hcs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hPc]; rfl
  have hcs1_sp : cs1.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; exact hSub16
  have hcs1_ra : cs1.reg 1#5 = raRet := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]; exact hRa
  have hcs1_a0 : cs1.reg 10#5 = s.reg 10#5 := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hcs1_a1 : cs1.reg 11#5 = s.reg 11#5 := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hcs1_oth : ∀ r, r ≠ 2#5 → cs1.reg r = s.reg r := fun r hr => by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hcs1_mem : cs1.mem = s.mem := by rw [hcs1_def]; rfl
  -- Step c1.1: c.sdsp ra, 0(sp)
  obtain ⟨cs2, hcs2_val⟩ : ∃ cs2, cs2 = cpuStep cs1 c1Inst1 := ⟨_, rfl⟩
  have hWinS1 : RAMWindow (cs1.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs1_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpWin1
  have hAlignS1 : (cs1.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs1_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpAlign1
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 cs1 hb1 ha1' c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 2 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs1_pc]; exact hSpan1 2 2 (by decide))
    (fun h => by
      rw [hcs1_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign1 (off := 2) (by have := hWin1.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs1_mem ▸ hCode1_0 i hi) hcs1_pc 0xe006#16
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst1 1#5 2#5 0#12 (dec_c1_1 m1 hb1) (by dsimp only [executeSupported, executeScalar]; rfl) hWinS1 hAlignS1
  have hcs2_def : cs2 = { cpuAdvance cs1 2 with mem := memWrite64 cs1.mem (cs1.reg 2#5) (cs1.reg 1#5) } := by
    rw [hcs2_val]; dsimp only [cpuStep, c1Inst1]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, BitVec.add_zero]
  have ha2' : StateAgrees canRead m2 cs2 := by
    rw [hcs2_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha2
  have hcs2_pc : cs2.pc = c1Base + BitVec.ofNat 64 4 := by
    rw [hcs2_def]; dsimp only [cpuAdvance]; rw [hcs1_pc, BitVec.add_assoc]; rfl
  have hcs2_sp : cs2.reg 2#5 = s.reg 2#5 - 16#64 := by dsimp only [CPU.reg]; rw [hcs2_def]; exact hcs1_sp
  have hcs2_a0 : cs2.reg 10#5 = s.reg 10#5 := by dsimp only [CPU.reg]; rw [hcs2_def]; exact hcs1_a0
  have hcs2_a1 : cs2.reg 11#5 = s.reg 11#5 := by dsimp only [CPU.reg]; rw [hcs2_def]; exact hcs1_a1
  have hcs2_oth : ∀ r, r ≠ 2#5 → cs2.reg r = s.reg r := fun r hr => by
    dsimp only [CPU.reg]; rw [hcs2_def]; exact hcs1_oth r hr
  have hcs2_mem_out : ∀ q, ¬Within (s.reg 2#5 - 16#64).toNat 8 q → cs2.mem q = s.mem q := fun q hq => by
    have hfit : (s.reg 2#5 - 16#64).toNat + 8 ≤ 2 ^ 64 := hSpWin1.noWrap
    have hmw : memWrite64 cs1.mem (cs1.reg 2#5) (cs1.reg 1#5) q = cs1.mem q := by
      rw [hcs1_sp]; exact memWrite64_outside cs1.mem (s.reg 2#5 - 16#64) (cs1.reg 1#5) hfit q hq
    rw [hcs2_def]; dsimp only; rw [hmw, hcs1_mem]
  have hcs2_code1 : ∀ i < 22, cs2.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    rw [hcs2_mem_out _ (fun hw => (hSpDisjCode _ hw).1 (by unfold Within; rw [hSp1 i (by omega)]; omega))]; exact hCode1 i (hc1_sz ▸ hi)
  have hcs2_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      cs2.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec := fun i hi => by
    have hi10 : i < 10 := by rw [hc3_sz] at hi; exact hi
    rw [hcs2_mem_out _ (fun hw => (hSpDisjCode _ hw).2 (by unfold Within; rw [hSp3 i (by omega)]; omega))]; exact hCode3 i hi
  -- Step c1.2: addi a0, a0, 48
  obtain ⟨cs3, hcs3_val⟩ : ∃ cs3, cs3 = cpuStep cs2 c1Inst2 := ⟨_, rfl⟩
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_base_gpr m2 cs2 hb2 ha2' c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 4 (by omega) hWin1' hAlign1 (by decide)
    (fun _ => by rw [hcs2_pc]; exact hSpan1 4 4 (by decide))
    (fun _ => by rw [hcs2_pc]; exact hSpan1 4 2 (by decide))
    (fun _ => by rw [hcs2_pc, BitVec.add_assoc]; exact hSpan1 6 2 (by decide))
    hcs2_code1 hcs2_pc 0x03050513#32 rfl rfl rfl rfl (by decide)
    c1Inst2 (dec_c1_2 m2 hb2) 10#5 (cs2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC m2 (cpuAdvance cs2 4).pc) cs2 (ha2'.regs.next _) 0x030#12 10#5 10#5 .ADDI)
  have hcs3_def : cs3 = cpuPut (cpuAdvance cs2 4) 10#5 (cs2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := by
    rw [hcs3_val]; rfl
  have ha3' : StateAgrees canRead m3 cs3 := hcs3_def.symm ▸ ha3
  have hcs3_pc : cs3.pc = c1Base + BitVec.ofNat 64 8 := by
    rw [hcs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs2_pc, BitVec.add_assoc]; rfl
  have hcs3_sp : cs3.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs2_sp]
  have hcs3_a0 : cs3.reg 10#5 = s.reg 10#5 + 48#64 := by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hcs2_a0,
      show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from rfl]
  have hcs3_a1 : cs3.reg 11#5 = s.reg 11#5 := by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs2_a1]
  have hcs3_oth : ∀ r, r ≠ 10#5 → r ≠ 2#5 → cs3.reg r = s.reg r := fun r hr10 hr2 => by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr10, cpuAdvance_reg, hcs2_oth r hr2]
  have hcs3_mem : cs3.mem = cs2.mem := by rw [hcs3_def]; rfl
  -- Step c1.3: auipc ra, hi3
  obtain ⟨cs4, hcs4_val⟩ : ∃ cs4, cs4 = cpuStep cs3 (iAuipc hi3) := ⟨_, rfl⟩
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_base_auipc m3 cs3 hb3 ha3' c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 8 (by omega) hWin1' hAlign1 (by decide)
    (fun _ => by rw [hcs3_pc]; exact hSpan1 8 4 (by decide))
    (fun _ => by rw [hcs3_pc]; exact hSpan1 8 2 (by decide))
    (fun _ => by rw [hcs3_pc, BitVec.add_assoc]; exact hSpan1 10 2 (by decide))
    (fun i hi => hcs3_mem ▸ hcs2_code1 i hi) hcs3_pc hi3 rfl rfl rfl rfl
  have hcs4_def : cs4 = cpuPut (cpuAdvance cs3 4) 1#5 (cs3.pc + (hi3 +++ 0#12).signExtend 64) := by
    rw [hcs4_val]; rfl
  have ha4' : StateAgrees canRead m4 cs4 := hcs4_def.symm ▸ ha4
  have hcs4_pc : cs4.pc = c1Base + BitVec.ofNat 64 12 := by
    rw [hcs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs3_pc, BitVec.add_assoc]; rfl
  have hcs4_ra : cs4.reg 1#5 = (c1Base + 8#64) + (hi3.signExtend 64 <<< 12) := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hcs3_pc, signExtend_auipc_shift]
  have hcs4_sp : cs4.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs3_sp]
  have hcs4_a0 : cs4.reg 10#5 = s.reg 10#5 + 48#64 := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs3_a0]
  have hcs4_a1 : cs4.reg 11#5 = s.reg 11#5 := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs3_a1]
  have hcs4_oth : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 2#5 → cs4.reg r = s.reg r := fun r hr1 hr10 hr2 => by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, cpuAdvance_reg, hcs3_oth r hr10 hr2]
  have hcs4_mem : cs4.mem = cs2.mem := by rw [hcs4_def]; exact hcs3_mem
  -- Step c1.4: jalr ra, lo3(ra)
  have hTarget3 : cs4.reg 1#5 + lo3.signExtend 64 = c3Base := by rw [hcs4_ra]; exact hReach3
  have hTgt3_2 : (cs4.reg 1#5 + lo3.signExtend 64).toNat % 2 = 0 := by rw [hTarget3]; omega
  obtain ⟨cs5, hcs5_val⟩ : ∃ cs5, cs5 = cpuStep cs4 (iJalr lo3) := ⟨_, rfl⟩
  obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_jalr m4 cs4 hb4 ha4' c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 12 (by omega) hWin1' hAlign1 (by decide)
    (fun _ => by rw [hcs4_pc]; exact hSpan1 12 4 (by decide))
    (fun _ => by rw [hcs4_pc]; exact hSpan1 12 2 (by decide))
    (fun _ => by rw [hcs4_pc, BitVec.add_assoc]; exact hSpan1 14 2 (by decide))
    (fun i hi => hcs4_mem ▸ hcs2_code1 i hi) hcs4_pc lo3 rfl rfl rfl rfl hTgt3_2
  have hcs5_def : cs5 = { cpuPut cs4 1#5 (cpuAdvance cs4 4).pc with
      pc := Sail.BitVec.update (cs4.reg 1#5 + lo3.signExtend 64) 0 0#1 } := by
    rw [hcs5_val]; rfl
  have ha5' : StateAgrees canRead m5 cs5 := by
    have heq : { cpuPut cs4 1#5 (cpuAdvance cs4 4).pc with pc := cs4.reg 1#5 + lo3.signExtend 64 } = cs5 := by
      rw [hcs5_def, sail_update_even _ hTgt3_2]
    exact heq ▸ ha5
  have hcs5_pc : cs5.pc = c3Base := by rw [hcs5_def]; dsimp only; rw [sail_update_even _ hTgt3_2, hTarget3]
  have hcs5_ra : cs5.reg 1#5 = c1Base + BitVec.ofNat 64 16 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    dsimp only [cpuAdvance]; rw [hcs4_pc, BitVec.add_assoc]; rfl
  have hcs5_sp : cs5.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hcs4_sp]
  have hcs5_a0 : cs5.reg 10#5 = s.reg 10#5 + 48#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hcs4_a0]
  have hcs5_a1 : cs5.reg 11#5 = s.reg 11#5 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hcs4_a1]
  have hcs5_oth : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 2#5 → cs5.reg r = s.reg r := fun r hr1 hr10 hr2 => by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, hcs4_oth r hr1 hr10 hr2]
  have hcs5_mem : cs5.mem = cs2.mem := by rw [hcs5_def]; exact hcs4_mem
  have hcs5_ra_mem : read64Mem cs5.mem (s.reg 2#5 - 16#64) = raRet := by
    rw [hcs5_mem, hcs2_def]; dsimp only [cpuAdvance]; rw [hcs1_sp, hcs1_ra, hcs1_mem]
    exact read64Mem_memWrite64_self s.mem (s.reg 2#5 - 16#64) raRet hSpWin1.noWrap
  let evs1 : List Event :=
    [mkEvent s c1Inst0, mkEvent cs1 c1Inst1, mkEvent cs2 c1Inst2, mkEvent cs3 (iAuipc hi3), mkEvent cs4 (iJalr lo3)]
  have hLift : ∀ mPost sPost evsPost,
      SailDWalk canRead 2 m5 cs5 mPost sPost evsPost →
      SailDWalk canRead 1 m s mPost sPost (evs1 ++ evsPost) := fun _ _ _ hPost =>
    SailDWalk.step (by rfl) (by rfl) hm1 hcs1_val ha1' (
      SailDWalk.step (by rfl) (by rfl) hm2 hcs2_val ha2' (
      SailDWalk.step (by rfl) (by rfl) hm3 hcs3_val ha3' (
      SailDWalk.step (by rfl) (by rfl) hm4 hcs4_val ha4' (
      SailDWalk.call (by rfl) hm5 hcs5_val ha5' hPost))))
  have h1_tgt : evs1.filterMap Event.target = [c3Base] := by
    dsimp only [evs1, mkEvent, targetAt, c1Inst0, c1Inst1, c1Inst2, iAuipc, iJalr]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [sail_update_even _ hTgt3_2, hTarget3]
  have h1_sp : ∀ ev ∈ evs1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64 := by
    intro ev hev; simp only [evs1, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hcs1_sp
    · exact Or.inr hcs2_sp
    · exact Or.inr hcs3_sp
    · exact Or.inr hcs4_sp
  have h1_rd : ((evs1.flatMap Event.accesses).filter fun da => da.write == false) = [] := by
    dsimp only [evs1, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      c1Inst0, c1Inst1, c1Inst2, iAuipc, iJalr]; simp
  have h1_wr : ((evs1.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, s.reg 2#5 - 16#64, 8⟩] := by
    dsimp only [evs1, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      c1Inst0, c1Inst1, c1Inst2, iAuipc, iJalr]; simp [hcs1_sp]
  exact ⟨m5, cs5, evs1, hLift, hb5, ha5', hcs5_pc, hcs5_ra, hcs5_sp, hcs5_a0, hcs5_a1, hcs5_oth,
    (fun q hq => hcs5_mem ▸ hcs2_mem_out q hq),
    (fun i hi => hcs5_mem ▸ hcs2_code1 i hi),
    (fun i hi => hcs5_mem ▸ hcs2_code3 i hi),
    hcs5_ra_mem, rfl, by simp only [evs1, List.map_cons, List.map_nil, mkEvent, hPc, hcs1_pc, hcs2_pc, hcs3_pc, hcs4_pc], h1_tgt, h1_sp, h1_rd, h1_wr⟩

set_option maxHeartbeats 1200000 in
private theorem c1_run_c3 {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (cs5 : CPU) (p : Preset)
    (c1Base c3Base sp0 a0_0 outAddr : Addr)
    (hi3 : BitVec 20) (lo3 : BitVec 12)
    (hb5 : ScalarBoard m5) (ha5' : StateAgrees canRead m5 cs5)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hcs2_code1 : ∀ i < 22, cs5.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hcs2_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      cs5.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    (hcs5_pc : cs5.pc = c3Base) (hcs5_ra : cs5.reg 1#5 = c1Base + BitVec.ofNat 64 16)
    (hcs5_sp : cs5.reg 2#5 = sp0 - 16#64) (hcs5_a0 : cs5.reg 10#5 = a0_0 + 48#64)
    (hcs5_a1 : cs5.reg 11#5 = outAddr)
    (hSlotWin : RAMWindow (a0_0 + 48#64) 8) (hSlotAlign : (a0_0 + 48#64).toNat % 8 = 0)
    (hSlotCR : canReadSpan canRead (a0_0 + 48#64) 8 = true)
    (hOutWin : RAMWindow outAddr 8) (hOutAlign : outAddr.toNat % 8 = 0)
    (hOutDisjCode : ∀ addr, Within outAddr.toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr) :
    ∃ m10 cs10 evs2,
      (∀ mPost sPost evsPost,
        SailDWalk canRead 1 m10 cs10 mPost sPost evsPost →
        SailDWalk canRead 2 m5 cs5 mPost sPost (evs2 ++ evsPost)) ∧
      ScalarBoard m10 ∧ StateAgrees canRead m10 cs10 ∧
      cs10.pc = c1Base + BitVec.ofNat 64 16 ∧ cs10.reg 2#5 = sp0 - 16#64 ∧
      cs10.reg 10#5 = 0#64 ∧
      (∀ r, r ≠ 10#5 → r ≠ 12#5 → cs10.reg r = cs5.reg r) ∧
      (∀ q, ¬Within outAddr.toNat 8 q → cs10.mem q = cs5.mem q) ∧
      read64Mem cs10.mem outAddr = read64Mem cs5.mem (a0_0 + 48#64) >>> (if p = .mainnet then 5 else 3) ∧
      (∀ i < 22, cs10.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
      evs2.length = 5 ∧
      evs2.map Event.pc = [c3Base, c3Base + 2#64, c3Base + 4#64, c3Base + 6#64, c3Base + 8#64] ∧
      evs2.filterMap Event.target = [] ∧
      (∀ ev ∈ evs2, ev.sp = sp0 - 16#64) ∧
      ((evs2.flatMap Event.accesses).filter fun da => da.write == false) = [⟨false, a0_0 + 48#64, 8⟩] ∧
      ((evs2.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] := by
  have hc3_sz : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size = 10 := by cases p <;> rfl
  have hSp1 : ∀ i < 24, (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega),
      Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega)]
  have hSp3 : ∀ i < 12, (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega),
      Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega)]
  have hSpan3 : ∀ off lim, off + lim ≤ 12 → canReadSpan canRead (c3Base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => span_from_base c3Base off 12 lim (by have := hWin3.noWrap; unfold Fits at this; omega) hCR3 hle
  -- Step c3.0: c.ld a2, 0(a0)
  obtain ⟨cs6, hcs6_val⟩ : ∃ cs6, cs6 = cpuStep cs5 c3Inst0 := ⟨_, rfl⟩
  have hWinL3 : RAMWindow (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs5_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSlotWin
  have hAlignL3 : (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs5_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSlotAlign
  have hCanL3 : canReadSpan canRead (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hcs5_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSlotCR
  obtain ⟨m6, hm6, hb6, ha6⟩ := step_rvc_load8 m5 cs5 hb5 ha5' c3Base 10
    (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    0 (by omega) (BitVec.add_zero c3Base ▸ hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs5_pc]; simpa [BitVec.add_zero] using hSpan3 0 2 (by decide))
    (fun _ => by rw [hcs5_pc]; simpa [BitVec.add_zero] using hSpan3 0 4 (by decide))
    (fun i hi => hcs2_code3 i (hc3_sz ▸ hi)) (by rw [hcs5_pc, BitVec.add_zero])
    0x6110#16 (by cases p <;> rfl) (by decide)
    c3Inst0 10#5 12#5 0#12 (dec_c3_0 m5 hb5) (by dsimp only [executeSupported, executeScalar, c3Inst0]; rfl)
    hWinL3 hAlignL3 hCanL3
  have hcs6_def : cs6 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst0 cs5 := by
    rw [hcs6_val]; rfl
  have ha6' : StateAgrees canRead m6 cs6 := by
    have heq : cpuPut (cpuAdvance cs5 2) 12#5 (read64Mem cs5.mem (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64)) = cs6 := by
      rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 from rfl,
        show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
        BitVec.add_zero, c3_memRead64_eq]
      simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance]
    exact heq ▸ ha6
  have hcs6_pc : cs6.pc = c3Base + BitVec.ofNat 64 2 := by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]; rw [hcs5_pc]
  have hcs6_a2 : cs6.reg 12#5 = read64Mem cs5.mem (a0_0 + 48#64) := by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 from rfl,
      show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
      show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl, BitVec.add_zero,
      c3_memRead64_eq, c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_self _ (by decide), hcs5_a0]
  have hcs6_oth : ∀ r, r ≠ 12#5 → cs6.reg r = cs5.reg r := fun r hr => by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
      c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ hr]
  have hcs6_ra : cs6.reg 1#5 = c1Base + BitVec.ofNat 64 16 := (hcs6_oth 1#5 (by decide)).trans hcs5_ra
  have hcs6_sp : cs6.reg 2#5 = sp0 - 16#64 := (hcs6_oth 2#5 (by decide)).trans hcs5_sp
  have hcs6_a1 : cs6.reg 11#5 = outAddr := (hcs6_oth 11#5 (by decide)).trans hcs5_a1
  have hcs6_mem : cs6.mem = cs5.mem := by rw [hcs6_def]; rfl
  -- Step c3.1: c.srli a2, 5/3
  obtain ⟨cs7, hcs7_val⟩ : ∃ cs7, cs7 = cpuStep cs6 (c3Inst1 p) := ⟨_, rfl⟩
  let hw_c31 : BitVec 16 := if p = .mainnet then 0x8215#16 else 0x820d#16
  let sh_c31 : BitVec 6 := if p = .mainnet then 5#6 else 3#6
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr m6 cs6 hb6 ha6' c3Base 10
    (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    2 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs6_pc]; exact hSpan3 2 2 (by decide))
    (fun h => by
      rw [hcs6_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign3 (off := 2) (by have := hWin3.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs6_mem ▸ hcs2_code3 i (hc3_sz ▸ hi)) hcs6_pc hw_c31 (by cases p <;> rfl)
    (by cases p <;> decide) (c3Inst1 p)
    (.Make_instruction_S (.SHIFTIOP (sh_c31, .Regidx 12#5, .Regidx 12#5, .SRLI)))
    12#5 (cs6.reg 12#5 >>> sh_c31.toNat)
    (by cases p; exact dec_c3_1_mainnet m6 hb6; exact dec_c3_1_minimal m6 hb6)
    (by cases p <;> dsimp only [executeSupported, executeScalar, c3Inst1, sh_c31] <;> rfl)
    (exec_SHIFTIOP (setNextPC m6 (cpuAdvance cs6 2).pc) cs6 (ha6'.regs.next _) sh_c31 12#5 12#5 .SRLI)
  have hcs7_def : cs7 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (c3Inst1 p) cs6 := by
    rw [hcs7_val]; cases p <;> rfl
  have ha7' : StateAgrees canRead m7 cs7 := by
    have heq : cpuPut (cpuAdvance cs6 2) 12#5 (cs6.reg 12#5 >>> sh_c31.toNat) = cs7 := by
      rw [hcs7_def]
      cases p <;> simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU,
        show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance, sh_c31]
    exact heq ▸ ha7
  have hcs7_pc : cs7.pc = c3Base + BitVec.ofNat 64 4 := by
    rw [hcs7_def]; cases p <;> (dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]; rw [hcs6_pc, BitVec.add_assoc]; rfl)
  have hcs7_a2 : cs7.reg 12#5 = read64Mem cs5.mem (a0_0 + 48#64) >>> (if p = .mainnet then 5 else 3) := by
    rw [hcs7_def]
    cases p <;> ·
      dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_self _ (by decide), hcs6_a2]; rfl
  have hcs7_oth : ∀ r, r ≠ 12#5 → cs7.reg r = cs5.reg r := fun r hr => by
    rw [hcs7_def]
    cases p <;> ·
      dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ hr, hcs6_oth r hr]
  have hcs7_ra : cs7.reg 1#5 = c1Base + BitVec.ofNat 64 16 := (hcs7_oth 1#5 (by decide)).trans hcs5_ra
  have hcs7_sp : cs7.reg 2#5 = sp0 - 16#64 := (hcs7_oth 2#5 (by decide)).trans hcs5_sp
  have hcs7_a1 : cs7.reg 11#5 = outAddr := (hcs7_oth 11#5 (by decide)).trans hcs5_a1
  have hcs7_mem : cs7.mem = cs5.mem := by rw [hcs7_def]; cases p <;> exact hcs6_mem
  -- Step c3.2: c.sd a2, 0(a1)
  obtain ⟨cs8, hcs8_val⟩ : ∃ cs8, cs8 = cpuStep cs7 c3Inst2 := ⟨_, rfl⟩
  have hWinS3 : RAMWindow (cs7.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs7_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hOutWin
  have hAlignS3 : (cs7.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs7_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hOutAlign
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_store8 m7 cs7 hb7 ha7' c3Base 10
    (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    4 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs7_pc]; exact hSpan3 4 2 (by decide))
    (fun _ => by rw [hcs7_pc]; exact hSpan3 4 4 (by decide))
    (fun i hi => hcs7_mem ▸ hcs2_code3 i (hc3_sz ▸ hi)) hcs7_pc 0xe190#16 (by cases p <;> rfl) (by decide)
    c3Inst2 12#5 11#5 0#12 (dec_c3_2 m7 hb7)
    (by dsimp only [executeSupported, executeScalar, c3Inst2]; rfl) hWinS3 hAlignS3
  have hmw_eq : _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 cs7.mem (cs7.reg 11#5) (cs7.reg 12#5) =
      memWrite64 cs7.mem (cs7.reg 11#5) (cs7.reg 12#5) := by
    funext q
    have hfit : (cs7.reg 11#5).toNat + 8 ≤ 2 ^ 64 := by rw [hcs7_a1]; exact hOutWin.noWrap
    have hnat : ∀ k < 8, BitVec.ofNat 64 ((cs7.reg 11#5).toNat + k) = cs7.reg 11#5 + BitVec.ofNat 64 k := fun k hk => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.writeByteList,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.storeBytes,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite8,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
      Nat.add_assoc, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, Nat.add_zero,
      show BitVec.ofNat 64 (cs7.reg 11#5).toNat = cs7.reg 11#5 from by apply BitVec.eq_of_toNat_eq; simp,
      hnat 1 (by omega), hnat 2 (by omega), hnat 3 (by omega), hnat 4 (by omega),
      hnat 5 (by omega), hnat 6 (by omega), hnat 7 (by omega), memWrite64_eq_c1,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem]
  have hcs8_def : cs8 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst2 cs7 := by
    rw [hcs8_val]; rfl
  have ha8' : StateAgrees canRead m8 cs8 := by
    have heq : { cpuAdvance cs7 2 with mem := memWrite64 cs7.mem (cs7.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (cs7.reg 12#5) } = cs8 := by
      rw [hcs8_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst2]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
        show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
        BitVec.add_zero, hmw_eq]; rfl
    exact heq ▸ ha8
  have hcs8_pc : cs8.pc = c3Base + BitVec.ofNat 64 6 := by
    rw [hcs8_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst2]; rw [hcs7_pc, BitVec.add_assoc]; rfl
  have hcs8_oth : ∀ r, r ≠ 12#5 → cs8.reg r = cs5.reg r := fun r hr => by
    dsimp only [CPU.reg]; rw [hcs8_def]; exact hcs7_oth r hr
  have hcs8_ra : cs8.reg 1#5 = c1Base + BitVec.ofNat 64 16 := (hcs8_oth 1#5 (by decide)).trans hcs5_ra
  have hcs8_sp : cs8.reg 2#5 = sp0 - 16#64 := (hcs8_oth 2#5 (by decide)).trans hcs5_sp
  have hcs8_mem_eq : cs8.mem = memWrite64 cs5.mem outAddr (read64Mem cs5.mem (a0_0 + 48#64) >>> (if p = .mainnet then 5 else 3)) := by
    rw [hcs8_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst2]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
      show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
      show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl, BitVec.add_zero,
      hmw_eq, hcs7_a1, hcs7_a2, hcs7_mem]
  have hcs8_mem_out : ∀ q, ¬Within outAddr.toNat 8 q → cs8.mem q = cs5.mem q := fun q hq => by
    rw [hcs8_mem_eq]; exact memWrite64_outside _ _ _ hOutWin.noWrap q hq
  have hcs8_code1 : ∀ i < 22, cs8.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    rw [hcs8_mem_out _ (fun hw => (hOutDisjCode _ hw).1 (by unfold Within; rw [hSp1 i (by omega)]; omega))]; exact hcs2_code1 i hi
  have hcs8_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      cs8.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec := fun i hi => by
    have hi10 : i < 10 := by rw [hc3_sz] at hi; exact hi
    rw [hcs8_mem_out _ (fun hw => (hOutDisjCode _ hw).2 (by unfold Within; rw [hSp3 i (by omega)]; omega))]; exact hcs2_code3 i hi
  -- Step c3.3: c.li a0, 0
  obtain ⟨cs9, hcs9_val⟩ : ∃ cs9, cs9 = cpuStep cs8 c3Inst3 := ⟨_, rfl⟩
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_rvc_gpr m8 cs8 hb8 ha8' c3Base 10
    (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    6 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs8_pc]; exact hSpan3 6 2 (by decide))
    (fun h => by
      rw [hcs8_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign3 (off := 6) (by have := hWin3.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs8_code3 i (hc3_sz ▸ hi)) hcs8_pc 0x4501#16 (by cases p <;> rfl) (by decide)
    c3Inst3 (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
    10#5 0#64 (dec_c3_3 m8 hb8) (by dsimp only [executeSupported, executeScalar, c3Inst3]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m8 (cpuAdvance cs8 2).pc) cs8 (ha8'.regs.next _) 0#12 0#5 10#5 .ADDI
      dsimp only at he; rw [show cs8.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he
      simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using he)
  have hcs9_def : cs9 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst3 cs8 := by
    rw [hcs9_val]; rfl
  have ha9' : StateAgrees canRead m9 cs9 := by
    have heq : cpuPut (cpuAdvance cs8 2) 10#5 0#64 = cs9 := by
      rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]
      simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance,
        show (0#6 : BitVec 6).signExtend 64 = 0#64 from rfl]
    exact heq ▸ ha9
  have hcs9_pc : cs9.pc = c3Base + BitVec.ofNat 64 8 := by
    rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]; rw [hcs8_pc, BitVec.add_assoc]; rfl
  have hcs9_a0 : cs9.reg 10#5 = 0#64 := by
    dsimp only [CPU.reg]; rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]
    simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut,
      show (0#6 : BitVec 6).signExtend 64 = 0#64 from rfl]
  have hcs9_oth : ∀ r, r ≠ 10#5 → r ≠ 12#5 → cs9.reg r = cs5.reg r := fun r hr10 hr12 => by
    rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]
    rw [c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ hr10, hcs8_oth r hr12]
  have hcs9_ra : cs9.reg 1#5 = c1Base + BitVec.ofNat 64 16 := (hcs9_oth 1#5 (by decide) (by decide)).trans hcs5_ra
  have hcs9_sp : cs9.reg 2#5 = sp0 - 16#64 := (hcs9_oth 2#5 (by decide) (by decide)).trans hcs5_sp
  have hcs9_mem : cs9.mem = cs8.mem := by rw [hcs9_def]; rfl
  -- Step c3.4: c.jr ra
  have hc3_ret2 : (cs9.reg 1#5).toNat % 2 = 0 := by
    rw [hcs9_ra]; exact mod2_of_mod4_even hAlign1 (by have := hWin1.noWrap; unfold Fits at this; omega) (by decide)
  obtain ⟨cs10, hcs10_val⟩ : ∃ cs10, cs10 = cpuStep cs9 iRet := ⟨_, rfl⟩
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_rvc_jr_win4 m9 cs9 hb9 ha9' c3Base 10
    (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    8 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs9_pc]; exact hSpan3 8 2 (by decide))
    (fun _ => by rw [hcs9_pc]; exact hSpan3 8 4 (by decide))
    (fun i hi => hcs9_mem ▸ hcs8_code3 i (hc3_sz ▸ hi)) hcs9_pc (by cases p <;> rfl) hc3_ret2
    (fun _ => by rw [hcs9_pc]; exact hWin3.offset (by omega))
  have hcs10_def : cs10 = { cs9 with pc := cs9.reg 1#5 } := by
    rw [hcs10_val]; exact cpuStep_ret_even cs9 hc3_ret2
  have ha10' : StateAgrees canRead m10 cs10 := hcs10_def.symm ▸ ha10
  have hcs10_pc : cs10.pc = c1Base + BitVec.ofNat 64 16 := by rw [hcs10_def]; exact hcs9_ra
  have hcs10_sp : cs10.reg 2#5 = sp0 - 16#64 := by dsimp only [CPU.reg]; rw [hcs10_def]; exact hcs9_sp
  have hcs10_a0 : cs10.reg 10#5 = 0#64 := by dsimp only [CPU.reg]; rw [hcs10_def]; exact hcs9_a0
  have hcs10_oth : ∀ r, r ≠ 10#5 → r ≠ 12#5 → cs10.reg r = cs5.reg r := fun r hr10 hr12 => by
    dsimp only [CPU.reg]; rw [hcs10_def]; exact hcs9_oth r hr10 hr12
  have hcs10_mem : cs10.mem = cs8.mem := by rw [hcs10_def]; exact hcs9_mem
  have hcs10_out : read64Mem cs10.mem outAddr = read64Mem cs5.mem (a0_0 + 48#64) >>> (if p = .mainnet then 5 else 3) := by
    rw [hcs10_mem, hcs8_mem_eq]; exact read64Mem_memWrite64_self _ _ _ hOutWin.noWrap
  let evs2 : List Event :=
    [mkEvent cs5 c3Inst0, mkEvent cs6 (c3Inst1 p), mkEvent cs7 c3Inst2, mkEvent cs8 c3Inst3, mkEvent cs9 iRet]
  have hLift : ∀ mPost sPost evsPost,
      SailDWalk canRead 1 m10 cs10 mPost sPost evsPost →
      SailDWalk canRead 2 m5 cs5 mPost sPost (evs2 ++ evsPost) := fun _ _ _ hPost =>
    SailDWalk.step (by rfl) (by rfl) hm6 hcs6_val ha6' (
      SailDWalk.step (by cases p <;> rfl) (by cases p <;> rfl) hm7 hcs7_val ha7' (
      SailDWalk.step (by rfl) (by rfl) hm8 hcs8_val ha8' (
      SailDWalk.step (by rfl) (by rfl) hm9 hcs9_val ha9' (
      SailDWalk.ret (by rfl) hm10 hcs10_val ha10' hPost))))
  have h2_tgt : evs2.filterMap Event.target = [] := by
    dsimp only [evs2, mkEvent, targetAt, c3Inst0, c3Inst1, c3Inst2, c3Inst3, iRet]; cases p <;> simp
  have h2_sp : ∀ ev ∈ evs2, ev.sp = sp0 - 16#64 := by
    intro ev hev; simp only [evs2, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact hcs5_sp
    · exact hcs6_sp
    · exact hcs7_sp
    · exact hcs8_sp
    · exact hcs9_sp
  have h2_rd : ((evs2.flatMap Event.accesses).filter fun da => da.write == false) = [⟨false, a0_0 + 48#64, 8⟩] := by
    dsimp only [evs2, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      c3Inst0, c3Inst1, c3Inst2, c3Inst3, iRet]
    cases p <;> simp [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 from rfl,
      show zero_extend (m := 64) 0#8 = 0#64 from rfl, BitVec.add_zero, hcs5_a0]
  have h2_wr : ((evs2.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] := by
    dsimp only [evs2, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      c3Inst0, c3Inst1, c3Inst2, c3Inst3, iRet]
    cases p <;> simp [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
      show zero_extend (m := 64) 0#8 = 0#64 from rfl, BitVec.add_zero, hcs7_a1]
  exact ⟨m10, cs10, evs2, hLift, hb10, ha10', hcs10_pc, hcs10_sp, hcs10_a0, hcs10_oth,
    (fun q hq => hcs10_mem ▸ hcs8_mem_out q hq), hcs10_out,
    (fun i hi => hcs10_mem ▸ hcs8_code1 i hi), rfl, by simp only [evs2, List.map_cons, List.map_nil, mkEvent, hcs5_pc, hcs6_pc, hcs7_pc, hcs8_pc, hcs9_pc], h2_tgt, h2_sp, h2_rd, h2_wr⟩

set_option maxHeartbeats 1200000 in
private theorem c1_run {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset)
    (c1Base c3Base : Addr) (hi3 : BitVec 20) (lo3 : BitVec 12) (raRet : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hCode1 : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
      s.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hCode3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      s.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    (hReach3 : (c1Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base)
    (hPc : s.pc = c1Base) (hRa : s.reg 1#5 = raRet) (hRa2 : raRet.toNat % 2 = 0)
    (hSpWin1 : RAMWindow (s.reg 2#5 - 16#64) 8) (hSpAlign1 : (s.reg 2#5 - 16#64).toNat % 8 = 0)
    (hSpCR1 : canReadSpan canRead (s.reg 2#5 - 16#64) 8 = true)
    (hSpDisjCode : ∀ addr, Within (s.reg 2#5 - 16#64).toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr)
    (hSlotWin : RAMWindow (s.reg 10#5 + 48#64) 8) (hSlotAlign : (s.reg 10#5 + 48#64).toNat % 8 = 0)
    (hSlotCR : canReadSpan canRead (s.reg 10#5 + 48#64) 8 = true)
    (hSlotDisjSp : ∀ addr, Within (s.reg 10#5 + 48#64).toNat 8 addr → ¬Within (s.reg 2#5 - 16#64).toNat 8 addr)
    (hOutWin : RAMWindow (s.reg 11#5) 8) (hOutAlign : (s.reg 11#5).toNat % 8 = 0)
    (hOutDisjCode : ∀ addr, Within (s.reg 11#5).toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr)
    (hOutDisjSp : ∀ addr, Within (s.reg 11#5).toNat 8 addr → ¬Within (s.reg 2#5 - 16#64).toNat 8 addr) :
    ∃ fc1Sail fc1Cpu evsC1,
      (∀ mPost sPost evsPost,
        SailDWalk canRead 0 fc1Sail fc1Cpu mPost sPost evsPost →
        SailDWalk canRead 1 m s mPost sPost (evsC1 ++ evsPost)) ∧
      ScalarBoard fc1Sail ∧ StateAgrees canRead fc1Sail fc1Cpu ∧
      fc1Cpu.pc = raRet ∧ fc1Cpu.reg 2#5 = s.reg 2#5 ∧ fc1Cpu.reg 10#5 = 0#64 ∧
      (∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 12#5 → fc1Cpu.reg r = s.reg r) ∧
      (∀ q, ¬Within (s.reg 11#5).toNat 8 q → ¬Within (s.reg 2#5 - 16#64).toNat 8 q → fc1Cpu.mem q = s.mem q) ∧
      read64Mem fc1Cpu.mem (s.reg 11#5) = read64Mem s.mem (s.reg 10#5 + 48#64) >>> (if p = .mainnet then 5 else 3) ∧
      evsC1.length = 13 ∧
      evsC1.map Event.pc = [c1Base, c1Base + 2#64, c1Base + 4#64, c1Base + 8#64, c1Base + 12#64] ++ ([c3Base, c3Base + 2#64, c3Base + 4#64, c3Base + 6#64, c3Base + 8#64] ++ [c1Base + 16#64, c1Base + 18#64, c1Base + 20#64]) ∧
      evsC1.filterMap Event.target = [c3Base] ∧
      (∀ ev ∈ evsC1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64) ∧
      ((evsC1.flatMap Event.accesses).filter fun da => da.write == false) =
        [⟨false, s.reg 10#5 + 48#64, 8⟩, ⟨false, s.reg 2#5 - 16#64, 8⟩] ∧
      ((evsC1.flatMap Event.accesses).filter fun da => da.write == true) =
        [⟨true, s.reg 2#5 - 16#64, 8⟩, ⟨true, s.reg 11#5, 8⟩] := by
  have hAdd16 : (s.reg 2#5 - 16#64) + (0x10#6 : BitVec 6).signExtend 64 = s.reg 2#5 := by
    rw [show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from by decide]; exact BitVec.sub_add_cancel _ _
  have hWin1' : RAMWindow c1Base 22 := by simpa [BitVec.add_zero] using hWin1.offset (k := 0) (size := 22) (by omega)
  have hSpan1 : ∀ off lim, off + lim ≤ 24 → canReadSpan canRead (c1Base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => span_from_base c1Base off 24 lim (by have := hWin1.noWrap; unfold Fits at this; omega) hCR1 hle
  obtain ⟨m5, cs5, evs1, hLift1, hb5, ha5', hcs5_pc, hcs5_ra, hcs5_sp, hcs5_a0, hcs5_a1, hcs5_oth,
      hcs5_mem_out, hcs5_code1, hcs5_code3, hcs5_ra_mem, h1_len, h1pcs, h1_tgt, h1_sp, h1_rd, h1_wr⟩ :=
    c1_run_enter_c3 m s p c1Base c3Base hi3 lo3 raRet hBoard hAgree hWin1 hAlign1 hCR1 hCode1 hWin3 hAlign3 hCode3 hReach3
      hPc hRa hSpWin1 hSpAlign1 hSpDisjCode
  obtain ⟨m10, cs10, evs2, hLift2, hb10, ha10, hcs10_pc, hcs10_sp, hcs10_a0, hcs10_oth,
      hcs10_mem_out, hcs10_out, hcs8_code1, h2_len, h2pcs, h2_tgt, h2_sp, h2_rd, h2_wr⟩ :=
    c1_run_c3 m5 cs5 p c1Base c3Base (s.reg 2#5) (s.reg 10#5) (s.reg 11#5) hi3 lo3 hb5 ha5' hWin1 hAlign1
      hWin3 hAlign3 hCR3 hcs5_code1 hcs5_code3 hcs5_pc hcs5_ra hcs5_sp hcs5_a0 hcs5_a1
      hSlotWin hSlotAlign hSlotCR hOutWin hOutAlign hOutDisjCode
  -- Step c1.5: c.ldsp ra, 0(sp)
  obtain ⟨cs11, hcs11_val⟩ : ∃ cs11, cs11 = cpuStep cs10 c1Inst5 := ⟨_, rfl⟩
  have hWinL1 : RAMWindow (cs10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpWin1
  have hAlignL1 : (cs10.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpAlign1
  have hCanL1 : canReadSpan canRead (cs10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hcs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpCR1
  obtain ⟨m11, hm11, hb11, ha11⟩ := step_rvc_load8 m10 cs10 hb10 ha10 c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 16 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs10_pc]; exact hSpan1 16 2 (by decide))
    (fun _ => by rw [hcs10_pc]; exact hSpan1 16 4 (by decide))
    hcs8_code1 hcs10_pc 0x6082#16 (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst5 2#5 1#5 0#12 (dec_c1_5 m10 hb10) (by dsimp only [executeSupported, executeScalar]; rfl)
    hWinL1 hAlignL1 hCanL1
  have hcs11_def : cs11 = cpuPut (cpuAdvance cs10 2) 1#5 (read64Mem cs10.mem (cs10.reg 2#5)) := by
    rw [hcs11_val]; dsimp only [cpuStep, c1Inst5]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, BitVec.add_zero]
  have ha11' : StateAgrees canRead m11 cs11 := by
    rw [hcs11_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha11
  have hcs11_pc : cs11.pc = c1Base + BitVec.ofNat 64 18 := by
    rw [hcs11_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs10_pc, BitVec.add_assoc]; rfl
  have hcs11_sp : cs11.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs10_sp]
  have hcs11_ra : cs11.reg 1#5 = raRet := by
    rw [hcs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    have hsp_eq : ∀ q, Within (s.reg 2#5 - 16#64).toNat 8 q → cs10.mem q = cs5.mem q :=
      fun q hq => hcs10_mem_out q (fun hw => hOutDisjSp q hw hq)
    have hr64 : read64Mem cs10.mem (s.reg 2#5 - 16#64) = read64Mem cs5.mem (s.reg 2#5 - 16#64) :=
      read64Mem_eq_of_mem_agree cs10.mem cs5.mem (s.reg 2#5 - 16#64) hSpWin1.noWrap hsp_eq
    rw [hcs10_sp, hr64]; exact hcs5_ra_mem
  have hcs11_a0 : cs11.reg 10#5 = 0#64 := by
    rw [hcs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs10_a0]
  have hcs11_oth : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 12#5 → r ≠ 2#5 → cs11.reg r = s.reg r := fun r hr1 hr10 hr12 hr2 => by
    rw [hcs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, cpuAdvance_reg, hcs10_oth r hr10 hr12, hcs5_oth r hr1 hr10 hr2]
  have hcs11_mem : cs11.mem = cs10.mem := by rw [hcs11_def]; rfl
  -- Step c1.6: c.addi sp, 16
  obtain ⟨cs12, hcs12_val⟩ : ∃ cs12, cs12 = cpuStep cs11 c1Inst6 := ⟨_, rfl⟩
  obtain ⟨m12, hm12, hb12, ha12⟩ := step_rvc_gpr m11 cs11 hb11 ha11' c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 18 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs11_pc]; exact hSpan1 18 2 (by decide))
    (fun h => by
      rw [hcs11_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign1 (off := 18) (by have := hWin1.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs11_mem ▸ hcs8_code1 i hi) hcs11_pc 0x0141#16
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst6 (.Make_instruction_I (.ITYPE ((0x10#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (cs11.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) (dec_c1_6 m11 hb11)
    (by dsimp only [executeSupported, executeScalar]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m11 (cpuAdvance cs11 2).pc) cs11 (ha11'.regs.next _)
        ((0x10#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
      dsimp only at he
      rw [show ((0x10#6 : BitVec 6).signExtend 12).signExtend 64 = (0x10#6 : BitVec 6).signExtend 64 from by decide] at he
      exact he)
  have hcs12_def : cs12 = cpuPut (cpuAdvance cs11 2) 2#5 (cs11.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := by
    rw [hcs12_val]; rfl
  have ha12' : StateAgrees canRead m12 cs12 := hcs12_def.symm ▸ ha12
  have hcs12_pc : cs12.pc = c1Base + BitVec.ofNat 64 20 := by
    rw [hcs12_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs11_pc, BitVec.add_assoc]; rfl
  have hcs12_sp : cs12.reg 2#5 = s.reg 2#5 := by
    rw [hcs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hcs11_sp, hAdd16]
  have hcs12_ra : cs12.reg 1#5 = raRet := by
    rw [hcs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs11_ra]
  have hcs12_a0 : cs12.reg 10#5 = 0#64 := by
    rw [hcs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs11_a0]
  have hcs12_oth : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 12#5 → cs12.reg r = s.reg r := fun r hr1 hr10 hr12 => by
    by_cases hr2 : r = 2#5
    · subst hr2; exact hcs12_sp
    · rw [hcs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr2, cpuAdvance_reg]; exact hcs11_oth r hr1 hr10 hr12 hr2
  have hcs12_mem : cs12.mem = cs10.mem := by rw [hcs12_def]; exact hcs11_mem
  -- Step c1.7: c.jr ra
  obtain ⟨cs13, hcs13_val⟩ : ∃ cs13, cs13 = cpuStep cs12 iRet := ⟨_, rfl⟩
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_rvc_jr_win4 m12 cs12 hb12 ha12' c1Base 22
    (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3) 20 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs12_pc]; exact hSpan1 20 2 (by decide))
    (fun _ => by rw [hcs12_pc]; exact hSpan1 20 4 (by decide))
    (fun i hi => hcs12_mem ▸ hcs8_code1 i hi) hcs12_pc
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (hcs12_ra ▸ hRa2)
    (fun _ => by rw [hcs12_pc]; exact hWin1.offset (by omega))
  have hcs13_def : cs13 = { cs12 with pc := cs12.reg 1#5 } := by
    rw [hcs13_val]; exact cpuStep_ret_even cs12 (hcs12_ra ▸ hRa2)
  have ha13' : StateAgrees canRead m13 cs13 := hcs13_def.symm ▸ ha13
  have hcs13_pc : cs13.pc = raRet := by rw [hcs13_def]; exact hcs12_ra
  have hcs13_sp : cs13.reg 2#5 = s.reg 2#5 := by dsimp only [CPU.reg]; rw [hcs13_def]; exact hcs12_sp
  have hcs13_a0 : cs13.reg 10#5 = 0#64 := by dsimp only [CPU.reg]; rw [hcs13_def]; exact hcs12_a0
  have hcs13_oth : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 12#5 → cs13.reg r = s.reg r := fun r hr1 hr10 hr12 => by
    dsimp only [CPU.reg]; rw [hcs13_def]; exact hcs12_oth r hr1 hr10 hr12
  have hcs13_mem : cs13.mem = cs10.mem := by rw [hcs13_def]; exact hcs12_mem
  have hcs13_mem_out : ∀ q, ¬Within (s.reg 11#5).toNat 8 q → ¬Within (s.reg 2#5 - 16#64).toNat 8 q → cs13.mem q = s.mem q :=
    fun q hq1 hq2 => by rw [hcs13_mem, hcs10_mem_out q hq1, hcs5_mem_out q hq2]
  have hcs13_out : read64Mem cs13.mem (s.reg 11#5) = read64Mem s.mem (s.reg 10#5 + 48#64) >>> (if p = .mainnet then 5 else 3) := by
    rw [hcs13_mem, hcs10_out]
    have hslot_eq : read64Mem cs5.mem (s.reg 10#5 + 48#64) = read64Mem s.mem (s.reg 10#5 + 48#64) :=
      read64Mem_eq_of_mem_agree cs5.mem s.mem (s.reg 10#5 + 48#64) hSlotWin.noWrap
        (fun q hq => hcs5_mem_out q (hSlotDisjSp q hq))
    rw [hslot_eq]
  let evs3 : List Event := [mkEvent cs10 c1Inst5, mkEvent cs11 c1Inst6, mkEvent cs12 iRet]
  let evsC1 : List Event := evs1 ++ (evs2 ++ evs3)
  have hLift : ∀ mPost sPost evsPost,
      SailDWalk canRead 0 m13 cs13 mPost sPost evsPost →
      SailDWalk canRead 1 m s mPost sPost (evsC1 ++ evsPost) := fun mPost sPost evsPost hPost => by
    dsimp only [evsC1]
    rw [List.append_assoc, List.append_assoc]
    exact hLift1 mPost sPost _ (hLift2 mPost sPost _ (
      SailDWalk.step (by rfl) (by rfl) hm11 hcs11_val ha11' (
        SailDWalk.step (by rfl) (by rfl) hm12 hcs12_val ha12' (
        SailDWalk.ret (by rfl) hm13 hcs13_val ha13' hPost))))
  have hC1_len : evsC1.length = 13 := by dsimp only [evsC1, evs3]; simp [h1_len, h2_len]
  have hC1_tgt : evsC1.filterMap Event.target = [c3Base] := by
    have h3_tgt : evs3.filterMap Event.target = [] := by
      dsimp only [evs3, mkEvent, targetAt, c1Inst5, c1Inst6, iRet]; simp
    dsimp only [evsC1]; simp only [List.filterMap_append, h1_tgt, h2_tgt, h3_tgt, List.append_nil]
  have hC1_sp : ∀ ev ∈ evsC1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64 := by
    intro ev hev; simp only [evsC1, List.mem_append] at hev
    rcases hev with h1 | h2 | h3
    · exact h1_sp ev h1
    · exact Or.inr (h2_sp ev h2)
    · simp only [evs3, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inr hcs10_sp
      · exact Or.inr hcs11_sp
      · exact Or.inl hcs12_sp
  have hC1_rd : ((evsC1.flatMap Event.accesses).filter fun da => da.write == false) =
      [⟨false, s.reg 10#5 + 48#64, 8⟩, ⟨false, s.reg 2#5 - 16#64, 8⟩] := by
    have h3_rd : ((evs3.flatMap Event.accesses).filter fun da => da.write == false) = [⟨false, s.reg 2#5 - 16#64, 8⟩] := by
      dsimp only [evs3, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        c1Inst5, c1Inst6, iRet]
      simp [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, BitVec.add_zero, hcs10_sp]
    dsimp only [evsC1]; simp only [List.flatMap_append, List.filter_append, h1_rd, h2_rd, h3_rd, List.nil_append]; rfl
  have hC1_wr : ((evsC1.flatMap Event.accesses).filter fun da => da.write == true) =
      [⟨true, s.reg 2#5 - 16#64, 8⟩, ⟨true, s.reg 11#5, 8⟩] := by
    have h3_wr : ((evs3.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
      dsimp only [evs3, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        c1Inst5, c1Inst6, iRet]; simp
    dsimp only [evsC1]; simp only [List.flatMap_append, List.filter_append, h1_wr, h2_wr, h3_wr, List.append_nil]; rfl
  exact ⟨m13, cs13, evsC1, hLift, hb13, ha13', hcs13_pc, hcs13_sp, hcs13_a0, hcs13_oth,
    hcs13_mem_out, hcs13_out, hC1_len, by simp only [evsC1, evs3, List.map_append, List.map_cons, List.map_nil, mkEvent, h1pcs, h2pcs, hcs10_pc, hcs11_pc, hcs12_pc], hC1_tgt, hC1_sp, hC1_rd, hC1_wr⟩

/-! ## Shared Epilogue (`okEpiOff` / `errOff`) & Tail (`tailOff`) -/

private theorem step_ldsp {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (u6 : BitVec 6) (rd : Reg) (_hrd0 : rd ≠ 0#5)
    (hdec : (ext_decode_compressed hw16).run m = .ok (iLdsp u6 rd) m)
    (himm : (BitVec.ofNat 12 (8 * u6.toNat)).signExtend 64 = BitVec.ofNat 64 (8 * u6.toNat))
    (hexp : (executeSupported (iLdsp u6 rd)).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (BitVec.ofNat 12 (8 * u6.toNat), .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinL : RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * u6.toNat)) 8)
    (hAlignL : (s.reg 2#5 + BitVec.ofNat 64 (8 * u6.toNat)).toNat % 8 = 0)
    (hCanL : canReadSpan canRead (s.reg 2#5 + BitVec.ofNat 64 (8 * u6.toNat)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLdsp u6 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iLdsp u6 rd)) := by
  have hWinL' : RAMWindow (s.reg 2#5 + (BitVec.ofNat 12 (8 * u6.toNat)).signExtend 64) 8 := by rwa [himm]
  have hAlignL' : (s.reg 2#5 + (BitVec.ofNat 12 (8 * u6.toNat)).signExtend 64).toNat % 8 = 0 := by rwa [himm]
  have hCanL' : canReadSpan canRead (s.reg 2#5 + (BitVec.ofNat 12 (8 * u6.toNat)).signExtend 64) 8 = true := by rwa [himm]
  obtain ⟨m', hstep, hb', hag'⟩ := step_rvc_load8 m s hBoard hAgree base textLen byteAt off (by omega) hWin hBase4 ho2
    hSpan2 hSpan4 hCode hPc hw16 hbytes hrvc (iLdsp u6 rd) 2#5 rd (BitVec.ofNat 12 (8 * u6.toNat))
    hdec hexp hWinL' hAlignL' hCanL'
  have heq : cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (BitVec.ofNat 12 (8 * u6.toNat)).signExtend 64)) =
      cpuStep s (iLdsp u6 rd) := by
    rw [himm]; rfl
  exact ⟨m', hstep, hb', heq ▸ hag'⟩

private def epilogueReads (sp1 : Addr) : List DataAccess :=
  [⟨false, sp1 + 16#64, 8⟩, ⟨false, sp1 + 24#64, 8⟩, ⟨false, sp1 + 32#64, 8⟩,
   ⟨false, sp1 + 40#64, 8⟩, ⟨false, sp1 + 48#64, 8⟩, ⟨false, sp1 + 56#64, 8⟩,
   ⟨false, sp1 + 64#64, 8⟩, ⟨false, sp1 + 72#64, 8⟩, ⟨false, sp1 + 80#64, 8⟩,
   ⟨false, sp1 + 88#64, 8⟩, ⟨false, sp1 + 96#64, 8⟩]

set_option maxHeartbeats 1200000 in
private theorem eval_epilogue {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset) (kind : Exit)
    (base raRet spOrig : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin : RAMWindow base (fetchTextBytes p)) (hAlign : base.toNat % 4 = 0)
    (hCR : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hCode : ∀ i < presetTextBytes p, s.mem (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i)
    (hPc : s.pc = base + BitVec.ofNat 64 (epilogueOff p kind))
    (hSp : s.reg 2#5 = spOrig - 112#64)
    (hSpWin : ∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * k)) 8)
    (hSpAlign : ∀ k, 2 ≤ k → k ≤ 12 → (s.reg 2#5 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hSpCR : ∀ k, 2 ≤ k → k ≤ 12 → canReadSpan canRead (s.reg 2#5 + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hRaSlot : read64Mem s.mem (s.reg 2#5 + 16#64) = raRet) (hRa2 : raRet.toNat % 2 = 0) :
    ∃ mF sF evs,
      SailDWalk canRead 0 m s mF sF evs ∧
      ScalarBoard mF ∧
      evs.length = 14 ∧
      evs.map Event.pc = [base + BitVec.ofNat 64 (epilogueOff p kind), base + BitVec.ofNat 64 (epilogueOff p kind + 2), base + BitVec.ofNat 64 (epilogueOff p kind + 4), base + BitVec.ofNat 64 (epilogueOff p kind + 6), base + BitVec.ofNat 64 (epilogueOff p kind + 8), base + BitVec.ofNat 64 (epilogueOff p kind + 10), base + BitVec.ofNat 64 (epilogueOff p kind + 12), base + BitVec.ofNat 64 (epilogueOff p kind + 14), base + BitVec.ofNat 64 (epilogueOff p kind + 16), base + BitVec.ofNat 64 (epilogueOff p kind + 18), base + BitVec.ofNat 64 (epilogueOff p kind + 20), base + BitVec.ofNat 64 (epilogueOff p kind + 22), base + BitVec.ofNat 64 (epilogueOff p kind + 24), base + BitVec.ofNat 64 (epilogueOff p kind + 26)] ∧
      evs.filterMap Event.target = [] ∧
      (∀ ev ∈ evs, ev.sp = spOrig - 112#64 ∨ ev.sp = spOrig) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == false) = epilogueReads (spOrig - 112#64) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == true) = [] ∧
      sF.pc = raRet ∧ sF.reg 2#5 = spOrig ∧
      sF.reg 10#5 = ((exitImm kind).signExtend 64) ∧
      sF.mem = s.mem ∧
      (∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26],
        sF.reg (BitVec.ofNat 5 r) = read64Mem s.mem (spOrig - 112#64 + BitVec.ofNat 64 (8 * (if r = 9 then 3 else r - 14)))) ∧
      (∀ r ∈ [3, 4, 8, 27], sF.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)) := by
  let epOff := epilogueOff p kind
  have hep_ge : 0x28 ≤ epOff := by cases kind <;> cases p <;> simp [epOff, epilogueOff, okEpiOff, errOff, overflowOff, tailOff, postOff]
  have hep_lt : epOff + 0x1c ≤ presetTextBytes p := by
    cases kind <;> cases p <;> simp [epOff, epilogueOff, okEpiOff, errOff, overflowOff, tailOff, postOff, presetTextBytes]
  have hep2 : epOff % 2 = 0 := by cases kind <;> cases p <;> simp [epOff, epilogueOff, okEpiOff, errOff, overflowOff, tailOff, postOff]
  have hFetch_eq : fetchTextBytes p = presetTextBytes p + 2 := rfl
  have hWinText : RAMWindow base (presetTextBytes p) := by
    simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes p) (by omega)
  have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes p → canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
      have := hWin.noWrap; unfold Fits at this
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hL : ∀ off, 0x28 ≤ off →
      (linkedByte p hi1 lo1 (off + 1)).append (linkedByte p hi1 lo1 off) = rHalf p off := fun off h1 =>
    lHalf_eq_rHalf p hi1 lo1 off (.inr h1)
  have hAdd112 : (spOrig - 112#64) + ((0x07#6 : BitVec 6) +++ 0#4).signExtend 64 = spOrig := by
    rw [show ((0x07#6 : BitVec 6) +++ 0#4).signExtend 64 = 112#64 from by decide]; exact BitVec.sub_add_cancel _ _
  -- Step 0: c.li a0, 0/1
  let i0 := iCli (exitImm kind) 10#5
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s i0 := ⟨_, rfl⟩
  let imm0 : BitVec 6 := exitImm kind
  let hw0 : BitVec 16 := exitWord kind
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m s hBoard hAgree base (presetTextBytes p) (linkedByte p hi1 lo1)
    epOff (by omega) hWinText hAlign (by omega)
    (by rw [hPc]; exact hSpan epOff 2 (by omega))
    (fun _ => by rw [hPc]; exact hSpan epOff 4 (by omega))
    hCode hPc hw0 (by
      rw [hL epOff hep_ge]
      exact ch_exit p kind)
    (by cases kind <;> decide) i0
    (.Make_instruction_I (.ITYPE (imm0.signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
    10#5 ((exitImm kind).signExtend 64)
    (by cases kind; exact dec_cli_0_10 m hBoard; exact dec_cli_4_10 m hBoard; exact dec_cli_1_10 m hBoard)
    (by cases kind <;> dsimp only [executeSupported, executeScalar, i0, iCli] <;> rfl)
    (by
      have he := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
        (imm0.signExtend 12) 0#5 10#5 .ADDI
      dsimp only at he
      rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he
      cases kind <;> exact he)
    (hOk4 := by intro _; omega)
  have hs1_def : s1 = cpuPut (cpuAdvance s 2) 10#5 ((exitImm kind).signExtend 64) := by
    rw [hs1_val]; cases kind <;> rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_def.symm ▸ ha1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (epOff + 2) := by
    rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_sp : s1.reg 2#5 = spOrig - 112#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hSp]
  have hs1_a0 : s1.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs1_oth : ∀ r, r ≠ 10#5 → s1.reg r = s.reg r := fun r hr => by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
  -- Step 1: c.ldsp ra(1), 16(sp)
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 (iLdsp 2#6 1#5) := ⟨_, rfl⟩
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_ldsp m1 s1 hb1 ha1' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 2) (by omega) hWinText hAlign (by omega)
    (by rw [hs1_pc]; exact hSpan (epOff + 2) 2 (by omega))
    (fun _ => by rw [hs1_pc]; exact hSpan (epOff + 2) 4 (by omega))
    (fun i hi => hs1_mem ▸ hCode i hi) hs1_pc 0x60c2#16
    (by rw [hL (epOff + 2) (by omega)]; exact ch_epi_00 p kind) (by decide)
    2#6 1#5 (by decide) (dec_ldsp_16 m1 hb1) (by decide) (by rfl)
    (by rw [hs1_sp, ← hSp]; exact hSpWin 2 (by omega) (by omega))
    (by rw [hs1_sp, ← hSp]; exact hSpAlign 2 (by omega) (by omega))
    (by rw [hs1_sp, ← hSp]; exact hSpCR 2 (by omega) (by omega))
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 1#5 (read64Mem s1.mem (s1.reg 2#5 + 16#64)) := by rw [hs2_val]; rfl
  have ha2' : StateAgrees canRead m2 s2 := hs2_def.symm ▸ ha2
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (epOff + 4) := by
    rw [hs2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 2 + 2 = epOff + 4 from by omega]
  have hs2_sp : s2.reg 2#5 = spOrig - 112#64 := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_ra : s2.reg 1#5 = raRet := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_mem, hs1_sp, ← hSp]; exact hRaSlot
  have hs2_a0 : s2.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_a0]
  have hs2_oth : ∀ r, r ≠ 1#5 → r ≠ 10#5 → s2.reg r = s.reg r := fun r hr1 hr10 => by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, cpuAdvance_reg, hs1_oth r hr10]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; exact hs1_mem
  -- Step 2: c.ldsp s1(9), 24(sp)
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 (iLdsp 3#6 9#5) := ⟨_, rfl⟩
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_ldsp m2 s2 hb2 ha2' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 4) (by omega) hWinText hAlign (by omega)
    (by rw [hs2_pc]; exact hSpan (epOff + 4) 2 (by omega))
    (fun _ => by rw [hs2_pc]; exact hSpan (epOff + 4) 4 (by omega))
    (fun i hi => hs2_mem ▸ hCode i hi) hs2_pc 0x64e2#16
    (by rw [hL (epOff + 4) (by omega)]; exact ch_epi_02 p kind) (by decide)
    3#6 9#5 (by decide) (dec_ldsp_24 m2 hb2) (by decide) (by rfl)
    (by rw [hs2_sp, ← hSp]; exact hSpWin 3 (by omega) (by omega))
    (by rw [hs2_sp, ← hSp]; exact hSpAlign 3 (by omega) (by omega))
    (by rw [hs2_sp, ← hSp]; exact hSpCR 3 (by omega) (by omega))
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 9#5 (read64Mem s2.mem (s2.reg 2#5 + 24#64)) := by rw [hs3_val]; rfl
  have ha3' : StateAgrees canRead m3 s3 := hs3_def.symm ▸ ha3
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (epOff + 6) := by
    rw [hs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 4 + 2 = epOff + 6 from by omega]
  have hs3_sp : s3.reg 2#5 = spOrig - 112#64 := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_sp]
  have hs3_ra : s3.reg 1#5 = raRet := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_ra]
  have hs3_a0 : s3.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_a0]
  have hs3_s1 : s3.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs2_mem, hs2_sp]
  have hs3_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → s3.reg r = s.reg r := fun r hr1 hr9 hr10 => by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr9, cpuAdvance_reg, hs2_oth r hr1 hr10]
  have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; exact hs2_mem
  -- Step 3: c.ldsp s2(18), 32(sp)
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 (iLdsp 4#6 18#5) := ⟨_, rfl⟩
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_ldsp m3 s3 hb3 ha3' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 6) (by omega) hWinText hAlign (by omega)
    (by rw [hs3_pc]; exact hSpan (epOff + 6) 2 (by omega))
    (fun _ => by rw [hs3_pc]; exact hSpan (epOff + 6) 4 (by omega))
    (fun i hi => hs3_mem ▸ hCode i hi) hs3_pc 0x7902#16
    (by rw [hL (epOff + 6) (by omega)]; exact ch_epi_04 p kind) (by decide)
    4#6 18#5 (by decide) (dec_ldsp_32 m3 hb3) (by decide) (by rfl)
    (by rw [hs3_sp, ← hSp]; exact hSpWin 4 (by omega) (by omega))
    (by rw [hs3_sp, ← hSp]; exact hSpAlign 4 (by omega) (by omega))
    (by rw [hs3_sp, ← hSp]; exact hSpCR 4 (by omega) (by omega))
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 18#5 (read64Mem s3.mem (s3.reg 2#5 + 32#64)) := by rw [hs4_val]; rfl
  have ha4' : StateAgrees canRead m4 s4 := hs4_def.symm ▸ ha4
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (epOff + 8) := by
    rw [hs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 6 + 2 = epOff + 8 from by omega]
  have hs4_sp : s4.reg 2#5 = spOrig - 112#64 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_ra : s4.reg 1#5 = raRet := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_ra]
  have hs4_a0 : s4.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_a0]
  have hs4_s1 : s4.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_s1]
  have hs4_s2 : s4.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs3_mem, hs3_sp]
  have hs4_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → s4.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 => by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr18, cpuAdvance_reg, hs3_oth r hr1 hr9 hr10]
  have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; exact hs3_mem
  -- Step 4: c.ldsp s3(19), 40(sp)
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (iLdsp 5#6 19#5) := ⟨_, rfl⟩
  obtain ⟨m5, hm5, hb5, ha5⟩ := step_ldsp m4 s4 hb4 ha4' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 8) (by omega) hWinText hAlign (by omega)
    (by rw [hs4_pc]; exact hSpan (epOff + 8) 2 (by omega))
    (fun _ => by rw [hs4_pc]; exact hSpan (epOff + 8) 4 (by omega))
    (fun i hi => hs4_mem ▸ hCode i hi) hs4_pc 0x79a2#16
    (by rw [hL (epOff + 8) (by omega)]; exact ch_epi_06 p kind) (by decide)
    5#6 19#5 (by decide) (dec_ldsp_40 m4 hb4) (by decide) (by rfl)
    (by rw [hs4_sp, ← hSp]; exact hSpWin 5 (by omega) (by omega))
    (by rw [hs4_sp, ← hSp]; exact hSpAlign 5 (by omega) (by omega))
    (by rw [hs4_sp, ← hSp]; exact hSpCR 5 (by omega) (by omega))
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 19#5 (read64Mem s4.mem (s4.reg 2#5 + 40#64)) := by rw [hs5_val]; rfl
  have ha5' : StateAgrees canRead m5 s5 := hs5_def.symm ▸ ha5
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (epOff + 10) := by
    rw [hs5_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 8 + 2 = epOff + 10 from by omega]
  have hs5_sp : s5.reg 2#5 = spOrig - 112#64 := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_sp]
  have hs5_ra : s5.reg 1#5 = raRet := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_ra]
  have hs5_a0 : s5.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_a0]
  have hs5_s1 : s5.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_s1]
  have hs5_s2 : s5.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_s2]
  have hs5_s3 : s5.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs4_mem, hs4_sp]
  have hs5_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → s5.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 hr19 => by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr19, cpuAdvance_reg, hs4_oth r hr1 hr9 hr10 hr18]
  have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; exact hs4_mem
  -- Step 5: c.ldsp s4(20), 48(sp)
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (iLdsp 6#6 20#5) := ⟨_, rfl⟩
  obtain ⟨m6, hm6, hb6, ha6⟩ := step_ldsp m5 s5 hb5 ha5' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 10) (by omega) hWinText hAlign (by omega)
    (by rw [hs5_pc]; exact hSpan (epOff + 10) 2 (by omega))
    (fun _ => by rw [hs5_pc]; exact hSpan (epOff + 10) 4 (by omega))
    (fun i hi => hs5_mem ▸ hCode i hi) hs5_pc 0x7a42#16
    (by rw [hL (epOff + 10) (by omega)]; exact ch_epi_08 p kind) (by decide)
    6#6 20#5 (by decide) (dec_ldsp_48 m5 hb5) (by decide) (by rfl)
    (by rw [hs5_sp, ← hSp]; exact hSpWin 6 (by omega) (by omega))
    (by rw [hs5_sp, ← hSp]; exact hSpAlign 6 (by omega) (by omega))
    (by rw [hs5_sp, ← hSp]; exact hSpCR 6 (by omega) (by omega))
  have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 20#5 (read64Mem s5.mem (s5.reg 2#5 + 48#64)) := by rw [hs6_val]; rfl
  have ha6' : StateAgrees canRead m6 s6 := hs6_def.symm ▸ ha6
  have hs6_pc : s6.pc = base + BitVec.ofNat 64 (epOff + 12) := by
    rw [hs6_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 10 + 2 = epOff + 12 from by omega]
  have hs6_sp : s6.reg 2#5 = spOrig - 112#64 := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_sp]
  have hs6_ra : s6.reg 1#5 = raRet := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_ra]
  have hs6_a0 : s6.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_a0]
  have hs6_s1 : s6.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_s1]
  have hs6_s2 : s6.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_s2]
  have hs6_s3 : s6.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_s3]
  have hs6_s4 : s6.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs5_mem, hs5_sp]
  have hs6_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → s6.reg r = s.reg r :=
    fun r hr1 hr9 hr10 hr18 hr19 hr20 => by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr20, cpuAdvance_reg, hs5_oth r hr1 hr9 hr10 hr18 hr19]
  have hs6_mem : s6.mem = s.mem := by rw [hs6_def]; exact hs5_mem
  -- Step 6: c.ldsp s5(21), 56(sp)
  obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep s6 (iLdsp 7#6 21#5) := ⟨_, rfl⟩
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_ldsp m6 s6 hb6 ha6' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 12) (by omega) hWinText hAlign (by omega)
    (by rw [hs6_pc]; exact hSpan (epOff + 12) 2 (by omega))
    (fun _ => by rw [hs6_pc]; exact hSpan (epOff + 12) 4 (by omega))
    (fun i hi => hs6_mem ▸ hCode i hi) hs6_pc 0x7ae2#16
    (by rw [hL (epOff + 12) (by omega)]; exact ch_epi_0a p kind) (by decide)
    7#6 21#5 (by decide) (dec_ldsp_56 m6 hb6) (by decide) (by rfl)
    (by rw [hs6_sp, ← hSp]; exact hSpWin 7 (by omega) (by omega))
    (by rw [hs6_sp, ← hSp]; exact hSpAlign 7 (by omega) (by omega))
    (by rw [hs6_sp, ← hSp]; exact hSpCR 7 (by omega) (by omega))
  have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 21#5 (read64Mem s6.mem (s6.reg 2#5 + 56#64)) := by rw [hs7_val]; rfl
  have ha7' : StateAgrees canRead m7 s7 := hs7_def.symm ▸ ha7
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (epOff + 14) := by
    rw [hs7_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 12 + 2 = epOff + 14 from by omega]
  have hs7_sp : s7.reg 2#5 = spOrig - 112#64 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_sp]
  have hs7_ra : s7.reg 1#5 = raRet := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_ra]
  have hs7_a0 : s7.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_a0]
  have hs7_s1 : s7.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_s1]
  have hs7_s2 : s7.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_s2]
  have hs7_s3 : s7.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_s3]
  have hs7_s4 : s7.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_s4]
  have hs7_s5 : s7.reg 21#5 = read64Mem s.mem (spOrig - 112#64 + 56#64) := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs6_mem, hs6_sp]
  have hs7_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → r ≠ 21#5 → s7.reg r = s.reg r :=
    fun r hr1 hr9 hr10 hr18 hr19 hr20 hr21 => by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr21, cpuAdvance_reg,
        hs6_oth r hr1 hr9 hr10 hr18 hr19 hr20]
  have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; exact hs6_mem
  -- Step 7: c.ldsp s6(22), 64(sp)
  obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 (iLdsp 8#6 22#5) := ⟨_, rfl⟩
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_ldsp m7 s7 hb7 ha7' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 14) (by omega) hWinText hAlign (by omega)
    (by rw [hs7_pc]; exact hSpan (epOff + 14) 2 (by omega))
    (fun _ => by rw [hs7_pc]; exact hSpan (epOff + 14) 4 (by omega))
    (fun i hi => hs7_mem ▸ hCode i hi) hs7_pc 0x6b06#16
    (by rw [hL (epOff + 14) (by omega)]; exact ch_epi_0c p kind) (by decide)
    8#6 22#5 (by decide) (dec_ldsp_64 m7 hb7) (by decide) (by rfl)
    (by rw [hs7_sp, ← hSp]; exact hSpWin 8 (by omega) (by omega))
    (by rw [hs7_sp, ← hSp]; exact hSpAlign 8 (by omega) (by omega))
    (by rw [hs7_sp, ← hSp]; exact hSpCR 8 (by omega) (by omega))
  have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 22#5 (read64Mem s7.mem (s7.reg 2#5 + 64#64)) := by rw [hs8_val]; rfl
  have ha8' : StateAgrees canRead m8 s8 := hs8_def.symm ▸ ha8
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (epOff + 16) := by
    rw [hs8_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 14 + 2 = epOff + 16 from by omega]
  have hs8_sp : s8.reg 2#5 = spOrig - 112#64 := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_sp]
  have hs8_ra : s8.reg 1#5 = raRet := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_ra]
  have hs8_a0 : s8.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_a0]
  have hs8_s1 : s8.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_s1]
  have hs8_s2 : s8.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_s2]
  have hs8_s3 : s8.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_s3]
  have hs8_s4 : s8.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_s4]
  have hs8_s5 : s8.reg 21#5 = read64Mem s.mem (spOrig - 112#64 + 56#64) := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_s5]
  have hs8_s6 : s8.reg 22#5 = read64Mem s.mem (spOrig - 112#64 + 64#64) := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs7_mem, hs7_sp]
  have hs8_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 22#5 →
      s8.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 => by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr22, cpuAdvance_reg,
      hs7_oth r hr1 hr9 hr10 hr18 hr19 hr20 hr21]
  have hs8_mem : s8.mem = s.mem := by rw [hs8_def]; exact hs7_mem
  -- Step 8: c.ldsp s7(23), 72(sp)
  obtain ⟨s9, hs9_val⟩ : ∃ s9, s9 = cpuStep s8 (iLdsp 9#6 23#5) := ⟨_, rfl⟩
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_ldsp m8 s8 hb8 ha8' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 16) (by omega) hWinText hAlign (by omega)
    (by rw [hs8_pc]; exact hSpan (epOff + 16) 2 (by omega))
    (fun _ => by rw [hs8_pc]; exact hSpan (epOff + 16) 4 (by omega))
    (fun i hi => hs8_mem ▸ hCode i hi) hs8_pc 0x6ba6#16
    (by rw [hL (epOff + 16) (by omega)]; exact ch_epi_0e p kind) (by decide)
    9#6 23#5 (by decide) (dec_ldsp_72 m8 hb8) (by decide) (by rfl)
    (by rw [hs8_sp, ← hSp]; exact hSpWin 9 (by omega) (by omega))
    (by rw [hs8_sp, ← hSp]; exact hSpAlign 9 (by omega) (by omega))
    (by rw [hs8_sp, ← hSp]; exact hSpCR 9 (by omega) (by omega))
  have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 23#5 (read64Mem s8.mem (s8.reg 2#5 + 72#64)) := by rw [hs9_val]; rfl
  have ha9' : StateAgrees canRead m9 s9 := hs9_def.symm ▸ ha9
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (epOff + 18) := by
    rw [hs9_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 16 + 2 = epOff + 18 from by omega]
  have hs9_sp : s9.reg 2#5 = spOrig - 112#64 := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_sp]
  have hs9_ra : s9.reg 1#5 = raRet := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_ra]
  have hs9_a0 : s9.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_a0]
  have hs9_s1 : s9.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_s1]
  have hs9_s2 : s9.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_s2]
  have hs9_s3 : s9.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_s3]
  have hs9_s4 : s9.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_s4]
  have hs9_s5 : s9.reg 21#5 = read64Mem s.mem (spOrig - 112#64 + 56#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_s5]
  have hs9_s6 : s9.reg 22#5 = read64Mem s.mem (spOrig - 112#64 + 64#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_s6]
  have hs9_s7 : s9.reg 23#5 = read64Mem s.mem (spOrig - 112#64 + 72#64) := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs8_mem, hs8_sp]
  have hs9_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 22#5 → r ≠ 23#5 →
      s9.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23 => by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr23, cpuAdvance_reg,
      hs8_oth r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22]
  have hs9_mem : s9.mem = s.mem := by rw [hs9_def]; exact hs8_mem
  -- Step 9: c.ldsp s8(24), 80(sp)
  obtain ⟨s10, hs10_val⟩ : ∃ s10, s10 = cpuStep s9 (iLdsp 10#6 24#5) := ⟨_, rfl⟩
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_ldsp m9 s9 hb9 ha9' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 18) (by omega) hWinText hAlign (by omega)
    (by rw [hs9_pc]; exact hSpan (epOff + 18) 2 (by omega))
    (fun _ => by rw [hs9_pc]; exact hSpan (epOff + 18) 4 (by omega))
    (fun i hi => hs9_mem ▸ hCode i hi) hs9_pc 0x6c46#16
    (by rw [hL (epOff + 18) (by omega)]; exact ch_epi_10 p kind) (by decide)
    10#6 24#5 (by decide) (dec_ldsp_80 m9 hb9) (by decide) (by rfl)
    (by rw [hs9_sp, ← hSp]; exact hSpWin 10 (by omega) (by omega))
    (by rw [hs9_sp, ← hSp]; exact hSpAlign 10 (by omega) (by omega))
    (by rw [hs9_sp, ← hSp]; exact hSpCR 10 (by omega) (by omega))
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 24#5 (read64Mem s9.mem (s9.reg 2#5 + 80#64)) := by rw [hs10_val]; rfl
  have ha10' : StateAgrees canRead m10 s10 := hs10_def.symm ▸ ha10
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (epOff + 20) := by
    rw [hs10_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 18 + 2 = epOff + 20 from by omega]
  have hs10_sp : s10.reg 2#5 = spOrig - 112#64 := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_sp]
  have hs10_ra : s10.reg 1#5 = raRet := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_ra]
  have hs10_a0 : s10.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_a0]
  have hs10_s1 : s10.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s1]
  have hs10_s2 : s10.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s2]
  have hs10_s3 : s10.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s3]
  have hs10_s4 : s10.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s4]
  have hs10_s5 : s10.reg 21#5 = read64Mem s.mem (spOrig - 112#64 + 56#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s5]
  have hs10_s6 : s10.reg 22#5 = read64Mem s.mem (spOrig - 112#64 + 64#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s6]
  have hs10_s7 : s10.reg 23#5 = read64Mem s.mem (spOrig - 112#64 + 72#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_s7]
  have hs10_s8 : s10.reg 24#5 = read64Mem s.mem (spOrig - 112#64 + 80#64) := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs9_mem, hs9_sp]
  have hs10_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 22#5 → r ≠ 23#5 → r ≠ 24#5 →
      s10.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23 hr24 => by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr24, cpuAdvance_reg,
      hs9_oth r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23]
  have hs10_mem : s10.mem = s.mem := by rw [hs10_def]; exact hs9_mem
  -- Step 10: c.ldsp s9(25), 88(sp)
  obtain ⟨s11, hs11_val⟩ : ∃ s11, s11 = cpuStep s10 (iLdsp 11#6 25#5) := ⟨_, rfl⟩
  obtain ⟨m11, hm11, hb11, ha11⟩ := step_ldsp m10 s10 hb10 ha10' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 20) (by omega) hWinText hAlign (by omega)
    (by rw [hs10_pc]; exact hSpan (epOff + 20) 2 (by omega))
    (fun _ => by rw [hs10_pc]; exact hSpan (epOff + 20) 4 (by omega))
    (fun i hi => hs10_mem ▸ hCode i hi) hs10_pc 0x6ce6#16
    (by rw [hL (epOff + 20) (by omega)]; exact ch_epi_12 p kind) (by decide)
    11#6 25#5 (by decide) (dec_ldsp_88 m10 hb10) (by decide) (by rfl)
    (by rw [hs10_sp, ← hSp]; exact hSpWin 11 (by omega) (by omega))
    (by rw [hs10_sp, ← hSp]; exact hSpAlign 11 (by omega) (by omega))
    (by rw [hs10_sp, ← hSp]; exact hSpCR 11 (by omega) (by omega))
  have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 25#5 (read64Mem s10.mem (s10.reg 2#5 + 88#64)) := by rw [hs11_val]; rfl
  have ha11' : StateAgrees canRead m11 s11 := hs11_def.symm ▸ ha11
  have hs11_pc : s11.pc = base + BitVec.ofNat 64 (epOff + 22) := by
    rw [hs11_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 20 + 2 = epOff + 22 from by omega]
  have hs11_sp : s11.reg 2#5 = spOrig - 112#64 := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_sp]
  have hs11_ra : s11.reg 1#5 = raRet := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_ra]
  have hs11_a0 : s11.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_a0]
  have hs11_s1 : s11.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s1]
  have hs11_s2 : s11.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s2]
  have hs11_s3 : s11.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s3]
  have hs11_s4 : s11.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s4]
  have hs11_s5 : s11.reg 21#5 = read64Mem s.mem (spOrig - 112#64 + 56#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s5]
  have hs11_s6 : s11.reg 22#5 = read64Mem s.mem (spOrig - 112#64 + 64#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s6]
  have hs11_s7 : s11.reg 23#5 = read64Mem s.mem (spOrig - 112#64 + 72#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s7]
  have hs11_s8 : s11.reg 24#5 = read64Mem s.mem (spOrig - 112#64 + 80#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_s8]
  have hs11_s9 : s11.reg 25#5 = read64Mem s.mem (spOrig - 112#64 + 88#64) := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs10_mem, hs10_sp]
  have hs11_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 22#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
      s11.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 => by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr25, cpuAdvance_reg,
      hs10_oth r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23 hr24]
  have hs11_mem : s11.mem = s.mem := by rw [hs11_def]; exact hs10_mem
  -- Step 11: c.ldsp s10(26), 96(sp)
  obtain ⟨s12, hs12_val⟩ : ∃ s12, s12 = cpuStep s11 (iLdsp 12#6 26#5) := ⟨_, rfl⟩
  obtain ⟨m12, hm12, hb12, ha12⟩ := step_ldsp m11 s11 hb11 ha11' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 22) (by omega) hWinText hAlign (by omega)
    (by rw [hs11_pc]; exact hSpan (epOff + 22) 2 (by omega))
    (fun _ => by rw [hs11_pc]; exact hSpan (epOff + 22) 4 (by omega))
    (fun i hi => hs11_mem ▸ hCode i hi) hs11_pc 0x7d06#16
    (by rw [hL (epOff + 22) (by omega)]; exact ch_epi_14 p kind) (by decide)
    12#6 26#5 (by decide) (dec_ldsp_96 m11 hb11) (by decide) (by rfl)
    (by rw [hs11_sp, ← hSp]; exact hSpWin 12 (by omega) (by omega))
    (by rw [hs11_sp, ← hSp]; exact hSpAlign 12 (by omega) (by omega))
    (by rw [hs11_sp, ← hSp]; exact hSpCR 12 (by omega) (by omega))
  have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 26#5 (read64Mem s11.mem (s11.reg 2#5 + 96#64)) := by rw [hs12_val]; rfl
  have ha12' : StateAgrees canRead m12 s12 := hs12_def.symm ▸ ha12
  have hs12_pc : s12.pc = base + BitVec.ofNat 64 (epOff + 24) := by
    rw [hs12_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 22 + 2 = epOff + 24 from by omega]
  have hs12_sp : s12.reg 2#5 = spOrig - 112#64 := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_sp]
  have hs12_ra : s12.reg 1#5 = raRet := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_ra]
  have hs12_a0 : s12.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_a0]
  have hs12_s1 : s12.reg 9#5 = read64Mem s.mem (spOrig - 112#64 + 24#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s1]
  have hs12_s2 : s12.reg 18#5 = read64Mem s.mem (spOrig - 112#64 + 32#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s2]
  have hs12_s3 : s12.reg 19#5 = read64Mem s.mem (spOrig - 112#64 + 40#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s3]
  have hs12_s4 : s12.reg 20#5 = read64Mem s.mem (spOrig - 112#64 + 48#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s4]
  have hs12_s5 : s12.reg 21#5 = read64Mem s.mem (spOrig - 112#64 + 56#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s5]
  have hs12_s6 : s12.reg 22#5 = read64Mem s.mem (spOrig - 112#64 + 64#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s6]
  have hs12_s7 : s12.reg 23#5 = read64Mem s.mem (spOrig - 112#64 + 72#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s7]
  have hs12_s8 : s12.reg 24#5 = read64Mem s.mem (spOrig - 112#64 + 80#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s8]
  have hs12_s9 : s12.reg 25#5 = read64Mem s.mem (spOrig - 112#64 + 88#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_s9]
  have hs12_s10 : s12.reg 26#5 = read64Mem s.mem (spOrig - 112#64 + 96#64) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs11_mem, hs11_sp]
  have hs12_oth : ∀ r, r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 22#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 → r ≠ 26#5 →
      s12.reg r = s.reg r := fun r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 => by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr26, cpuAdvance_reg,
      hs11_oth r hr1 hr9 hr10 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25]
  have hs12_mem : s12.mem = s.mem := by rw [hs12_def]; exact hs11_mem
  -- Step 12: c.addi16sp sp, 112
  obtain ⟨s13, hs13_val⟩ : ∃ s13, s13 = cpuStep s12 iAddSp112 := ⟨_, rfl⟩
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_rvc_gpr m12 s12 hb12 ha12' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 24) (by omega) hWinText hAlign (by omega)
    (by rw [hs12_pc]; exact hSpan (epOff + 24) 2 (by omega))
    (fun _ => by rw [hs12_pc]; exact hSpan (epOff + 24) 4 (by omega))
    (fun i hi => hs12_mem ▸ hCode i hi) hs12_pc 0x6165#16
    (by rw [hL (epOff + 24) (by omega)]; exact ch_epi_16 p kind) (by decide)
    iAddSp112 (.Make_instruction_I (.ITYPE ((((0x07#6 : BitVec 6) +++ 0#4).signExtend 12), .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (s12.reg 2#5 + (((0x07#6 : BitVec 6) +++ 0#4).signExtend 64)) (dec_addSp112 m12 hb12)
    (by dsimp only [executeSupported, executeScalar, iAddSp112]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m12 (cpuAdvance s12 2).pc) s12 (ha12'.regs.next _)
        (((0x07#6 : BitVec 6) +++ 0#4).signExtend 12) 2#5 2#5 .ADDI
      dsimp only at he
      rw [show (((0x07#6 : BitVec 6) +++ 0#4).signExtend 12).signExtend 64 =
        ((0x07#6 : BitVec 6) +++ 0#4).signExtend 64 from by decide] at he
      exact he)
    (hOk4 := by intro _; omega)
  have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 2#5 (s12.reg 2#5 + (((0x07#6 : BitVec 6) +++ 0#4).signExtend 64)) := by
    rw [hs13_val]; rfl
  have ha13' : StateAgrees canRead m13 s13 := hs13_def.symm ▸ ha13
  have hs13_pc : s13.pc = base + BitVec.ofNat 64 (epOff + 26) := by
    rw [hs13_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show epOff + 24 + 2 = epOff + 26 from by omega]
  have hs13_sp : s13.reg 2#5 = spOrig := by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs12_sp, hAdd112]
  have hs13_ra : s13.reg 1#5 = raRet := by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs12_ra]
  have hs13_a0 : s13.reg 10#5 = (exitImm kind).signExtend 64 := by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs12_a0]
  have hs13_mem : s13.mem = s.mem := by rw [hs13_def]; exact hs12_mem
  -- Step 13: c.jr ra
  obtain ⟨s14, hs14_val⟩ : ∃ s14, s14 = cpuStep s13 iRet := ⟨_, rfl⟩
  obtain ⟨m14, hm14, hb14, ha14⟩ := step_rvc_jr_win4 m13 s13 hb13 ha13' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (epOff + 26) (by omega) hWinText hAlign (by omega)
    (by rw [hs13_pc]; exact hSpan (epOff + 26) 2 (by omega))
    (fun _ => by rw [hs13_pc]; exact hSpan (epOff + 26) 4 (by omega))
    (fun i hi => hs13_mem ▸ hCode i hi) hs13_pc
    (by rw [hL (epOff + 26) (by omega)]; exact ch_epi_18 p kind)
    (hs13_ra ▸ hRa2)
    (fun _ => by rw [hs13_pc]; exact hWin.offset (by rw [hFetch_eq]; omega))
  have hs14_def : s14 = { s13 with pc := s13.reg 1#5 } := by
    rw [hs14_val]; exact cpuStep_ret_even s13 (hs13_ra ▸ hRa2)
  have ha14' : StateAgrees canRead m14 s14 := hs14_def.symm ▸ ha14
  let evs : List Event :=
    [mkEvent s i0,
     mkEvent s1 (iLdsp 2#6 1#5), mkEvent s2 (iLdsp 3#6 9#5), mkEvent s3 (iLdsp 4#6 18#5),
     mkEvent s4 (iLdsp 5#6 19#5), mkEvent s5 (iLdsp 6#6 20#5), mkEvent s6 (iLdsp 7#6 21#5),
     mkEvent s7 (iLdsp 8#6 22#5), mkEvent s8 (iLdsp 9#6 23#5), mkEvent s9 (iLdsp 10#6 24#5),
     mkEvent s10 (iLdsp 11#6 25#5), mkEvent s11 (iLdsp 12#6 26#5),
     mkEvent s12 iAddSp112, mkEvent s13 iRet]
  have hWalk : SailDWalk canRead 0 m s m14 s14 evs :=
    SailDWalk.step (by cases kind <;> rfl) (by cases kind <;> rfl) hm1 hs1_val ha1' (
      SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
      SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
      SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
      SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' (
      SailDWalk.step (by rfl) (by rfl) hm6 hs6_val ha6' (
      SailDWalk.step (by rfl) (by rfl) hm7 hs7_val ha7' (
      SailDWalk.step (by rfl) (by rfl) hm8 hs8_val ha8' (
      SailDWalk.step (by rfl) (by rfl) hm9 hs9_val ha9' (
      SailDWalk.step (by rfl) (by rfl) hm10 hs10_val ha10' (
      SailDWalk.step (by rfl) (by rfl) hm11 hs11_val ha11' (
      SailDWalk.step (by rfl) (by rfl) hm12 hs12_val ha12' (
      SailDWalk.step (by rfl) (by rfl) hm13 hs13_val ha13' (
      SailDWalk.done (by rfl) hm14 hs14_val ha14')))))))))))))
  have hTgt : evs.filterMap Event.target = [] := by
    dsimp only [evs, mkEvent, targetAt, i0, iCli, iLdsp, iAddSp112, iRet]; cases kind <;> simp
  have hSpEv : ∀ ev ∈ evs, ev.sp = spOrig - 112#64 ∨ ev.sp = spOrig := by
    intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hSp
    · exact Or.inl hs1_sp
    · exact Or.inl hs2_sp
    · exact Or.inl hs3_sp
    · exact Or.inl hs4_sp
    · exact Or.inl hs5_sp
    · exact Or.inl hs6_sp
    · exact Or.inl hs7_sp
    · exact Or.inl hs8_sp
    · exact Or.inl hs9_sp
    · exact Or.inl hs10_sp
    · exact Or.inl hs11_sp
    · exact Or.inl hs12_sp
    · exact Or.inr hs13_sp
  have hRdEv : ((evs.flatMap Event.accesses).filter fun da => da.write == false) = epilogueReads (spOrig - 112#64) := by
    dsimp only [evs, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      i0, iCli, iLdsp, iAddSp112, iRet, epilogueReads]
    cases kind <;> simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp]
  have hWrEv : ((evs.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
    dsimp only [evs, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      i0, iCli, iLdsp, iAddSp112, iRet]; cases kind <;> simp
  have hPcF : s14.pc = raRet := by rw [hs14_def]; exact hs13_ra
  have hSpF : s14.reg 2#5 = spOrig := by dsimp only [CPU.reg]; rw [hs14_def]; exact hs13_sp
  have hA0F : s14.reg 10#5 = (exitImm kind).signExtend 64 := by dsimp only [CPU.reg]; rw [hs14_def]; exact hs13_a0
  have hMemF : s14.mem = s.mem := by rw [hs14_def]; exact hs13_mem
  have hs14_reg_step : ∀ r, r ≠ 2#5 → s14.reg r = s12.reg r := fun r hr2 => by
    have h1 : s14.reg r = s13.reg r := by dsimp only [CPU.reg]; rw [hs14_def]
    rw [h1, hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr2, cpuAdvance_reg]
  have hPres : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26],
      s14.reg (BitVec.ofNat 5 r) = read64Mem s.mem (spOrig - 112#64 + BitVec.ofNat 64 (8 * (if r = 9 then 3 else r - 14))) := by
    intro r hr
    rcases (by simpa using hr : r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hs14_reg_step _ (by decide)]
    · exact hs12_s1
    · exact hs12_s2
    · exact hs12_s3
    · exact hs12_s4
    · exact hs12_s5
    · exact hs12_s6
    · exact hs12_s7
    · exact hs12_s8
    · exact hs12_s9
    · exact hs12_s10
  have hOthF : ∀ r ∈ [3, 4, 8, 27], s14.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;>
      · rw [hs14_reg_step _ (by decide)]
        exact hs12_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨m14, s14, evs, hWalk, hb14, rfl, by simp only [evs, List.map_cons, List.map_nil, mkEvent, hPc, epOff, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc, hs8_pc, hs9_pc, hs10_pc, hs11_pc, hs12_pc, hs13_pc], hTgt, hSpEv, hRdEv, hWrEv, hPcF, hSpF, hA0F, hMemF, hPres, hOthF⟩

set_option maxHeartbeats 1200000 in
private theorem eval_tail_ok {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset)
    (base raRet spOrig outAddr : Addr) (acc : Nat)
    (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hacc_lt : acc < 2 ^ 64)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin : RAMWindow base (fetchTextBytes p)) (hAlign : base.toNat % 4 = 0)
    (hCR : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hCode : ∀ i < presetTextBytes p, s.mem (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i)
    (hPc : s.pc = base + BitVec.ofNat 64 (tailOff p))
    (hSp : s.reg 2#5 = spOrig - 112#64)
    (hSpFit112 : Fits (spOrig - 112#64).toNat 112)
    (hA2 : s.reg 12#5 = BitVec.ofNat 64 acc)
    (hS3 : s.reg 19#5 = outAddr)
    (hOutWin : RAMWindow outAddr 8) (hOutAlign : outAddr.toNat % 8 = 0)
    (hOutDisjCode : ∀ q, Within outAddr.toNat 8 q → ¬Within base.toNat (fetchTextBytes p) q)
    (hOutDisjSp : ∀ q, Within outAddr.toNat 8 q → ¬Within (spOrig - 112#64).toNat 112 q)
    (hSpWin : ∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * k)) 8)
    (hSpAlign : ∀ k, 2 ≤ k → k ≤ 12 → (s.reg 2#5 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hSpCR : ∀ k, 2 ≤ k → k ≤ 12 → canReadSpan canRead (s.reg 2#5 + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hRaSlot : read64Mem s.mem (s.reg 2#5 + 16#64) = raRet) (hRa2 : raRet.toNat % 2 = 0) :
    ∃ mF sF evs,
      SailDWalk canRead 0 m s mF sF evs ∧
      ScalarBoard mF ∧
      evs.length = (if effectiveBalanceIncrement < acc then 4 else 5) + 14 ∧
      evs.map Event.pc = (if effectiveBalanceIncrement < acc then [base + BitVec.ofNat 64 (tailOff p), base + BitVec.ofNat 64 (tailOff p + 4), base + BitVec.ofNat 64 (tailOff p + 8), base + BitVec.ofNat 64 (tailOff p + 14)] else [base + BitVec.ofNat 64 (tailOff p), base + BitVec.ofNat 64 (tailOff p + 4), base + BitVec.ofNat 64 (tailOff p + 8), base + BitVec.ofNat 64 (tailOff p + 12), base + BitVec.ofNat 64 (tailOff p + 14)]) ++
        [base + BitVec.ofNat 64 (epilogueOff p .ok), base + BitVec.ofNat 64 (epilogueOff p .ok + 2), base + BitVec.ofNat 64 (epilogueOff p .ok + 4), base + BitVec.ofNat 64 (epilogueOff p .ok + 6), base + BitVec.ofNat 64 (epilogueOff p .ok + 8), base + BitVec.ofNat 64 (epilogueOff p .ok + 10), base + BitVec.ofNat 64 (epilogueOff p .ok + 12), base + BitVec.ofNat 64 (epilogueOff p .ok + 14), base + BitVec.ofNat 64 (epilogueOff p .ok + 16), base + BitVec.ofNat 64 (epilogueOff p .ok + 18), base + BitVec.ofNat 64 (epilogueOff p .ok + 20), base + BitVec.ofNat 64 (epilogueOff p .ok + 22), base + BitVec.ofNat 64 (epilogueOff p .ok + 24), base + BitVec.ofNat 64 (epilogueOff p .ok + 26)] ∧
      evs.filterMap Event.target = [] ∧
      (∀ ev ∈ evs, ev.sp = spOrig - 112#64 ∨ ev.sp = spOrig) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == false) = epilogueReads (spOrig - 112#64) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] ∧
      sF.pc = raRet ∧ sF.reg 2#5 = spOrig ∧ sF.reg 10#5 = 0#64 ∧
      sF.mem = memWrite64 s.mem outAddr (BitVec.ofNat 64 (max effectiveBalanceIncrement acc)) ∧
      (∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26],
        sF.reg (BitVec.ofNat 5 r) = read64Mem s.mem (spOrig - 112#64 + BitVec.ofNat 64 (8 * (if r = 9 then 3 else r - 14)))) ∧
      (∀ r ∈ [3, 4, 8, 27], sF.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)) := by
  have htl_ge : 0x28 ≤ tailOff p := by cases p <;> simp [tailOff, postOff]
  have htl_lt : tailOff p + 0x12 ≤ presetTextBytes p := by
    cases p <;> simp [tailOff, postOff, presetTextBytes]
  have htl_eq_ok : tailOff p + 0x12 = okEpiOff p := by simp [okEpiOff]
  have htl2 : (tailOff p) % 2 = 0 := by cases p <;> simp [tailOff, postOff]
  have hFetch_eq : fetchTextBytes p = presetTextBytes p + 2 := rfl
  have hWinText : RAMWindow base (presetTextBytes p) := by
    simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes p) (by omega)
  have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes p → canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
      have := hWin.noWrap; unfold Fits at this
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hL : ∀ off, 0x28 ≤ off →
      (linkedByte p hi1 lo1 (off + 1)).append (linkedByte p hi1 lo1 off) = rHalf p off := fun off h1 =>
    lHalf_eq_rHalf p hi1 lo1 off (.inr h1)
  -- Step 0: lui t0, 0x3b9ad
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s (iLui 0x3b9ad#20 5#5) := ⟨_, rfl⟩
  have ⟨hb0_0, hb0_1, hb0_2, hb0_3⟩ := linkedByte_of_rWord p hi1 lo1 (tailOff p) htl_ge 0x3b9ad2b7#32 (cw_tl00 p)
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_base_gpr m s hBoard hAgree base (presetTextBytes p) (linkedByte p hi1 lo1)
    (tailOff p) (by omega) hWinText hAlign (by omega)
    (fun _ => by rw [hPc]; exact hSpan (tailOff p) 4 (by omega))
    (fun _ => by rw [hPc]; exact hSpan (tailOff p) 2 (by omega))
    (fun _ => by rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (tailOff p + 2) 2 (by omega))
    hCode hPc 0x3b9ad2b7#32 hb0_0 hb0_1 hb0_2 hb0_3 (by decide)
    (iLui 0x3b9ad#20 5#5) (dec_luiMin m hBoard) 5#5 ((0x3b9ad#20 +++ 0#12).signExtend 64)
    (exec_UTYPE_LUI (setNextPC m (cpuAdvance s 4).pc) 0x3b9ad#20 5#5)
  have hs1_def : s1 = cpuPut (cpuAdvance s 4) 5#5 ((0x3b9ad#20 +++ 0#12).signExtend 64) := by rw [hs1_val]; rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_def.symm ▸ ha1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (tailOff p + 4) := by
    rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_oth : ∀ r, r ≠ 5#5 → s1.reg r = s.reg r := fun r hr => by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs1_t0 : s1.reg 5#5 = ((0x3b9ad#20 +++ 0#12).signExtend 64) := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
  -- Step 1: addi t0, t0, -1536 (0xa00#12)
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0xa00#12 5#5 5#5) := ⟨_, rfl⟩
  have ⟨hb1_0, hb1_1, hb1_2, hb1_3⟩ := linkedByte_of_rWord p hi1 lo1 (tailOff p + 4) (by omega) 0xa0028293#32 (cw_tl04 p)
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_base_gpr m1 s1 hb1 ha1' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (tailOff p + 4) (by omega) hWinText hAlign (by omega)
    (fun _ => by rw [hs1_pc]; exact hSpan (tailOff p + 4) 4 (by omega))
    (fun _ => by rw [hs1_pc]; exact hSpan (tailOff p + 4) 2 (by omega))
    (fun _ => by rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (tailOff p + 6) 2 (by omega))
    (fun i hi => hs1_mem ▸ hCode i hi) hs1_pc 0xa0028293#32 hb1_0 hb1_1 hb1_2 hb1_3 (by decide)
    (iAddi 0xa00#12 5#5 5#5) (dec_addi_min m1 hb1) 5#5 (s1.reg 5#5 + (0xa00#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _) 0xa00#12 5#5 5#5 .ADDI)
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 5#5 (s1.reg 5#5 + (0xa00#12 : BitVec 12).signExtend 64) := by rw [hs2_val]; rfl
  have ha2' : StateAgrees canRead m2 s2 := hs2_def.symm ▸ ha2
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (tailOff p + 8) := by
    rw [hs2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show tailOff p + 4 + 4 = tailOff p + 8 from by omega]
  have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 effectiveBalanceIncrement := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_t0]
    unfold effectiveBalanceIncrement; decide
  have hs2_oth : ∀ r, r ≠ 5#5 → s2.reg r = s.reg r := fun r hr => by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs1_oth r hr]
  have hs2_sp : s2.reg 2#5 = spOrig - 112#64 := (hs2_oth 2#5 (by decide)).trans hSp
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 acc := (hs2_oth 12#5 (by decide)).trans hA2
  have hs2_s3 : s2.reg 19#5 = outAddr := (hs2_oth 19#5 (by decide)).trans hS3
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; exact hs1_mem
  -- Step 2: bltu t0(5), a2(12), +6
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 (iBltu 6#13 5#5 12#5) := ⟨_, rfl⟩
  have ⟨hb2_0, hb2_1, hb2_2, hb2_3⟩ := linkedByte_of_rWord p hi1 lo1 (tailOff p + 8) (by omega) 0x00c2e363#32 (cw_tl08 p)
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_base_bltu m2 s2 hb2 ha2' base (presetTextBytes p) (linkedByte p hi1 lo1)
    (tailOff p + 8) (by omega) hWinText hAlign (by omega)
    (fun _ => by rw [hs2_pc]; exact hSpan (tailOff p + 8) 4 (by omega))
    (fun _ => by rw [hs2_pc]; exact hSpan (tailOff p + 8) 2 (by omega))
    (fun _ => by rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (tailOff p + 10) 2 (by omega))
    (fun i hi => hs2_mem ▸ hCode i hi) hs2_pc 0x00c2e363#32
    hb2_0 hb2_1 hb2_2 hb2_3 (by decide) 6#13 5#5 12#5 (dec_bltu_clamp m2 hb2)
    (by
      rw [hs2_pc, show (6#13 : BitVec 13).signExtend 64 = 6#64 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact access0_of_mod2_local (mod2_of_mod4_even hAlign (by have := hWinText.noWrap; omega) (by omega)))
  have hebi_lt : effectiveBalanceIncrement < 2 ^ 64 := by unfold effectiveBalanceIncrement; decide
  have hcmp_eq : ((s2.reg 5#5).toNat < (s2.reg 12#5).toNat) ↔ (effectiveBalanceIncrement < acc) := by
    rw [hs2_t0, hs2_a2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hebi_lt, Nat.mod_eq_of_lt hacc_lt]
  have hs3_def : s3 = { s2 with pc := if (s2.reg 5#5).toNat < (s2.reg 12#5).toNat
      then s2.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s2 4).pc } := by
    rw [hs3_val]; rfl
  have ha3' : StateAgrees canRead m3 s3 := hs3_def.symm ▸ ha3
  have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; exact hs2_mem
  have hs3_oth : ∀ r, r ≠ 5#5 → s3.reg r = s.reg r := fun r hr => by dsimp only [CPU.reg]; rw [hs3_def]; exact hs2_oth r hr
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 effectiveBalanceIncrement := by dsimp only [CPU.reg]; rw [hs3_def]; exact hs2_t0
  have hs3_sp : s3.reg 2#5 = spOrig - 112#64 := (hs3_oth 2#5 (by decide)).trans hSp
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 acc := (hs3_oth 12#5 (by decide)).trans hA2
  have hs3_s3 : s3.reg 19#5 = outAddr := (hs3_oth 19#5 (by decide)).trans hS3
  have hCode_out : ∀ (mX : Lantern.Reference.Memory), (∀ q, ¬Within outAddr.toNat 8 q → mX q = s.mem q) →
      ∀ i < presetTextBytes p, mX (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i := fun mX hmX i hi => by
    rw [hmX (base + BitVec.ofNat 64 i) (fun hw => hOutDisjCode _ hw (by
      unfold Within; have := hWin.noWrap; unfold Fits at this
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hFetch_eq]; omega))]
    exact hCode i hi
  have hSpSlot_eq : ∀ (mX : Lantern.Reference.Memory), (∀ q, ¬Within outAddr.toNat 8 q → mX q = s.mem q) →
      ∀ k, 2 ≤ k → k ≤ 12 →
      read64Mem mX (s.reg 2#5 + BitVec.ofNat 64 (8 * k)) = read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * k)) := by
    intro mX hmX k hk1 hk2
    refine read64Mem_eq_of_mem_agree mX s.mem _ (hSpWin k hk1 hk2).noWrap (fun q hq => hmX _ ?_)
    intro hw; apply hOutDisjSp _ hw
    unfold Within at hq ⊢; unfold Fits at hSpFit112; rw [hSp] at hq
    have hsp_sum : (spOrig - 112#64 + BitVec.ofNat 64 (8 * k)).toNat = (spOrig - 112#64).toNat + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsp_sum] at hq; omega
  by_cases hgt : effectiveBalanceIncrement < acc
  · -- Branch 1: 10^9 < acc -> jump to tailOff p + 0x0e (sd a2, 0(s3))
    have hlt : (s2.reg 5#5).toNat < (s2.reg 12#5).toNat := hcmp_eq.mpr hgt
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (tailOff p + 0x0e) := by
      rw [hs3_def]; simp only [hlt, ite_true]
      rw [hs2_pc, show (6#13 : BitVec 13).signExtend 64 = 6#64 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add,
        show tailOff p + 8 + 6 = tailOff p + 0x0e from by omega]
    obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 iSdOut := ⟨_, rfl⟩
    have hWinS : RAMWindow (s3.reg 19#5) 8 := hs3_s3 ▸ hOutWin
    have hAlignS : (s3.reg 19#5).toNat % 8 = 0 := hs3_s3 ▸ hOutAlign
    have ⟨hb3_0, hb3_1, hb3_2, hb3_3⟩ := linkedByte_of_rWord p hi1 lo1 (tailOff p + 0x0e) (by omega) 0x00c9b023#32 (cw_tl0e p)
    obtain ⟨m4, hm4, hb4, ha4⟩ := step_base_store8_out m3 s3 hb3 ha3' base (presetTextBytes p) (linkedByte p hi1 lo1)
      (tailOff p + 0x0e) (by omega) hWinText hAlign (by omega)
      (fun _ => by rw [hs3_pc]; exact hSpan (tailOff p + 0x0e) 4 (by omega))
      (fun _ => by rw [hs3_pc]; exact hSpan (tailOff p + 0x0e) 2 (by omega))
      (fun _ => by rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (tailOff p + 0x10) 2 (by omega))
      (fun i hi => hs3_mem ▸ hCode i hi) hs3_pc hb3_0 hb3_1 hb3_2 hb3_3 hWinS hAlignS
    have hs4_def : s4 = { cpuAdvance s3 4 with mem := memWrite64 s3.mem (s3.reg 19#5) (s3.reg 12#5) } := by
      rw [hs4_val]; rfl
    have ha4' : StateAgrees canRead m4 s4 := hs4_def.symm ▸ ha4
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (okEpiOff p) := by
      rw [hs4_def]; dsimp only [cpuAdvance]
      rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show tailOff p + 0x0e + 4 = okEpiOff p from by simp [okEpiOff]]
    have hs4_sp : s4.reg 2#5 = spOrig - 112#64 := by dsimp only [CPU.reg]; rw [hs4_def]; exact hs3_sp
    have hs4_oth : ∀ r, r ≠ 5#5 → r ≠ 12#5 → s4.reg r = s.reg r := fun r hr5 _ => by
      dsimp only [CPU.reg]; rw [hs4_def]; exact hs3_oth r hr5
    have hs4_mem_eq : s4.mem = memWrite64 s.mem outAddr (BitVec.ofNat 64 (max effectiveBalanceIncrement acc)) := by
      rw [hs4_def]; dsimp only; rw [hs3_mem, hs3_s3, hs3_a2, Nat.max_eq_right (by omega)]
    have hs4_mem_out : ∀ q, ¬Within outAddr.toNat 8 q → s4.mem q = s.mem q := fun q hq => by
      rw [hs4_mem_eq]; exact memWrite64_outside _ _ _ hOutWin.noWrap q hq
    obtain ⟨mF, sF, evsEp, hWalkEp, hbEp, hLenEp, hEpPCs, hTgtEp, hSpEp, hRdEp, hWrEp, hPcEp, hSpFEp, hA0Ep, hMemEp, hPresEp, hOthEp⟩ :=
      eval_epilogue m4 s4 p .ok base raRet spOrig hi1 lo1 hb4 ha4' hWin hAlign hCR
        (hCode_out _ hs4_mem_out) hs4_pc hs4_sp
        (fun k hk1 hk2 => hs4_sp ▸ hSp ▸ hSpWin k hk1 hk2)
        (fun k hk1 hk2 => hs4_sp ▸ hSp ▸ hSpAlign k hk1 hk2)
        (fun k hk1 hk2 => hs4_sp ▸ hSp ▸ hSpCR k hk1 hk2)
        (by rw [hs4_sp, ← hSp, hSpSlot_eq _ hs4_mem_out 2 (by omega) (by omega)]; exact hRaSlot) hRa2
    let evsPre := [mkEvent s (iLui 0x3b9ad#20 5#5), mkEvent s1 (iAddi 0xa00#12 5#5 5#5),
      mkEvent s2 (iBltu 6#13 5#5 12#5), mkEvent s3 iSdOut]
    have hWalk : SailDWalk canRead 0 m s mF sF (evsPre ++ evsEp) :=
      SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
        SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
        SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
        SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' hWalkEp)))
    refine ⟨mF, sF, evsPre ++ evsEp, hWalk, hbEp, ?_, ?_, ?_, ?_, ?_, ?_, hPcEp, hSpFEp, by simpa [exitImm] using hA0Ep,
      by rw [hMemEp, hs4_mem_eq], ?_, ?_⟩
    · simp only [evsPre, List.length_append, List.length_cons, List.length_nil, hLenEp, hgt, ite_true]
    · simp only [evsPre, List.map_append, List.map_cons, List.map_nil, mkEvent, hPc, hs1_pc, hs2_pc, hs3_pc, hEpPCs, hgt, ↓reduceIte]
    · simp only [evsPre, List.filterMap_append, hTgtEp, List.append_nil]; rfl
    · intro ev hev; simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hev'
      · exact Or.inl hSp
      · exact Or.inl ((hs1_oth 2#5 (by decide)).trans hSp)
      · exact Or.inl hs2_sp
      · exact Or.inl hs3_sp
      · exact hSpEp ev hev'
    · have hpre_rd : ((evsPre.flatMap Event.accesses).filter fun da => da.write == false) = [] := by
        dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
          iLui, iAddi, iBltu, iSdOut]; simp
      simp only [List.flatMap_append, List.filter_append, hpre_rd, hRdEp, List.nil_append]
    · have hpre_wr : ((evsPre.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] := by
        dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
          iLui, iAddi, iBltu, iSdOut]; simp [hs3_s3]
      simp only [List.flatMap_append, List.filter_append, hpre_wr, hWrEp, List.append_nil]
    · intro r hr
      rw [hPresEp r hr, hs4_mem_eq]
      have hne : ∀ k, 2 ≤ k → k ≤ 12 →
          read64Mem (memWrite64 s.mem outAddr (BitVec.ofNat 64 (max effectiveBalanceIncrement acc)))
            (spOrig - 112#64 + BitVec.ofNat 64 (8 * k)) =
          read64Mem s.mem (spOrig - 112#64 + BitVec.ofNat 64 (8 * k)) := fun k hk1 hk2 => by
        rw [← hSp]; exact hSpSlot_eq _ (fun q hq => memWrite64_outside _ _ _ hOutWin.noWrap q hq) k hk1 hk2
      rcases (by simpa using hr : r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hne _ (by decide) (by decide)
    · intro r hr; rw [hOthEp r hr]; exact hs4_oth _ (by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide) (by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide)
  · -- Branch 2: acc ≤ 10^9 -> fall through to c.mv a2, t0 then sd a2, 0(s3)
    have hnot : ¬((s2.reg 5#5).toNat < (s2.reg 12#5).toNat) := fun h => hgt (hcmp_eq.mp h)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (tailOff p + 0x0c) := by
      rw [hs3_def]; simp only [hnot, ite_false]; dsimp only [cpuAdvance]
      rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show tailOff p + 8 + 4 = tailOff p + 0x0c from by omega]
    obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 (iCmv 12#5 5#5) := ⟨_, rfl⟩
    obtain ⟨m4, hm4, hb4, ha4⟩ := step_rvc_gpr m3 s3 hb3 ha3' base (presetTextBytes p) (linkedByte p hi1 lo1)
      (tailOff p + 0x0c) (by omega) hWinText hAlign (by omega)
      (by rw [hs3_pc]; exact hSpan (tailOff p + 0x0c) 2 (by omega))
      (fun _ => by rw [hs3_pc]; exact hSpan (tailOff p + 0x0c) 4 (by omega))
      (fun i hi => hs3_mem ▸ hCode i hi) hs3_pc 0x8616#16
      (by rw [hL (tailOff p + 0x0c) (by omega)]; exact ch_tl0c p) (by decide)
      (iCmv 12#5 5#5) (.Make_instruction_R (.RTYPE (.Regidx 5#5, zreg, .Regidx 12#5, .ADD)))
      12#5 (s3.reg 5#5) (dec_cmv_12_5 m3 hb3) (by dsimp only [executeSupported, executeScalar, iCmv]; rfl)
      (by
        have he := exec_RTYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (ha3'.regs.next _) 5#5 0#5 12#5 .ADD
        dsimp only at he; rw [show s3.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he; exact he)
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 12#5 (s3.reg 5#5) := by rw [hs4_val]; rfl
    have ha4' : StateAgrees canRead m4 s4 := hs4_def.symm ▸ ha4
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (tailOff p + 0x0e) := by
      rw [hs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show tailOff p + 0x0c + 2 = tailOff p + 0x0e from by omega]
    have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 effectiveBalanceIncrement := by
      rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs3_t0]
    have hs4_oth : ∀ r, r ≠ 5#5 → r ≠ 12#5 → s4.reg r = s.reg r := fun r hr5 hr12 => by
      rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr12, cpuAdvance_reg, hs3_oth r hr5]
    have hs4_sp : s4.reg 2#5 = spOrig - 112#64 := (hs4_oth 2#5 (by decide) (by decide)).trans hSp
    have hs4_s3 : s4.reg 19#5 = outAddr := (hs4_oth 19#5 (by decide) (by decide)).trans hS3
    have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; exact hs3_mem
    -- Step 4: sd a2, 0(s3)
    obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 iSdOut := ⟨_, rfl⟩
    have hWinS : RAMWindow (s4.reg 19#5) 8 := hs4_s3 ▸ hOutWin
    have hAlignS : (s4.reg 19#5).toNat % 8 = 0 := hs4_s3 ▸ hOutAlign
    have ⟨hb4_0, hb4_1, hb4_2, hb4_3⟩ := linkedByte_of_rWord p hi1 lo1 (tailOff p + 0x0e) (by omega) 0x00c9b023#32 (cw_tl0e p)
    obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_store8_out m4 s4 hb4 ha4' base (presetTextBytes p) (linkedByte p hi1 lo1)
      (tailOff p + 0x0e) (by omega) hWinText hAlign (by omega)
      (fun _ => by rw [hs4_pc]; exact hSpan (tailOff p + 0x0e) 4 (by omega))
      (fun _ => by rw [hs4_pc]; exact hSpan (tailOff p + 0x0e) 2 (by omega))
      (fun _ => by rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (tailOff p + 0x10) 2 (by omega))
      (fun i hi => hs4_mem ▸ hCode i hi) hs4_pc hb4_0 hb4_1 hb4_2 hb4_3 hWinS hAlignS
    have hs5_def : s5 = { cpuAdvance s4 4 with mem := memWrite64 s4.mem (s4.reg 19#5) (s4.reg 12#5) } := by
      rw [hs5_val]; rfl
    have ha5' : StateAgrees canRead m5 s5 := hs5_def.symm ▸ ha5
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (okEpiOff p) := by
      rw [hs5_def]; dsimp only [cpuAdvance]
      rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show tailOff p + 0x0e + 4 = okEpiOff p from by simp [okEpiOff]]
    have hs5_sp : s5.reg 2#5 = spOrig - 112#64 := by dsimp only [CPU.reg]; rw [hs5_def]; exact hs4_sp
    have hs5_oth : ∀ r, r ≠ 5#5 → r ≠ 12#5 → s5.reg r = s.reg r := fun r hr5 hr12 => by
      dsimp only [CPU.reg]; rw [hs5_def]; exact hs4_oth r hr5 hr12
    have hs5_mem_eq : s5.mem = memWrite64 s.mem outAddr (BitVec.ofNat 64 (max effectiveBalanceIncrement acc)) := by
      rw [hs5_def]; dsimp only; rw [hs4_mem, hs4_s3, hs4_a2, Nat.max_eq_left (by omega)]
    have hs5_mem_out : ∀ q, ¬Within outAddr.toNat 8 q → s5.mem q = s.mem q := fun q hq => by
      rw [hs5_mem_eq]; exact memWrite64_outside _ _ _ hOutWin.noWrap q hq
    obtain ⟨mF, sF, evsEp, hWalkEp, hbEp, hLenEp, hEpPCs, hTgtEp, hSpEp, hRdEp, hWrEp, hPcEp, hSpFEp, hA0Ep, hMemEp, hPresEp, hOthEp⟩ :=
      eval_epilogue m5 s5 p .ok base raRet spOrig hi1 lo1 hb5 ha5' hWin hAlign hCR
        (hCode_out _ hs5_mem_out) hs5_pc hs5_sp
        (fun k hk1 hk2 => hs5_sp ▸ hSp ▸ hSpWin k hk1 hk2)
        (fun k hk1 hk2 => hs5_sp ▸ hSp ▸ hSpAlign k hk1 hk2)
        (fun k hk1 hk2 => hs5_sp ▸ hSp ▸ hSpCR k hk1 hk2)
        (by rw [hs5_sp, ← hSp, hSpSlot_eq _ hs5_mem_out 2 (by omega) (by omega)]; exact hRaSlot) hRa2
    let evsPre := [mkEvent s (iLui 0x3b9ad#20 5#5), mkEvent s1 (iAddi 0xa00#12 5#5 5#5),
      mkEvent s2 (iBltu 6#13 5#5 12#5), mkEvent s3 (iCmv 12#5 5#5), mkEvent s4 iSdOut]
    have hWalk : SailDWalk canRead 0 m s mF sF (evsPre ++ evsEp) :=
      SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
        SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
        SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
        SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
        SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' hWalkEp))))
    refine ⟨mF, sF, evsPre ++ evsEp, hWalk, hbEp, ?_, ?_, ?_, ?_, ?_, ?_, hPcEp, hSpFEp, by simpa [exitImm] using hA0Ep,
      by rw [hMemEp, hs5_mem_eq], ?_, ?_⟩
    · simp only [evsPre, List.length_append, List.length_cons, List.length_nil, hLenEp, hgt, ite_false]
    · simp only [evsPre, List.map_append, List.map_cons, List.map_nil, mkEvent, hPc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hEpPCs, hgt, ↓reduceIte]
    · simp only [evsPre, List.filterMap_append, hTgtEp, List.append_nil]; rfl
    · intro ev hev; simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev'
      · exact Or.inl hSp
      · exact Or.inl ((hs1_oth 2#5 (by decide)).trans hSp)
      · exact Or.inl hs2_sp
      · exact Or.inl hs3_sp
      · exact Or.inl hs4_sp
      · exact hSpEp ev hev'
    · have hpre_rd : ((evsPre.flatMap Event.accesses).filter fun da => da.write == false) = [] := by
        dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
          iLui, iAddi, iBltu, iCmv, iSdOut]; simp
      simp only [List.flatMap_append, List.filter_append, hpre_rd, hRdEp, List.nil_append]
    · have hpre_wr : ((evsPre.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] := by
        dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
          iLui, iAddi, iBltu, iCmv, iSdOut]; simp [hs4_s3]
      simp only [List.flatMap_append, List.filter_append, hpre_wr, hWrEp, List.append_nil]
    · intro r hr
      rw [hPresEp r hr, hs5_mem_eq]
      have hne : ∀ k, 2 ≤ k → k ≤ 12 →
          read64Mem (memWrite64 s.mem outAddr (BitVec.ofNat 64 (max effectiveBalanceIncrement acc)))
            (spOrig - 112#64 + BitVec.ofNat 64 (8 * k)) =
          read64Mem s.mem (spOrig - 112#64 + BitVec.ofNat 64 (8 * k)) := fun k hk1 hk2 => by
        rw [← hSp]; exact hSpSlot_eq _ (fun q hq => memWrite64_outside _ _ _ hOutWin.noWrap q hq) k hk1 hk2
      rcases (by simpa using hr : r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hne _ (by decide) (by decide)
    · intro r hr; rw [hOthEp r hr]; exact hs5_oth _ (by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide) (by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;> decide)

/-! ## Full Function Evaluation: Prologue & Mid/Preset -/

private def prologueWrites (sp1 : Addr) : List DataAccess :=
  [⟨true, sp1 + 16#64, 8⟩, ⟨true, sp1 + 24#64, 8⟩, ⟨true, sp1 + 32#64, 8⟩,
   ⟨true, sp1 + 40#64, 8⟩, ⟨true, sp1 + 48#64, 8⟩, ⟨true, sp1 + 56#64, 8⟩,
   ⟨true, sp1 + 64#64, 8⟩, ⟨true, sp1 + 72#64, 8⟩, ⟨true, sp1 + 80#64, 8⟩,
   ⟨true, sp1 + 88#64, 8⟩, ⟨true, sp1 + 96#64, 8⟩]


private def contribution (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat :=
  if isActiveAt m a i then validatorEffectiveBalance m a i else 0

private def iterSteps (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat :=
  let ep := currentEpoch m a
  if ep < validatorActivationEpoch m a i then 7
  else if validatorExitEpoch m a i ≤ ep then 8
  else 11

def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | idx, acc, rem + 1 =>
    let next := acc + contribution m a idx
    if 2 ^ 64 ≤ next then 7 else iterSteps m a idx + loopSteps m a (idx + 1) next rem

def loopPCs (base : Addr) (p : Preset) (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Addr
  | _, _, 0 => []
  | idx, acc, rem + 1 =>
    let next := acc + contribution m a idx
    if 2 ^ 64 ≤ next then [base + BitVec.ofNat 64 (loopOff p), base + BitVec.ofNat 64 (loopOff p + 4), base + BitVec.ofNat 64 (loopOff p + 8), base + BitVec.ofNat 64 (loopOff p + 12), base + BitVec.ofNat 64 (loopOff p + 16), base + BitVec.ofNat 64 (loopOff p + 20), base + BitVec.ofNat 64 (loopOff p + 22)]
    else (if currentEpoch m a < validatorActivationEpoch m a idx then [base + BitVec.ofNat 64 (loopOff p), base + BitVec.ofNat 64 (loopOff p + 4), base + BitVec.ofNat 64 (loopOff p + 8), base + BitVec.ofNat 64 (loopOff p + 12)]
          else if validatorExitEpoch m a idx ≤ currentEpoch m a then [base + BitVec.ofNat 64 (loopOff p), base + BitVec.ofNat 64 (loopOff p + 4), base + BitVec.ofNat 64 (loopOff p + 8), base + BitVec.ofNat 64 (loopOff p + 12), base + BitVec.ofNat 64 (loopOff p + 16)]
          else [base + BitVec.ofNat 64 (loopOff p), base + BitVec.ofNat 64 (loopOff p + 4), base + BitVec.ofNat 64 (loopOff p + 8), base + BitVec.ofNat 64 (loopOff p + 12), base + BitVec.ofNat 64 (loopOff p + 16), base + BitVec.ofNat 64 (loopOff p + 20), base + BitVec.ofNat 64 (loopOff p + 22), base + BitVec.ofNat 64 (loopOff p + 26)]) ++
      ([base + BitVec.ofNat 64 (loopOff p + 28), base + BitVec.ofNat 64 (loopOff p + 32), base + BitVec.ofNat 64 (loopOff p + 34)] ++ loopPCs base p m a (idx + 1) next rem)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) (idx acc rem : Nat) :
    loopSteps m a idx acc rem ≤ 11 * rem := by
  induction rem generalizing idx acc with
  | zero => exact Nat.le_refl _
  | succ rem ih =>
    rw [loopSteps]
    split
    · omega
    · have hiter : iterSteps m a idx ≤ 11 := by
        dsimp only [iterSteps]
        split
        · decide
        · split <;> decide
      have hr := ih (idx + 1) (acc + contribution m a idx)
      omega

def iterReads (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : List DataAccess :=
  let va := addr (validatorAddr m a i)
  [⟨false, va + 104#64, 8⟩, ⟨false, va + 112#64, 8⟩, ⟨false, va + 80#64, 8⟩]

def loopReads (m : Lantern.Reference.Memory) (a : Args) (idx rem : Nat) : List DataAccess :=
  match rem with
  | 0 => []
  | rem' + 1 => iterReads m a idx ++ loopReads m a (idx + 1) rem'

private theorem read64Mem_memWrite64_outside (m : Lantern.Reference.Memory) (a1 v a2 : Addr)
    (hf1 : Fits a1.toNat 8) (hf2 : Fits a2.toNat 8)
    (hdisj : ∀ q, Within a2.toNat 8 q → ¬Within a1.toNat 8 q) :
    read64Mem (memWrite64 m a1 v) a2 = read64Mem m a2 :=
  read64Mem_eq_of_mem_agree _ m _ hf2 (fun q hq => memWrite64_outside m a1 v hf1 q (hdisj q hq))

set_option maxHeartbeats 2400000 in
private theorem eval_prologue {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset) (base c1Base : Addr)
    (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin : RAMWindow base (fetchTextBytes p)) (hAlign : base.toNat % 4 = 0)
    (hCR : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hCode : ∀ i < presetTextBytes p, s.mem (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0)
    (hSpFit112 : Fits (s.reg 2#5 - 112#64).toNat 112)
    (hSpWin : ∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8)
    (hSpAlign8 : ∀ k, 2 ≤ k → k ≤ 12 → (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hSpDisjCode : ∀ q, Within (s.reg 2#5 - 112#64).toNat 112 q → ¬Within base.toNat (fetchTextBytes p) q)
    (hCall1 : (base + 0x20#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base)
    (hC1Align : c1Base.toNat % 2 = 0) :
    ∃ mP sP evsP,
      (∀ mPost sPost evsPost,
        SailDWalk canRead 1 mP sP mPost sPost evsPost →
        SailDWalk canRead 0 m s mPost sPost (evsP ++ evsPost)) ∧
      ScalarBoard mP ∧ StateAgrees canRead mP sP ∧
      evsP.length = 18 ∧
      evsP.map Event.pc = [base, base + 2#64, base + 4#64, base + 6#64, base + 8#64, base + 10#64, base + 12#64, base + 14#64, base + 16#64, base + 18#64, base + 20#64, base + 22#64, base + 24#64, base + 26#64, base + 28#64, base + 30#64, base + 32#64, base + 36#64] ∧
      evsP.filterMap Event.target = [c1Base] ∧
      (∀ ev ∈ evsP, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 112#64) ∧
      ((evsP.flatMap Event.accesses).filter fun da => da.write == false) = [] ∧
      ((evsP.flatMap Event.accesses).filter fun da => da.write == true) = prologueWrites (s.reg 2#5 - 112#64) ∧
      sP.pc = c1Base ∧
      sP.reg 1#5 = base + 0x28#64 ∧
      sP.reg 2#5 = s.reg 2#5 - 112#64 ∧
      sP.reg 9#5 = s.reg 10#5 ∧
      sP.reg 10#5 = s.reg 10#5 ∧
      sP.reg 11#5 = s.reg 2#5 - 112#64 ∧
      sP.reg 18#5 = s.reg 11#5 ∧
      sP.reg 19#5 = s.reg 12#5 ∧
      (∀ r ∈ [3, 4, 8, 27], sP.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)) ∧
      (∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → sP.mem q = s.mem q) ∧
      read64Mem sP.mem (s.reg 2#5 - 112#64 + 16#64) = s.reg 1#5 ∧
      (∀ k r, (k, r) ∈ [(3, 9), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (12, 26)] →
        read64Mem sP.mem (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) = s.reg (BitVec.ofNat 5 r)) := by
  have hWinText : RAMWindow base (presetTextBytes p) := by
    simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes p) (by cases p <;> decide)
  have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes p → canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
      have := hWin.noWrap; unfold Fits at this
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hL : ∀ off, off + 1 < 0x20 →
      (linkedByte p hi1 lo1 (off + 1)).append (linkedByte p hi1 lo1 off) = rHalf p off := fun off h1 =>
    lHalf_eq_rHalf p hi1 lo1 off (.inl h1)
  have hSub112_c : ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 = -(112#64 : Addr) := rfl
  have hSub112 : s.reg 2#5 + ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 = s.reg 2#5 - 112#64 := by
    rw [hSub112_c, ← BitVec.sub_eq_add_neg]
  -- Step 0: c.addi16sp -112 (0x00)
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s (iSubSp112) := ⟨_, rfl⟩
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m s hBoard hAgree base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x00 (by cases p <;> decide) hWinText hAlign (by decide)
    (by rw [hPc]; exact hSpan 0x00 2 (by cases p <;> decide))
    (fun _ => by rw [hPc]; exact hSpan 0x00 4 (by cases p <;> decide))
    hCode hPc 0x7159#16 (by rw [hL 0x00 (by decide)]; exact ch_p0 p) (by decide)
    (iSubSp112) (.Make_instruction_I (.ITYPE (((0x39#6 : BitVec 6) +++ 0#4).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (s.reg 2#5 - 112#64) (dec_subSp112 m hBoard)
    (by dsimp only [executeSupported, executeScalar, iSubSp112]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
        (((0x39#6 : BitVec 6) +++ 0#4).signExtend 12) 2#5 2#5 .ADDI
      dsimp only at he
      rw [show (((0x39#6 : BitVec 6) +++ 0#4).signExtend 12).signExtend 64 =
        ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 from by decide, hSub112] at he
      exact he)
    (hOk4 := by intro _; cases p <;> decide)
  have hs1_def : s1 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 - 112#64) := by
    rw [hs1_val]; change cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64) = _
    rw [hSub112]
  have ha1' : StateAgrees canRead m1 s1 := hs1_def.symm ▸ ha1
  have hs1_pc : s1.pc = base + 0x02#64 := by
    rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hPc, BitVec.add_assoc, show (0#64 : Addr) + 2#64 = 2#64 from by decide]
  have hs1_sp : s1.reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs1_oth : ∀ r, r ≠ 2#5 → s1.reg r = s.reg r := fun r hr => by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
  have hCode_sp : ∀ (mX : Lantern.Reference.Memory),
      (∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → mX q = s.mem q) →
      ∀ i < presetTextBytes p, mX (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i := fun mX hmX i hi => by
    rw [hmX (base + BitVec.ofNat 64 i) (fun hs => hSpDisjCode _ hs (by
      unfold Within; have := hWin.noWrap; unfold Fits at this
      have hi64 : i < 2 ^ 64 := by cases p <;> (simp [presetTextBytes] at hi; omega)
      have hft : presetTextBytes p < fetchTextBytes p := by simp [fetchTextBytes]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
      omega))]
    exact hCode i hi
  have hSlotIn112 : ∀ k, 2 ≤ k → k ≤ 12 → ∀ q,
      Within (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat 8 q →
      Within (s.reg 2#5 - 112#64).toNat 112 q := fun k hk1 hk2 q hq => by
    unfold Within at hq ⊢; unfold Fits at hSpFit112
    have hsum : (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat = (s.reg 2#5 - 112#64).toNat + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsum] at hq; omega
  have hDisjSlots : ∀ j k, 2 ≤ j → j ≤ 12 → 2 ≤ k → k ≤ 12 → j ≠ k → ∀ q,
      Within (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat 8 q →
      ¬Within (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j)).toNat 8 q := by
    intro j k hj1 hj2 hk1 hk2 hne q hqk hqj
    unfold Within at hqk hqj; unfold Fits at hSpFit112
    have hsk : (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat = (s.reg 2#5 - 112#64).toNat + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsj : (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j)).toNat = (s.reg 2#5 - 112#64).toNat + 8 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsk] at hqk; rw [hsj] at hqj; omega
  have hStepSdsp : ∀ (mX : SailMachine) (sX : CPU) (off : Nat) (uimm : BitVec 6) (rs2 : BitVec 5)
      (hw16 : BitVec 16) (k : Nat),
      off + 1 < 0x20 → off % 2 = 0 → 2 ≤ k → k ≤ 12 → uimm.toNat = k →
      (zero_extend (m := 12) (uimm +++ 0#3)).signExtend 64 = BitVec.ofNat 64 (8 * uimm.toNat) →
      ScalarBoard mX → StateAgrees canRead mX sX →
      sX.pc = base + BitVec.ofNat 64 off → sX.reg 2#5 = s.reg 2#5 - 112#64 →
      (∀ i < presetTextBytes p, sX.mem (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i) →
      ((linkedByte p hi1 lo1) (off + 1)).append ((linkedByte p hi1 lo1) off) = hw16 →
      isRVC hw16 = true →
      (ext_decode_compressed hw16).run mX = .ok (iSdsp uimm rs2) mX →
      ∃ mY sY, sY = cpuStep sX (iSdsp uimm rs2) ∧
        stepScalar.run mX = .ok (some (iSdsp uimm rs2)) mY ∧
        ScalarBoard mY ∧ StateAgrees canRead mY sY := fun mX sX off uimm rs2 hw16 k hoff ho2 hk1 hk2 hu himm hmB hmA hpcX hspX hcdX hbs hrvc hdec => by
    have hWinS : RAMWindow (sX.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0#3)).signExtend 64) 8 := by
      rw [himm, hspX, hu]; exact hSpWin k hk1 hk2
    have hAlignS : (sX.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0#3)).signExtend 64).toNat % 8 = 0 := by
      rw [himm, hspX, hu]; exact hSpAlign8 k hk1 hk2
    obtain ⟨mY, hmY, hbY, haY⟩ := step_rvc_store8 mX sX hmB hmA base (presetTextBytes p) (linkedByte p hi1 lo1)
      off (by have h20 : 0x20 ≤ presetTextBytes p := (by cases p <;> decide); omega) hWinText hAlign ho2
      (by rw [hpcX]; exact hSpan off 2 (by have h20 : 0x20 ≤ fetchTextBytes p := (by cases p <;> decide); omega))
      (fun _ => by rw [hpcX]; exact hSpan off 4 (by have h22 : 0x22 ≤ fetchTextBytes p := (by cases p <;> decide); omega))
      hcdX hpcX hw16 hbs hrvc (iSdsp uimm rs2) rs2 2#5 (zero_extend (m := 12) (uimm +++ 0#3))
      hdec (by dsimp only [executeSupported, executeScalar, iSdsp]; rfl) hWinS hAlignS
      (hOk4 := by intro _; have h22 : 0x22 ≤ presetTextBytes p := (by cases p <;> decide); omega)
    have hcpuEq : { cpuAdvance sX 2 with mem := memWrite64 sX.mem (sX.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0#3)).signExtend 64) (sX.reg rs2) } =
        cpuStep sX (iSdsp uimm rs2) := by
      change _ = { cpuAdvance sX 2 with mem := memWrite64 sX.mem (sX.reg 2#5 + BitVec.ofNat 64 (8 * uimm.toNat)) (sX.reg rs2) }
      rw [himm]
    exact ⟨mY, cpuStep sX (iSdsp uimm rs2), rfl, hmY, hbY, hcpuEq ▸ haY⟩
  -- Step 1: sdsp ra(1), 16(sp) at 0x02 (k = 2)
  obtain ⟨m2, s2, hs2_val, hm2, hb2, ha2⟩ := hStepSdsp m1 s1 0x02 2#6 1#5 0xe806#16 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb1 ha1' hs1_pc hs1_sp
    (hs1_mem ▸ hCode) (by rw [hL 0x02 (by decide)]; exact ch_p1 p) (by decide) (dec_sdsp_16 m1 hb1)
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := memWrite64 s1.mem (s1.reg 2#5 + 16#64) (s1.reg 1#5) } := by rw [hs2_val]; rfl
  have hs2_pc : s2.pc = base + 0x04#64 := by rw [hs2_def]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc, show (0x02#64 : Addr) + 2#64 = 0x04#64 from by decide]
  have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun r => by rw [hs2_def]; rfl
  have hs2_sp : s2.reg 2#5 = s.reg 2#5 - 112#64 := (hs2_reg 2#5).trans hs1_sp
  have hs2_mem : s2.mem = memWrite64 s.mem (s.reg 2#5 - 112#64 + 16#64) (s.reg 1#5) := by
    rw [hs2_def]; dsimp only; rw [hs1_mem, hs1_sp, hs1_oth 1#5 (by decide)]
  have hs2_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s2.mem q = s.mem q := fun q hq => by
    rw [hs2_mem]; exact memWrite64_outside _ _ _ (hSpWin 2 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 2 (by decide) (by decide) q h))
  -- Step 2: sdsp s1(9), 24(sp) at 0x04 (k = 3)
  obtain ⟨m3, s3, hs3_val, hm3, hb3, ha3⟩ := hStepSdsp m2 s2 0x04 3#6 9#5 0xec26#16 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb2 ha2 hs2_pc hs2_sp
    (hCode_sp _ hs2_out) (by rw [hL 0x04 (by decide)]; exact ch_p2 p) (by decide) (dec_sdsp_24 m2 hb2)
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := memWrite64 s2.mem (s2.reg 2#5 + 24#64) (s2.reg 9#5) } := by rw [hs3_val]; rfl
  have hs3_pc : s3.pc = base + 0x06#64 := by rw [hs3_def]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, show (0x04#64 : Addr) + 2#64 = 0x06#64 from by decide]
  have hs3_reg : ∀ r, s3.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs3_def]; exact hs2_reg r
  have hs3_sp : s3.reg 2#5 = s.reg 2#5 - 112#64 := (hs3_reg 2#5).trans hs1_sp
  have hs3_mem : s3.mem = memWrite64 s2.mem (s.reg 2#5 - 112#64 + 24#64) (s.reg 9#5) := by
    rw [hs3_def]; dsimp only; rw [hs2_sp, hs2_reg 9#5, hs1_oth 9#5 (by decide)]
  have hs3_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s3.mem q = s.mem q := fun q hq => by
    rw [hs3_mem, memWrite64_outside _ _ _ (hSpWin 3 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 3 (by decide) (by decide) q h))]
    exact hs2_out q hq
  -- Step 3: sdsp s2(18), 32(sp) at 0x06 (k = 4)
  obtain ⟨m4, s4, hs4_val, hm4, hb4, ha4⟩ := hStepSdsp m3 s3 0x06 4#6 18#5 0xf04a#16 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb3 ha3 hs3_pc hs3_sp
    (hCode_sp _ hs3_out) (by rw [hL 0x06 (by decide)]; exact ch_p3 p) (by decide) (dec_sdsp_32 m3 hb3)
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := memWrite64 s3.mem (s3.reg 2#5 + 32#64) (s3.reg 18#5) } := by rw [hs4_val]; rfl
  have hs4_pc : s4.pc = base + 0x08#64 := by rw [hs4_def]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc, show (0x06#64 : Addr) + 2#64 = 0x08#64 from by decide]
  have hs4_reg : ∀ r, s4.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs4_def]; exact hs3_reg r
  have hs4_sp : s4.reg 2#5 = s.reg 2#5 - 112#64 := (hs4_reg 2#5).trans hs1_sp
  have hs4_mem : s4.mem = memWrite64 s3.mem (s.reg 2#5 - 112#64 + 32#64) (s.reg 18#5) := by
    rw [hs4_def]; dsimp only; rw [hs3_sp, hs3_reg 18#5, hs1_oth 18#5 (by decide)]
  have hs4_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s4.mem q = s.mem q := fun q hq => by
    rw [hs4_mem, memWrite64_outside _ _ _ (hSpWin 4 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 4 (by decide) (by decide) q h))]
    exact hs3_out q hq
  -- Step 4: sdsp s3(19), 40(sp) at 0x08 (k = 5)
  obtain ⟨m5, s5, hs5_val, hm5, hb5, ha5⟩ := hStepSdsp m4 s4 0x08 5#6 19#5 0xf44e#16 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb4 ha4 hs4_pc hs4_sp
    (hCode_sp _ hs4_out) (by rw [hL 0x08 (by decide)]; exact ch_p4 p) (by decide) (dec_sdsp_40 m4 hb4)
  have hs5_def : s5 = { cpuAdvance s4 2 with mem := memWrite64 s4.mem (s4.reg 2#5 + 40#64) (s4.reg 19#5) } := by rw [hs5_val]; rfl
  have hs5_pc : s5.pc = base + 0x0a#64 := by rw [hs5_def]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc, show (0x08#64 : Addr) + 2#64 = 0x0a#64 from by decide]
  have hs5_reg : ∀ r, s5.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs5_def]; exact hs4_reg r
  have hs5_sp : s5.reg 2#5 = s.reg 2#5 - 112#64 := (hs5_reg 2#5).trans hs1_sp
  have hs5_mem : s5.mem = memWrite64 s4.mem (s.reg 2#5 - 112#64 + 40#64) (s.reg 19#5) := by
    rw [hs5_def]; dsimp only; rw [hs4_sp, hs4_reg 19#5, hs1_oth 19#5 (by decide)]
  have hs5_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s5.mem q = s.mem q := fun q hq => by
    rw [hs5_mem, memWrite64_outside _ _ _ (hSpWin 5 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 5 (by decide) (by decide) q h))]
    exact hs4_out q hq
  -- Step 5: sdsp s4(20), 48(sp) at 0x0a (k = 6)
  obtain ⟨m6, s6, hs6_val, hm6, hb6, ha6⟩ := hStepSdsp m5 s5 0x0a 6#6 20#5 0xf852#16 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb5 ha5 hs5_pc hs5_sp
    (hCode_sp _ hs5_out) (by rw [hL 0x0a (by decide)]; exact ch_p5 p) (by decide) (dec_sdsp_48 m5 hb5)
  have hs6_def : s6 = { cpuAdvance s5 2 with mem := memWrite64 s5.mem (s5.reg 2#5 + 48#64) (s5.reg 20#5) } := by rw [hs6_val]; rfl
  have hs6_pc : s6.pc = base + 0x0c#64 := by rw [hs6_def]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, show (0x0a#64 : Addr) + 2#64 = 0x0c#64 from by decide]
  have hs6_reg : ∀ r, s6.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs6_def]; exact hs5_reg r
  have hs6_sp : s6.reg 2#5 = s.reg 2#5 - 112#64 := (hs6_reg 2#5).trans hs1_sp
  have hs6_mem : s6.mem = memWrite64 s5.mem (s.reg 2#5 - 112#64 + 48#64) (s.reg 20#5) := by
    rw [hs6_def]; dsimp only; rw [hs5_sp, hs5_reg 20#5, hs1_oth 20#5 (by decide)]
  have hs6_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s6.mem q = s.mem q := fun q hq => by
    rw [hs6_mem, memWrite64_outside _ _ _ (hSpWin 6 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 6 (by decide) (by decide) q h))]
    exact hs5_out q hq
  -- Step 6: sdsp s5(21), 56(sp) at 0x0c (k = 7)
  obtain ⟨m7, s7, hs7_val, hm7, hb7, ha7⟩ := hStepSdsp m6 s6 0x0c 7#6 21#5 0xfc56#16 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb6 ha6 hs6_pc hs6_sp
    (hCode_sp _ hs6_out) (by rw [hL 0x0c (by decide)]; exact ch_p6 p) (by decide) (dec_sdsp_56 m6 hb6)
  have hs7_def : s7 = { cpuAdvance s6 2 with mem := memWrite64 s6.mem (s6.reg 2#5 + 56#64) (s6.reg 21#5) } := by rw [hs7_val]; rfl
  have hs7_pc : s7.pc = base + 0x0e#64 := by rw [hs7_def]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc, show (0x0c#64 : Addr) + 2#64 = 0x0e#64 from by decide]
  have hs7_reg : ∀ r, s7.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs7_def]; exact hs6_reg r
  have hs7_sp : s7.reg 2#5 = s.reg 2#5 - 112#64 := (hs7_reg 2#5).trans hs1_sp
  have hs7_mem : s7.mem = memWrite64 s6.mem (s.reg 2#5 - 112#64 + 56#64) (s.reg 21#5) := by
    rw [hs7_def]; dsimp only; rw [hs6_sp, hs6_reg 21#5, hs1_oth 21#5 (by decide)]
  have hs7_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s7.mem q = s.mem q := fun q hq => by
    rw [hs7_mem, memWrite64_outside _ _ _ (hSpWin 7 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 7 (by decide) (by decide) q h))]
    exact hs6_out q hq
  -- Step 7: sdsp s6(22), 64(sp) at 0x0e (k = 8)
  obtain ⟨m8, s8, hs8_val, hm8, hb8, ha8⟩ := hStepSdsp m7 s7 0x0e 8#6 22#5 0xe0da#16 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb7 ha7 hs7_pc hs7_sp
    (hCode_sp _ hs7_out) (by rw [hL 0x0e (by decide)]; exact ch_p7 p) (by decide) (dec_sdsp_64 m7 hb7)
  have hs8_def : s8 = { cpuAdvance s7 2 with mem := memWrite64 s7.mem (s7.reg 2#5 + 64#64) (s7.reg 22#5) } := by rw [hs8_val]; rfl
  have hs8_pc : s8.pc = base + 0x10#64 := by rw [hs8_def]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc, show (0x0e#64 : Addr) + 2#64 = 0x10#64 from by decide]
  have hs8_reg : ∀ r, s8.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs8_def]; exact hs7_reg r
  have hs8_sp : s8.reg 2#5 = s.reg 2#5 - 112#64 := (hs8_reg 2#5).trans hs1_sp
  have hs8_mem : s8.mem = memWrite64 s7.mem (s.reg 2#5 - 112#64 + 64#64) (s.reg 22#5) := by
    rw [hs8_def]; dsimp only; rw [hs7_sp, hs7_reg 22#5, hs1_oth 22#5 (by decide)]
  have hs8_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s8.mem q = s.mem q := fun q hq => by
    rw [hs8_mem, memWrite64_outside _ _ _ (hSpWin 8 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 8 (by decide) (by decide) q h))]
    exact hs7_out q hq
  -- Step 8: sdsp s7(23), 72(sp) at 0x10 (k = 9)
  obtain ⟨m9, s9, hs9_val, hm9, hb9, ha9⟩ := hStepSdsp m8 s8 0x10 9#6 23#5 0xe4de#16 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb8 ha8 hs8_pc hs8_sp
    (hCode_sp _ hs8_out) (by rw [hL 0x10 (by decide)]; exact ch_p8 p) (by decide) (dec_sdsp_72 m8 hb8)
  have hs9_def : s9 = { cpuAdvance s8 2 with mem := memWrite64 s8.mem (s8.reg 2#5 + 72#64) (s8.reg 23#5) } := by rw [hs9_val]; rfl
  have hs9_pc : s9.pc = base + 0x12#64 := by rw [hs9_def]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc, show (0x10#64 : Addr) + 2#64 = 0x12#64 from by decide]
  have hs9_reg : ∀ r, s9.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs9_def]; exact hs8_reg r
  have hs9_sp : s9.reg 2#5 = s.reg 2#5 - 112#64 := (hs9_reg 2#5).trans hs1_sp
  have hs9_mem : s9.mem = memWrite64 s8.mem (s.reg 2#5 - 112#64 + 72#64) (s.reg 23#5) := by
    rw [hs9_def]; dsimp only; rw [hs8_sp, hs8_reg 23#5, hs1_oth 23#5 (by decide)]
  have hs9_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s9.mem q = s.mem q := fun q hq => by
    rw [hs9_mem, memWrite64_outside _ _ _ (hSpWin 9 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 9 (by decide) (by decide) q h))]
    exact hs8_out q hq
  -- Step 9: sdsp s8(24), 80(sp) at 0x12 (k = 10)
  obtain ⟨m10, s10, hs10_val, hm10, hb10, ha10⟩ := hStepSdsp m9 s9 0x12 10#6 24#5 0xe8e2#16 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb9 ha9 hs9_pc hs9_sp
    (hCode_sp _ hs9_out) (by rw [hL 0x12 (by decide)]; exact ch_p9 p) (by decide) (dec_sdsp_80 m9 hb9)
  have hs10_def : s10 = { cpuAdvance s9 2 with mem := memWrite64 s9.mem (s9.reg 2#5 + 80#64) (s9.reg 24#5) } := by rw [hs10_val]; rfl
  have hs10_pc : s10.pc = base + 0x14#64 := by rw [hs10_def]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc, show (0x12#64 : Addr) + 2#64 = 0x14#64 from by decide]
  have hs10_reg : ∀ r, s10.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs10_def]; exact hs9_reg r
  have hs10_sp : s10.reg 2#5 = s.reg 2#5 - 112#64 := (hs10_reg 2#5).trans hs1_sp
  have hs10_mem : s10.mem = memWrite64 s9.mem (s.reg 2#5 - 112#64 + 80#64) (s.reg 24#5) := by
    rw [hs10_def]; dsimp only; rw [hs9_sp, hs9_reg 24#5, hs1_oth 24#5 (by decide)]
  have hs10_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s10.mem q = s.mem q := fun q hq => by
    rw [hs10_mem, memWrite64_outside _ _ _ (hSpWin 10 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 10 (by decide) (by decide) q h))]
    exact hs9_out q hq
  -- Step 10: sdsp s9(25), 88(sp) at 0x14 (k = 11)
  obtain ⟨m11, s11, hs11_val, hm11, hb11, ha11⟩ := hStepSdsp m10 s10 0x14 11#6 25#5 0xece6#16 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb10 ha10 hs10_pc hs10_sp
    (hCode_sp _ hs10_out) (by rw [hL 0x14 (by decide)]; exact ch_p10 p) (by decide) (dec_sdsp_88 m10 hb10)
  have hs11_def : s11 = { cpuAdvance s10 2 with mem := memWrite64 s10.mem (s10.reg 2#5 + 88#64) (s10.reg 25#5) } := by rw [hs11_val]; rfl
  have hs11_pc : s11.pc = base + 0x16#64 := by rw [hs11_def]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc, show (0x14#64 : Addr) + 2#64 = 0x16#64 from by decide]
  have hs11_reg : ∀ r, s11.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs11_def]; exact hs10_reg r
  have hs11_sp : s11.reg 2#5 = s.reg 2#5 - 112#64 := (hs11_reg 2#5).trans hs1_sp
  have hs11_mem : s11.mem = memWrite64 s10.mem (s.reg 2#5 - 112#64 + 88#64) (s.reg 25#5) := by
    rw [hs11_def]; dsimp only; rw [hs10_sp, hs10_reg 25#5, hs1_oth 25#5 (by decide)]
  have hs11_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s11.mem q = s.mem q := fun q hq => by
    rw [hs11_mem, memWrite64_outside _ _ _ (hSpWin 11 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 11 (by decide) (by decide) q h))]
    exact hs10_out q hq
  -- Step 11: sdsp s10(26), 96(sp) at 0x16 (k = 12)
  obtain ⟨m12, s12, hs12_val, hm12, hb12, ha12⟩ := hStepSdsp m11 s11 0x16 12#6 26#5 0xf0ea#16 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb11 ha11 hs11_pc hs11_sp
    (hCode_sp _ hs11_out) (by rw [hL 0x16 (by decide)]; exact ch_p11 p) (by decide) (dec_sdsp_96 m11 hb11)
  have hs12_def : s12 = { cpuAdvance s11 2 with mem := memWrite64 s11.mem (s11.reg 2#5 + 96#64) (s11.reg 26#5) } := by rw [hs12_val]; rfl
  have hs12_pc : s12.pc = base + 0x18#64 := by rw [hs12_def]; dsimp only [cpuAdvance]; rw [hs11_pc, BitVec.add_assoc, show (0x16#64 : Addr) + 2#64 = 0x18#64 from by decide]
  have hs12_reg : ∀ r, s12.reg r = s1.reg r := fun r => by dsimp only [CPU.reg]; rw [hs12_def]; exact hs11_reg r
  have hs12_sp : s12.reg 2#5 = s.reg 2#5 - 112#64 := (hs12_reg 2#5).trans hs1_sp
  have hs12_mem : s12.mem = memWrite64 s11.mem (s.reg 2#5 - 112#64 + 96#64) (s.reg 26#5) := by
    rw [hs12_def]; dsimp only; rw [hs11_sp, hs11_reg 26#5, hs1_oth 26#5 (by decide)]
  have hs12_out : ∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → s12.mem q = s.mem q := fun q hq => by
    rw [hs12_mem, memWrite64_outside _ _ _ (hSpWin 12 (by decide) (by decide)).noWrap q (fun h => hq (hSlotIn112 12 (by decide) (by decide) q h))]
    exact hs11_out q hq
  -- Steps 12..15: 4 c.mv instructions
  obtain ⟨s13, hs13_val⟩ : ∃ s13, s13 = cpuStep s12 (iCmv 9#5 10#5) := ⟨_, rfl⟩
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_rvc_gpr m12 s12 hb12 ha12 base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x18 (by cases p <;> decide) hWinText hAlign (by decide)
    (by rw [hs12_pc]; exact hSpan 0x18 2 (by cases p <;> decide))
    (fun _ => by rw [hs12_pc]; exact hSpan 0x18 4 (by cases p <;> decide))
    (hCode_sp _ hs12_out) hs12_pc 0x84aa#16 (by rw [hL 0x18 (by decide)]; exact ch_p12 p) (by decide)
    (iCmv 9#5 10#5) (.Make_instruction_R (.RTYPE (.Regidx 10#5, zreg, .Regidx 9#5, .ADD)))
    9#5 (s12.reg 10#5) (dec_cmv_9_10 m12 hb12)
    (by dsimp only [executeSupported, executeScalar, iCmv]; rfl)
    (by
      have he := exec_RTYPE (setNextPC m12 (cpuAdvance s12 2).pc) s12 (ha12.regs.next _) 10#5 0#5 9#5 .ADD
      dsimp only at he; rw [show s12.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he; exact he)
    (hOk4 := by intro _; cases p <;> decide)
  have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 9#5 (s12.reg 10#5) := by rw [hs13_val]; rfl
  have ha13' : StateAgrees canRead m13 s13 := hs13_def.symm ▸ ha13
  have hs13_pc : s13.pc = base + 0x1a#64 := by
    rw [hs13_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs12_pc, BitVec.add_assoc, show (0x18#64 : Addr) + 2#64 = 0x1a#64 from by decide]
  have hs13_s1 : s13.reg 9#5 = s.reg 10#5 := by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs12_reg, hs1_oth 10#5 (by decide)]
  have hs13_oth : ∀ r, r ≠ 9#5 → s13.reg r = s12.reg r := fun r hr => by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_def]; rfl
  -- Step 13: c.mv s2(18), a1(11) at 0x1a
  obtain ⟨s14, hs14_val⟩ : ∃ s14, s14 = cpuStep s13 (iCmv 18#5 11#5) := ⟨_, rfl⟩
  obtain ⟨m14, hm14, hb14, ha14⟩ := step_rvc_gpr m13 s13 hb13 ha13' base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x1a (by cases p <;> decide) hWinText hAlign (by decide)
    (by rw [hs13_pc]; exact hSpan 0x1a 2 (by cases p <;> decide))
    (fun _ => by rw [hs13_pc]; exact hSpan 0x1a 4 (by cases p <;> decide))
    (hs13_mem ▸ hCode_sp _ hs12_out) hs13_pc 0x892e#16 (by rw [hL 0x1a (by decide)]; exact ch_p13 p) (by decide)
    (iCmv 18#5 11#5) (.Make_instruction_R (.RTYPE (.Regidx 11#5, zreg, .Regidx 18#5, .ADD)))
    18#5 (s13.reg 11#5) (dec_cmv_18_11 m13 hb13)
    (by dsimp only [executeSupported, executeScalar, iCmv]; rfl)
    (by
      have he := exec_RTYPE (setNextPC m13 (cpuAdvance s13 2).pc) s13 (ha13'.regs.next _) 11#5 0#5 18#5 .ADD
      dsimp only at he; rw [show s13.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he; exact he)
    (hOk4 := by intro _; cases p <;> decide)
  have hs14_def : s14 = cpuPut (cpuAdvance s13 2) 18#5 (s13.reg 11#5) := by rw [hs14_val]; rfl
  have ha14' : StateAgrees canRead m14 s14 := hs14_def.symm ▸ ha14
  have hs14_pc : s14.pc = base + 0x1c#64 := by
    rw [hs14_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs13_pc, BitVec.add_assoc, show (0x1a#64 : Addr) + 2#64 = 0x1c#64 from by decide]
  have hs14_s2 : s14.reg 18#5 = s.reg 11#5 := by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs13_oth 11#5 (by decide),
      hs12_reg, hs1_oth 11#5 (by decide)]
  have hs14_oth : ∀ r, r ≠ 18#5 → s14.reg r = s13.reg r := fun r hr => by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs14_mem : s14.mem = s12.mem := by rw [hs14_def]; exact hs13_mem
  -- Step 14: c.mv s3(19), a2(12) at 0x1c
  obtain ⟨s15, hs15_val⟩ : ∃ s15, s15 = cpuStep s14 (iCmv 19#5 12#5) := ⟨_, rfl⟩
  obtain ⟨m15, hm15, hb15, ha15⟩ := step_rvc_gpr m14 s14 hb14 ha14' base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x1c (by cases p <;> decide) hWinText hAlign (by decide)
    (by rw [hs14_pc]; exact hSpan 0x1c 2 (by cases p <;> decide))
    (fun _ => by rw [hs14_pc]; exact hSpan 0x1c 4 (by cases p <;> decide))
    (hs14_mem ▸ hCode_sp _ hs12_out) hs14_pc 0x89b2#16 (by rw [hL 0x1c (by decide)]; exact ch_p14 p) (by decide)
    (iCmv 19#5 12#5) (.Make_instruction_R (.RTYPE (.Regidx 12#5, zreg, .Regidx 19#5, .ADD)))
    19#5 (s14.reg 12#5) (dec_cmv_19_12 m14 hb14)
    (by dsimp only [executeSupported, executeScalar, iCmv]; rfl)
    (by
      have he := exec_RTYPE (setNextPC m14 (cpuAdvance s14 2).pc) s14 (ha14'.regs.next _) 12#5 0#5 19#5 .ADD
      dsimp only at he; rw [show s14.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he; exact he)
    (hOk4 := by intro _; cases p <;> decide)
  have hs15_def : s15 = cpuPut (cpuAdvance s14 2) 19#5 (s14.reg 12#5) := by rw [hs15_val]; rfl
  have ha15' : StateAgrees canRead m15 s15 := hs15_def.symm ▸ ha15
  have hs15_pc : s15.pc = base + 0x1e#64 := by
    rw [hs15_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs14_pc, BitVec.add_assoc, show (0x1c#64 : Addr) + 2#64 = 0x1e#64 from by decide]
  have hs15_s3 : s15.reg 19#5 = s.reg 12#5 := by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      hs14_oth 12#5 (by decide), hs13_oth 12#5 (by decide), hs12_reg, hs1_oth 12#5 (by decide)]
  have hs15_oth : ∀ r, r ≠ 19#5 → s15.reg r = s14.reg r := fun r hr => by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs15_mem : s15.mem = s12.mem := by rw [hs15_def]; exact hs14_mem
  -- Step 15: c.mv a1(11), sp(2) at 0x1e
  obtain ⟨s16, hs16_val⟩ : ∃ s16, s16 = cpuStep s15 (iCmv 11#5 2#5) := ⟨_, rfl⟩
  obtain ⟨m16, hm16, hb16, ha16⟩ := step_rvc_gpr m15 s15 hb15 ha15' base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x1e (by cases p <;> decide) hWinText hAlign (by decide)
    (by rw [hs15_pc]; exact hSpan 0x1e 2 (by cases p <;> decide))
    (fun _ => by rw [hs15_pc]; exact hSpan 0x1e 4 (by cases p <;> decide))
    (hs15_mem ▸ hCode_sp _ hs12_out) hs15_pc 0x858a#16 (by rw [hL 0x1e (by decide)]; exact ch_p15 p) (by decide)
    (iCmv 11#5 2#5) (.Make_instruction_R (.RTYPE (.Regidx 2#5, zreg, .Regidx 11#5, .ADD)))
    11#5 (s15.reg 2#5) (dec_cmv_11_2 m15 hb15)
    (by dsimp only [executeSupported, executeScalar, iCmv]; rfl)
    (by
      have he := exec_RTYPE (setNextPC m15 (cpuAdvance s15 2).pc) s15 (ha15'.regs.next _) 2#5 0#5 11#5 .ADD
      dsimp only at he; rw [show s15.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he; exact he)
    (hOk4 := by intro _; cases p <;> decide)
  have hs16_def : s16 = cpuPut (cpuAdvance s15 2) 11#5 (s15.reg 2#5) := by rw [hs16_val]; rfl
  have ha16' : StateAgrees canRead m16 s16 := hs16_def.symm ▸ ha16
  have hs16_pc : s16.pc = base + 0x20#64 := by
    rw [hs16_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs15_pc, BitVec.add_assoc, show (0x1e#64 : Addr) + 2#64 = 0x20#64 from by decide]
  have hs16_sp : s16.reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [hs16_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg,
      hs15_oth 2#5 (by decide), hs14_oth 2#5 (by decide), hs13_oth 2#5 (by decide), hs12_sp]
  have hs16_a1 : s16.reg 11#5 = s.reg 2#5 - 112#64 := by
    rw [hs16_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      hs15_oth 2#5 (by decide), hs14_oth 2#5 (by decide), hs13_oth 2#5 (by decide), hs12_sp]
  have hs16_oth : ∀ r, r ≠ 11#5 → s16.reg r = s15.reg r := fun r hr => by
    rw [hs16_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs16_mem : s16.mem = s12.mem := by rw [hs16_def]; exact hs15_mem
  -- Step 16: auipc ra(1), hi1 at 0x20
  obtain ⟨s17, hs17_val⟩ : ∃ s17, s17 = cpuStep s16 (iAuipc hi1) := ⟨_, rfl⟩
  obtain ⟨m17, hm17, hb17, ha17⟩ := step_base_auipc m16 s16 hb16 ha16' base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x20 (by cases p <;> decide) hWinText hAlign (by decide)
    (fun _ => by rw [hs16_pc]; exact hSpan 0x20 4 (by cases p <;> decide))
    (fun _ => by rw [hs16_pc]; exact hSpan 0x20 2 (by cases p <;> decide))
    (fun _ => by rw [hs16_pc, BitVec.add_assoc]; exact hSpan 0x22 2 (by cases p <;> decide))
    (hs16_mem ▸ hCode_sp _ hs12_out) hs16_pc hi1 rfl rfl rfl rfl
  have hs17_def : s17 = cpuPut (cpuAdvance s16 4) 1#5 (s16.pc + (hi1 +++ 0#12).signExtend 64) := by rw [hs17_val]; rfl
  have ha17' : StateAgrees canRead m17 s17 := hs17_def.symm ▸ ha17
  have hs17_pc : s17.pc = base + 0x24#64 := by
    rw [hs17_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hs16_pc, BitVec.add_assoc, show (0x20#64 : Addr) + 4#64 = 0x24#64 from by decide]
  have hs17_ra : s17.reg 1#5 = base + 0x20#64 + (hi1.signExtend 64 <<< 12) := by
    rw [hs17_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs16_pc,
      show (hi1 +++ 0#12).signExtend 64 = hi1.signExtend 64 <<< 12 from signExtend_auipc_shift hi1]
  have hs17_oth : ∀ r, r ≠ 1#5 → s17.reg r = s16.reg r := fun r hr => by
    rw [hs17_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs17_mem : s17.mem = s12.mem := by rw [hs17_def]; exact hs16_mem
  -- Step 17: jalr ra(1), lo1(ra) at 0x24 -> c1Base
  have hTgt1 : s17.reg 1#5 + lo1.signExtend 64 = c1Base := by rw [hs17_ra]; exact hCall1
  have hTgt1_2 : (s17.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [hTgt1]; exact hC1Align
  obtain ⟨s18, hs18_val⟩ : ∃ s18, s18 = cpuStep s17 (iJalr lo1) := ⟨_, rfl⟩
  obtain ⟨m18, hm18, hb18, ha18⟩ := step_base_jalr m17 s17 hb17 ha17' base (presetTextBytes p) (linkedByte p hi1 lo1)
    0x24 (by cases p <;> decide) hWinText hAlign (by decide)
    (fun _ => by rw [hs17_pc]; exact hSpan 0x24 4 (by cases p <;> decide))
    (fun _ => by rw [hs17_pc]; exact hSpan 0x24 2 (by cases p <;> decide))
    (fun _ => by rw [hs17_pc, BitVec.add_assoc]; exact hSpan 0x26 2 (by cases p <;> decide))
    (hs17_mem ▸ hCode_sp _ hs12_out) hs17_pc lo1 rfl rfl rfl rfl hTgt1_2
  have hs18_def : s18 = { cpuPut s17 1#5 (cpuAdvance s17 4).pc with
      pc := Sail.BitVec.update (s17.reg 1#5 + lo1.signExtend 64) 0 0#1 } := by rw [hs18_val]; rfl
  have hs18_pc : s18.pc = c1Base := by
    rw [hs18_def]; dsimp only
    rw [sail_update_even _ hTgt1_2, hTgt1]
  have hs18_cpu_eq : { cpuPut s17 1#5 (cpuAdvance s17 4).pc with pc := s17.reg 1#5 + lo1.signExtend 64 } = s18 := by
    rw [hs18_def, sail_update_even _ hTgt1_2]
  have ha18' : StateAgrees canRead m18 s18 := hs18_cpu_eq ▸ ha18
  have hs18_ra : s18.reg 1#5 = base + 0x28#64 := by
    rw [hs18_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; dsimp only [cpuAdvance]
    rw [hs17_pc, BitVec.add_assoc, show (0x24#64 : Addr) + 4#64 = 0x28#64 from by decide]
  have hs18_oth : ∀ r, r ≠ 1#5 → s18.reg r = s17.reg r := fun r hr => by
    rw [hs18_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr]
  have hs18_mem : s18.mem = s12.mem := by rw [hs18_def]; exact hs17_mem
  let evsP := [mkEvent s (iSubSp112), mkEvent s1 (iSdsp 2#6 1#5), mkEvent s2 (iSdsp 3#6 9#5),
    mkEvent s3 (iSdsp 4#6 18#5), mkEvent s4 (iSdsp 5#6 19#5), mkEvent s5 (iSdsp 6#6 20#5),
    mkEvent s6 (iSdsp 7#6 21#5), mkEvent s7 (iSdsp 8#6 22#5), mkEvent s8 (iSdsp 9#6 23#5),
    mkEvent s9 (iSdsp 10#6 24#5), mkEvent s10 (iSdsp 11#6 25#5), mkEvent s11 (iSdsp 12#6 26#5),
    mkEvent s12 (iCmv 9#5 10#5), mkEvent s13 (iCmv 18#5 11#5), mkEvent s14 (iCmv 19#5 12#5),
    mkEvent s15 (iCmv 11#5 2#5), mkEvent s16 (iAuipc hi1), mkEvent s17 (iJalr lo1)]
  have hLift : ∀ mPost sPost evsPost,
      SailDWalk canRead 1 m18 s18 mPost sPost evsPost →
      SailDWalk canRead 0 m s mPost sPost (evsP ++ evsPost) := fun mPost sPost evsPost hw =>
    SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
      SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2 (
      SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3 (
      SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4 (
      SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5 (
      SailDWalk.step (by rfl) (by rfl) hm6 hs6_val ha6 (
      SailDWalk.step (by rfl) (by rfl) hm7 hs7_val ha7 (
      SailDWalk.step (by rfl) (by rfl) hm8 hs8_val ha8 (
      SailDWalk.step (by rfl) (by rfl) hm9 hs9_val ha9 (
      SailDWalk.step (by rfl) (by rfl) hm10 hs10_val ha10 (
      SailDWalk.step (by rfl) (by rfl) hm11 hs11_val ha11 (
      SailDWalk.step (by rfl) (by rfl) hm12 hs12_val ha12 (
      SailDWalk.step (by rfl) (by rfl) hm13 hs13_val ha13' (
      SailDWalk.step (by rfl) (by rfl) hm14 hs14_val ha14' (
      SailDWalk.step (by rfl) (by rfl) hm15 hs15_val ha15' (
      SailDWalk.step (by rfl) (by rfl) hm16 hs16_val ha16' (
      SailDWalk.step (by rfl) (by rfl) hm17 hs17_val ha17' (
      SailDWalk.call (by rfl) hm18 hs18_val ha18' hw)))))))))))))))))
  have hSlotRead : ∀ (k : Nat) (hk1 : 2 ≤ k) (hk2 : k ≤ 12),
      read64Mem s12.mem (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) =
      s.reg (BitVec.ofNat 5 (if k = 2 then 1 else if k = 3 then 9 else k + 14)) := by
    have hf : ∀ j, 2 ≤ j → j ≤ 12 → Fits (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j)).toNat 8 :=
      fun j hj1 hj2 => (hSpWin j hj1 hj2).noWrap
    have hr12 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 96#64) = s.reg 26#5 := by
      rw [hs12_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 12 (by decide) (by decide))
    have hr11 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 88#64) = s.reg 25#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 11 (by decide) (by decide))
        (hDisjSlots 12 11 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 11 (by decide) (by decide))
    have hr10 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 80#64) = s.reg 24#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 10 (by decide) (by decide))
        (hDisjSlots 12 10 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 10 (by decide) (by decide))
        (hDisjSlots 11 10 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 10 (by decide) (by decide))
    have hr9 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 72#64) = s.reg 23#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 9 (by decide) (by decide))
        (hDisjSlots 12 9 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 9 (by decide) (by decide))
        (hDisjSlots 11 9 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 9 (by decide) (by decide))
        (hDisjSlots 10 9 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 9 (by decide) (by decide))
    have hr8 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 64#64) = s.reg 22#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 8 (by decide) (by decide))
        (hDisjSlots 12 8 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 8 (by decide) (by decide))
        (hDisjSlots 11 8 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 8 (by decide) (by decide))
        (hDisjSlots 10 8 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 8 (by decide) (by decide))
        (hDisjSlots 9 8 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 8 (by decide) (by decide))
    have hr7 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 56#64) = s.reg 21#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 7 (by decide) (by decide))
        (hDisjSlots 12 7 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 7 (by decide) (by decide))
        (hDisjSlots 11 7 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 7 (by decide) (by decide))
        (hDisjSlots 10 7 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 7 (by decide) (by decide))
        (hDisjSlots 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 8 (by decide) (by decide)) (hf 7 (by decide) (by decide))
        (hDisjSlots 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs7_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 7 (by decide) (by decide))
    have hr6 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 48#64) = s.reg 20#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 6 (by decide) (by decide))
        (hDisjSlots 12 6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 6 (by decide) (by decide))
        (hDisjSlots 11 6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 6 (by decide) (by decide))
        (hDisjSlots 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 6 (by decide) (by decide))
        (hDisjSlots 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 8 (by decide) (by decide)) (hf 6 (by decide) (by decide))
        (hDisjSlots 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs7_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 7 (by decide) (by decide)) (hf 6 (by decide) (by decide))
        (hDisjSlots 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs6_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 6 (by decide) (by decide))
    have hr5 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 40#64) = s.reg 19#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 12 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 11 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 10 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 8 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs7_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 7 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs6_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 6 (by decide) (by decide)) (hf 5 (by decide) (by decide))
        (hDisjSlots 6 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs5_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 5 (by decide) (by decide))
    have hr4 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 32#64) = s.reg 18#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 12 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 11 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 10 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 8 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs7_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 7 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs6_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 6 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs5_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 5 (by decide) (by decide)) (hf 4 (by decide) (by decide))
        (hDisjSlots 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs4_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 4 (by decide) (by decide))
    have hr3 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 24#64) = s.reg 9#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 12 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 11 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 10 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 9 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 8 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 8 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs7_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 7 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 7 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs6_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 6 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs5_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 5 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs4_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 4 (by decide) (by decide)) (hf 3 (by decide) (by decide))
        (hDisjSlots 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs3_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 3 (by decide) (by decide))
    have hr2 : read64Mem s12.mem (s.reg 2#5 - 112#64 + 16#64) = s.reg 1#5 := by
      rw [hs12_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 12 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 12 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs11_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 11 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 11 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs10_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 10 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 10 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs9_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 9 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 9 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs8_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 8 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 8 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs7_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 7 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 7 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs6_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 6 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs5_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 5 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs4_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 4 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs3_mem, read64Mem_memWrite64_outside _ _ _ _ (hf 3 (by decide) (by decide)) (hf 2 (by decide) (by decide))
        (hDisjSlots 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hs2_mem]; exact read64Mem_memWrite64_self _ _ _ (hf 2 (by decide) (by decide))
    intro k hk1 hk2
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2
    · exact hr3
    · exact hr4
    · exact hr5
    · exact hr6
    · exact hr7
    · exact hr8
    · exact hr9
    · exact hr10
    · exact hr11
    · exact hr12
  refine ⟨m18, s18, evsP, hLift, hb18, ha18', rfl, ?_, ?_, ?_, ?_, ?_, hs18_pc, hs18_ra, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [evsP, mkEvent, List.map_cons, List.map_nil, hPc, BitVec.add_zero, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc, hs8_pc, hs9_pc, hs10_pc, hs11_pc, hs12_pc, hs13_pc, hs14_pc, hs15_pc, hs16_pc, hs17_pc]
  · dsimp only [evsP, mkEvent, targetAt, iSubSp112, iSdsp, iCmv, iAuipc, iJalr]
    simp [hTgt1]; exact sail_update_even c1Base hC1Align
  · intro ev hev; simp only [evsP, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hs1_sp
    · exact Or.inr hs2_sp
    · exact Or.inr hs3_sp
    · exact Or.inr hs4_sp
    · exact Or.inr hs5_sp
    · exact Or.inr hs6_sp
    · exact Or.inr hs7_sp
    · exact Or.inr hs8_sp
    · exact Or.inr hs9_sp
    · exact Or.inr hs10_sp
    · exact Or.inr hs11_sp
    · exact Or.inr hs12_sp
    · exact Or.inr ((hs13_oth 2#5 (by decide)).trans hs12_sp)
    · exact Or.inr ((hs14_oth 2#5 (by decide)).trans ((hs13_oth 2#5 (by decide)).trans hs12_sp))
    · exact Or.inr ((hs15_oth 2#5 (by decide)).trans ((hs14_oth 2#5 (by decide)).trans ((hs13_oth 2#5 (by decide)).trans hs12_sp)))
    · exact Or.inr hs16_sp
    · exact Or.inr ((hs17_oth 2#5 (by decide)).trans hs16_sp)
  · dsimp only [evsP, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      iSubSp112, iSdsp, iCmv, iAuipc, iJalr]; simp
  · dsimp only [evsP, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      iSubSp112, iSdsp, iCmv, iAuipc, iJalr, prologueWrites]
    simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp]
  · rw [hs18_oth 2#5 (by decide), hs17_oth 2#5 (by decide), hs16_sp]
  · rw [hs18_oth 9#5 (by decide), hs17_oth 9#5 (by decide), hs16_oth 9#5 (by decide), hs15_oth 9#5 (by decide),
      hs14_oth 9#5 (by decide), hs13_s1]
  · rw [hs18_oth 10#5 (by decide), hs17_oth 10#5 (by decide), hs16_oth 10#5 (by decide), hs15_oth 10#5 (by decide),
      hs14_oth 10#5 (by decide), hs13_oth 10#5 (by decide), hs12_reg, hs1_oth 10#5 (by decide)]
  · rw [hs18_oth 11#5 (by decide), hs17_oth 11#5 (by decide), hs16_a1]
  · rw [hs18_oth 18#5 (by decide), hs17_oth 18#5 (by decide), hs16_oth 18#5 (by decide), hs15_oth 18#5 (by decide), hs14_s2]
  · rw [hs18_oth 19#5 (by decide), hs17_oth 19#5 (by decide), hs16_oth 19#5 (by decide), hs15_s3]
  · intro r hr
    have hne : BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 2#5 ∧ BitVec.ofNat 5 r ≠ 9#5 ∧
        BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 18#5 ∧ BitVec.ofNat 5 r ≠ 19#5 := by
      rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    rw [hs18_oth _ hne.1, hs17_oth _ hne.1, hs16_oth _ hne.2.2.2.1, hs15_oth _ hne.2.2.2.2.2,
      hs14_oth _ hne.2.2.2.2.1, hs13_oth _ hne.2.2.1, hs12_reg, hs1_oth _ hne.2.1]
  · exact fun q hq => hs18_mem ▸ hs12_out q hq
  · rw [hs18_mem]; exact hSlotRead 2 (by decide) (by decide)
  · intro k r hkr; rw [hs18_mem]
    rcases (by simpa using hkr : (k = 3 ∧ r = 9) ∨ (k = 4 ∧ r = 18) ∨ (k = 5 ∧ r = 19) ∨ (k = 6 ∧ r = 20) ∨
      (k = 7 ∧ r = 21) ∨ (k = 8 ∧ r = 22) ∨ (k = 9 ∧ r = 23) ∨ (k = 10 ∧ r = 24) ∨ (k = 11 ∧ r = 25) ∨ (k = 12 ∧ r = 26)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact hSlotRead _ (by decide) (by decide)

private theorem ramWindow_8_of_canRead {canRead : Addr → Nat → Bool}
    (hRam1 : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (b : Addr) (hFit : Fits b.toNat 8)
    (hCR : ∀ j < 8, canRead (b + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow b 8 := by
  have h0 := hRam1 b (by simpa [BitVec.add_zero] using hCR 0 (by omega))
  have h7 := hRam1 (b + 7#64) (hCR 7 (by omega))
  unfold Fits at hFit
  have hb7 : (b + 7#64).toNat = b.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨h0.1, by have := h7.2; omega⟩

def loadsPCs (base : Addr) (p : Preset) : List Addr :=
  (match p with
        | .mainnet => [base + 46#64, base + 50#64, base + 54#64, base + 56#64, base + 60#64, base + 64#64, base + 68#64, base + 70#64]
        | .minimal => [base + 46#64, base + 48#64, base + 52#64, base + 54#64, base + 58#64, base + 60#64, base + 64#64, base + 66#64])

set_option maxHeartbeats 2400000 in
private theorem eval_preset_loads {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (mRef : Lantern.Reference.Memory) (a : Args) (hp : a.preset = p)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hRam1 : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hWin : RAMWindow base (fetchTextBytes p)) (hAlign : base.toNat % 4 = 0)
    (hCR : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hCode : ∀ i < presetTextBytes p, s.mem (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i)
    (hPc : s.pc = base + 0x2e#64)
    (hS1 : s.reg 9#5 = addr a.state)
    (hStFit : Fits a.state (beaconStateMinBytes p)) (hStAlign : a.state % 8 = 0)
    (hStCR : ∀ q, Within a.state (beaconStateMinBytes p) q → canRead q 1 = true)
    (hStAgree : ∀ q, Within a.state (beaconStateMinBytes p) q → s.mem q = mRef q) :
    ∃ m' s' evs,
      (∀ mPost sPost evsPost,
        SailDWalk canRead 0 m' s' mPost sPost evsPost →
        SailDWalk canRead 0 m s mPost sPost (evs ++ evsPost)) ∧
      ScalarBoard m' ∧ StateAgrees canRead m' s' ∧
      evs.length = 8 ∧
      evs.map Event.pc = loadsPCs base p ∧
      evs.filterMap Event.target = [] ∧
      (∀ ev ∈ evs, ev.sp = s.reg 2#5) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == false) =
        [⟨false, addr (a.state + validatorsCountOffset p), 8⟩,
         ⟨false, addr (a.state + validatorsOffset p), 8⟩] ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == true) = [] ∧
      s'.pc = base + BitVec.ofNat 64 (postOff p) ∧
      s'.reg 10#5 = BitVec.ofNat 64 (validatorsPartOffset mRef a) ∧
      s'.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) ∧
      (∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 17#5 → s'.reg r = s.reg r) ∧
      s'.mem = s.mem := by
  have hWinText : RAMWindow base (presetTextBytes p) := by
    simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes p) (by cases p <;> decide)
  have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes p → canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
      have := hWin.noWrap; unfold Fits at this
      have hft : fetchTextBytes p ≤ 232 := by cases p <;> decide
      have hoff64 : off + j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt (by omega)]; omega
  have hL : ∀ off, 0x28 ≤ off →
      (linkedByte p hi1 lo1 (off + 1)).append (linkedByte p hi1 lo1 off) = rHalf p off := fun off h1 =>
    lHalf_eq_rHalf p hi1 lo1 off (.inr h1)
  have hVcLe : validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by cases p <;> decide
  have hVoLe : validatorsOffset p + 8 ≤ beaconStateMinBytes p := by cases p <;> decide
  have hVcFit : Fits (addr (a.state + validatorsCountOffset p)).toNat 8 := by
    unfold Fits at hStFit ⊢; simp only [Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.state + validatorsCountOffset p < 2 ^ 64)]; omega
  have hVoFit : Fits (addr (a.state + validatorsOffset p)).toNat 8 := by
    unfold Fits at hStFit ⊢; simp only [Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.state + validatorsOffset p < 2 ^ 64)]; omega
  have hVcWin : RAMWindow (addr (a.state + validatorsCountOffset p)) 8 :=
    ramWindow_8_of_canRead hRam1 _ hVcFit (fun j hj => hStCR _ (by
      unfold Within Lantern.Reference.addr; unfold Fits at hStFit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have hVoWin : RAMWindow (addr (a.state + validatorsOffset p)) 8 :=
    ramWindow_8_of_canRead hRam1 _ hVoFit (fun j hj => hStCR _ (by
      unfold Within Lantern.Reference.addr; unfold Fits at hStFit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have hVcAlign : (addr (a.state + validatorsCountOffset p)).toNat % 8 = 0 := by
    have hlt : a.state + validatorsCountOffset p < 2 ^ 64 := by unfold Fits at hStFit; omega
    simp only [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have : validatorsCountOffset p % 8 = 0 := by cases p <;> decide
    omega
  have hVoAlign : (addr (a.state + validatorsOffset p)).toNat % 8 = 0 := by
    have hlt : a.state + validatorsOffset p < 2 ^ 64 := by unfold Fits at hStFit; omega
    simp only [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have : validatorsOffset p % 8 = 0 := by cases p <;> decide
    omega
  have hVcSpan : canReadSpan canRead (addr (a.state + validatorsCountOffset p)) 8 = true :=
    canReadSpan_of_forall _ 8 (fun j hj => hStCR _ (by
      unfold Within Lantern.Reference.addr; unfold Fits at hStFit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have hVoSpan : canReadSpan canRead (addr (a.state + validatorsOffset p)) 8 = true :=
    canReadSpan_of_forall _ 8 (fun j hj => hStCR _ (by
      unfold Within Lantern.Reference.addr; unfold Fits at hStFit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have hVcVal : read64Mem s.mem (addr (a.state + validatorsCountOffset p)) = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [read64Mem_eq_of_agree s.mem mRef _ (by unfold Fits at hStFit ⊢; omega) (fun q hq => hStAgree q (by
      unfold Within at hq ⊢; omega))]
    simp only [validatorsCount, validatorsCountAt, hp]
  have hVoVal : read64Mem s.mem (addr (a.state + validatorsOffset p)) = BitVec.ofNat 64 (validatorsPartOffset mRef a) := by
    rw [read64Mem_eq_of_agree s.mem mRef _ (by unfold Fits at hStFit ⊢; omega) (fun q hq => hStAgree q (by
      unfold Within at hq ⊢; omega))]
    simp only [validatorsPartOffset, validatorsPartOffsetAt, hp]
  cases p
  · -- mainnet: 0x2e..0x4a
    -- 0x2e: lui a7(17), 0x80
    obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s (iLui 0x80#20 17#5) := ⟨_, rfl⟩
    have ⟨hb0_0, hb0_1, hb0_2, hb0_3⟩ := linkedByte_of_rWord .mainnet hi1 lo1 0x2e (by decide) 0x000808b7#32 mw_2e
    obtain ⟨m1, hm1, hb1, ha1⟩ := step_base_gpr m s hBoard hAgree base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x2e (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hPc]; exact hSpan 0x2e 4 (by decide))
      (fun _ => by rw [hPc]; exact hSpan 0x2e 2 (by decide))
      (fun _ => by rw [hPc, BitVec.add_assoc]; exact hSpan 0x30 2 (by decide))
      hCode hPc 0x000808b7#32 hb0_0 hb0_1 hb0_2 hb0_3 (by decide)
      (iLui 0x80#20 17#5) (dec_lui80 m hBoard) 17#5 (((0x80#20 : BitVec 20) +++ 0#12).signExtend 64)
      (exec_UTYPE_LUI (setNextPC m (cpuAdvance s 4).pc) 0x80#20 17#5)
    have hs1_def : s1 = cpuPut (cpuAdvance s 4) 17#5 (((0x80#20 : BitVec 20) +++ 0#12).signExtend 64) := by rw [hs1_val]; rfl
    have ha1' : StateAgrees canRead m1 s1 := hs1_def.symm ▸ ha1
    have hs1_pc : s1.pc = base + 0x32#64 := by
      rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hPc, BitVec.add_assoc, show (0x2e#64 : Addr) + 4#64 = 0x32#64 from by decide]
    have hs1_17 : s1.reg 17#5 = 0x80000#64 := by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; decide
    have hs1_oth : ∀ r, r ≠ 17#5 → s1.reg r = s.reg r := fun r hr => by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
    -- 0x32: addi a7, a7, 0x130
    obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x130#12 17#5 17#5) := ⟨_, rfl⟩
    have ⟨hb1_0, hb1_1, hb1_2, hb1_3⟩ := linkedByte_of_rWord .mainnet hi1 lo1 0x32 (by decide) 0x13088893#32 mw_32
    obtain ⟨m2, hm2, hb2, ha2⟩ := step_base_gpr m1 s1 hb1 ha1' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x32 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs1_pc]; exact hSpan 0x32 4 (by decide))
      (fun _ => by rw [hs1_pc]; exact hSpan 0x32 2 (by decide))
      (fun _ => by rw [hs1_pc, BitVec.add_assoc]; exact hSpan 0x34 2 (by decide))
      (hs1_mem ▸ hCode) hs1_pc 0x13088893#32 hb1_0 hb1_1 hb1_2 hb1_3 (by decide)
      (iAddi 0x130#12 17#5 17#5) (dec_addi_130 m1 hb1) 17#5 (s1.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64)
      (exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _) 0x130#12 17#5 17#5 .ADDI)
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 17#5 (s1.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by rw [hs2_val]; rfl
    have ha2' : StateAgrees canRead m2 s2 := hs2_def.symm ▸ ha2
    have hs2_pc : s2.pc = base + 0x36#64 := by
      rw [hs2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs1_pc, BitVec.add_assoc, show (0x32#64 : Addr) + 4#64 = 0x36#64 from by decide]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_17]; decide
    have hs2_oth : ∀ r, r ≠ 17#5 → s2.reg r = s.reg r := fun r hr => by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs1_oth r hr]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; exact hs1_mem
    -- 0x36: c.add a7, s1(9)
    obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 17#5 9#5) := ⟨_, rfl⟩
    obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_gpr m2 s2 hb2 ha2' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x36 (by decide) hWinText hAlign (by decide)
      (by rw [hs2_pc]; exact hSpan 0x36 2 (by decide))
      (fun _ => by rw [hs2_pc]; exact hSpan 0x36 4 (by decide))
      (hs2_mem ▸ hCode) hs2_pc 0x98a6#16 (by rw [hL 0x36 (by decide)]; exact mh_36) (by decide)
      (iCadd 17#5 9#5) (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 17#5, .Regidx 17#5, .ADD)))
      17#5 (s2.reg 17#5 + s2.reg 9#5) (dec_cadd_17_9 m2 hb2)
      (by dsimp only [executeSupported, executeScalar, iCadd]; rfl)
      (by
        have he := exec_RTYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (ha2'.regs.next _) 9#5 17#5 17#5 .ADD
        dsimp only at he; exact he)
      (hOk4 := by intro _; decide)
    have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 17#5 (s2.reg 17#5 + s2.reg 9#5) := by rw [hs3_val]; rfl
    have ha3' : StateAgrees canRead m3 s3 := hs3_def.symm ▸ ha3
    have hs3_pc : s3.pc = base + 0x38#64 := by
      rw [hs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs2_pc, BitVec.add_assoc, show (0x36#64 : Addr) + 2#64 = 0x38#64 from by decide]
    have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset .mainnet) := by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs2_17, hs2_oth 9#5 (by decide), hS1,
        BitVec.add_comm, addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hs3_oth : ∀ r, r ≠ 17#5 → s3.reg r = s.reg r := fun r hr => by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs2_oth r hr]
    have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; exact hs2_mem
    -- 0x38: ld a1(11), 0(a7)
    obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 (iLd 0#12 17#5 11#5) := ⟨_, rfl⟩
    have ⟨hb3_0, hb3_1, hb3_2, hb3_3⟩ := linkedByte_of_rWord .mainnet hi1 lo1 0x38 (by decide) 0x0008b583#32 mw_38
    have hEa3 : s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset .mainnet) := by
      rw [hs3_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    obtain ⟨m4, hm4, hb4, ha4⟩ := step_base_load8 m3 s3 hb3 ha3' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x38 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs3_pc]; exact hSpan 0x38 4 (by decide))
      (fun _ => by rw [hs3_pc]; exact hSpan 0x38 2 (by decide))
      (fun _ => by rw [hs3_pc, BitVec.add_assoc]; exact hSpan 0x3a 2 (by decide))
      (hs3_mem ▸ hCode) hs3_pc 0x0008b583#32 hb3_0 hb3_1 hb3_2 hb3_3 (by decide)
      0#12 17#5 11#5 (dec_ld_0_17_11 m3 hb3) (hEa3 ▸ hVcWin) (hEa3 ▸ hVcAlign) (hEa3 ▸ hVcSpan)
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 11#5 (read64Mem s3.mem (s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
      rw [hs4_val]; rfl
    have ha4' : StateAgrees canRead m4 s4 := hs4_def.symm ▸ ha4
    have hs4_pc : s4.pc = base + 0x3c#64 := by
      rw [hs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs3_pc, BitVec.add_assoc, show (0x38#64 : Addr) + 4#64 = 0x3c#64 from by decide]
    have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa3, hs3_mem]; exact hVcVal
    have hs4_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s4.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr11, cpuAdvance_reg, hs3_oth r hr17]
    have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; exact hs3_mem
    -- 0x3c: lui a7, 0x80
    obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (iLui 0x80#20 17#5) := ⟨_, rfl⟩
    have ⟨hb4_0, hb4_1, hb4_2, hb4_3⟩ := linkedByte_of_rWord .mainnet hi1 lo1 0x3c (by decide) 0x000808b7#32 mw_3c
    obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_gpr m4 s4 hb4 ha4' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x3c (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs4_pc]; exact hSpan 0x3c 4 (by decide))
      (fun _ => by rw [hs4_pc]; exact hSpan 0x3c 2 (by decide))
      (fun _ => by rw [hs4_pc, BitVec.add_assoc]; exact hSpan 0x3e 2 (by decide))
      (hs4_mem ▸ hCode) hs4_pc 0x000808b7#32 hb4_0 hb4_1 hb4_2 hb4_3 (by decide)
      (iLui 0x80#20 17#5) (dec_lui80 m4 hb4) 17#5 (((0x80#20 : BitVec 20) +++ 0#12).signExtend 64)
      (exec_UTYPE_LUI (setNextPC m4 (cpuAdvance s4 4).pc) 0x80#20 17#5)
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 17#5 (((0x80#20 : BitVec 20) +++ 0#12).signExtend 64) := by rw [hs5_val]; rfl
    have ha5' : StateAgrees canRead m5 s5 := hs5_def.symm ▸ ha5
    have hs5_pc : s5.pc = base + 0x40#64 := by
      rw [hs5_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs4_pc, BitVec.add_assoc, show (0x3c#64 : Addr) + 4#64 = 0x40#64 from by decide]
    have hs5_17 : s5.reg 17#5 = 0x80000#64 := by
      rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; decide
    have hs5_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s5.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr17, cpuAdvance_reg, hs4_oth r hr11 hr17]
    have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_11]
    have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; exact hs4_mem
    -- 0x40: addi a7, a7, 0x128
    obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (iAddi 0x128#12 17#5 17#5) := ⟨_, rfl⟩
    have ⟨hb5_0, hb5_1, hb5_2, hb5_3⟩ := linkedByte_of_rWord .mainnet hi1 lo1 0x40 (by decide) 0x12888893#32 mw_40
    obtain ⟨m6, hm6, hb6, ha6⟩ := step_base_gpr m5 s5 hb5 ha5' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x40 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs5_pc]; exact hSpan 0x40 4 (by decide))
      (fun _ => by rw [hs5_pc]; exact hSpan 0x40 2 (by decide))
      (fun _ => by rw [hs5_pc, BitVec.add_assoc]; exact hSpan 0x42 2 (by decide))
      (hs5_mem ▸ hCode) hs5_pc 0x12888893#32 hb5_0 hb5_1 hb5_2 hb5_3 (by decide)
      (iAddi 0x128#12 17#5 17#5) (dec_addi_128 m5 hb5) 17#5 (s5.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64)
      (exec_ITYPE (setNextPC m5 (cpuAdvance s5 4).pc) s5 (ha5'.regs.next _) 0x128#12 17#5 17#5 .ADDI)
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 17#5 (s5.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by rw [hs6_val]; rfl
    have ha6' : StateAgrees canRead m6 s6 := hs6_def.symm ▸ ha6
    have hs6_pc : s6.pc = base + 0x44#64 := by
      rw [hs6_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs5_pc, BitVec.add_assoc, show (0x40#64 : Addr) + 4#64 = 0x44#64 from by decide]
    have hs6_17 : s6.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs5_17]; decide
    have hs6_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s6.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr17, cpuAdvance_reg, hs5_oth r hr11 hr17]
    have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_11]
    have hs6_mem : s6.mem = s.mem := by rw [hs6_def]; exact hs5_mem
    -- 0x44: c.add a7, s1(9)
    obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep s6 (iCadd 17#5 9#5) := ⟨_, rfl⟩
    obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr m6 s6 hb6 ha6' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x44 (by decide) hWinText hAlign (by decide)
      (by rw [hs6_pc]; exact hSpan 0x44 2 (by decide))
      (fun _ => by rw [hs6_pc]; exact hSpan 0x44 4 (by decide))
      (hs6_mem ▸ hCode) hs6_pc 0x98a6#16 (by rw [hL 0x44 (by decide)]; exact mh_44) (by decide)
      (iCadd 17#5 9#5) (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 17#5, .Regidx 17#5, .ADD)))
      17#5 (s6.reg 17#5 + s6.reg 9#5) (dec_cadd_17_9 m6 hb6)
      (by dsimp only [executeSupported, executeScalar, iCadd]; rfl)
      (by
        have he := exec_RTYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (ha6'.regs.next _) 9#5 17#5 17#5 .ADD
        dsimp only at he; exact he)
      (hOk4 := by intro _; decide)
    have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 17#5 (s6.reg 17#5 + s6.reg 9#5) := by rw [hs7_val]; rfl
    have ha7' : StateAgrees canRead m7 s7 := hs7_def.symm ▸ ha7
    have hs7_pc : s7.pc = base + 0x46#64 := by
      rw [hs7_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs6_pc, BitVec.add_assoc, show (0x44#64 : Addr) + 2#64 = 0x46#64 from by decide]
    have hs7_17 : s7.reg 17#5 = addr (a.state + validatorsOffset .mainnet) := by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs6_17,
        hs6_oth 9#5 (by decide) (by decide), hS1, BitVec.add_comm, addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hs7_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s7.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr17, cpuAdvance_reg, hs6_oth r hr11 hr17]
    have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_11]
    have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; exact hs6_mem
    -- 0x46: ld a0(10), 0(a7)
    obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 (iLd 0#12 17#5 10#5) := ⟨_, rfl⟩
    have ⟨hb7_0, hb7_1, hb7_2, hb7_3⟩ := linkedByte_of_rWord .mainnet hi1 lo1 0x46 (by decide) 0x0008b503#32 mw_46
    have hEa7 : s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset .mainnet) := by
      rw [hs7_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    obtain ⟨m8, hm8, hb8, ha8⟩ := step_base_load8 m7 s7 hb7 ha7' base (presetTextBytes .mainnet) (linkedByte .mainnet hi1 lo1)
      0x46 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs7_pc]; exact hSpan 0x46 4 (by decide))
      (fun _ => by rw [hs7_pc]; exact hSpan 0x46 2 (by decide))
      (fun _ => by rw [hs7_pc, BitVec.add_assoc]; exact hSpan 0x48 2 (by decide))
      (hs7_mem ▸ hCode) hs7_pc 0x0008b503#32 hb7_0 hb7_1 hb7_2 hb7_3 (by decide)
      0#12 17#5 10#5 (dec_ld_0_17_10 m7 hb7) (hEa7 ▸ hVoWin) (hEa7 ▸ hVoAlign) (hEa7 ▸ hVoSpan)
    have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 10#5 (read64Mem s7.mem (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
      rw [hs8_val]; rfl
    have ha8' : StateAgrees canRead m8 s8 := hs8_def.symm ▸ ha8
    have hs8_pc : s8.pc = base + BitVec.ofNat 64 (postOff .mainnet) := by
      rw [hs8_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs8_10 : s8.reg 10#5 = BitVec.ofNat 64 (validatorsPartOffset mRef a) := by
      rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa7, hs7_mem]; exact hVoVal
    have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_11]
    have hs8_oth : ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 17#5 → s8.reg r = s.reg r := fun r hr10 hr11 hr17 => by
      rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr10, cpuAdvance_reg, hs7_oth r hr11 hr17]
    have hs8_mem : s8.mem = s.mem := by rw [hs8_def]; exact hs7_mem
    let evs := [mkEvent s (iLui 0x80#20 17#5), mkEvent s1 (iAddi 0x130#12 17#5 17#5),
      mkEvent s2 (iCadd 17#5 9#5), mkEvent s3 (iLd 0#12 17#5 11#5),
      mkEvent s4 (iLui 0x80#20 17#5), mkEvent s5 (iAddi 0x128#12 17#5 17#5),
      mkEvent s6 (iCadd 17#5 9#5), mkEvent s7 (iLd 0#12 17#5 10#5)]
    have hLift : ∀ mPost sPost evsPost, SailDWalk canRead 0 m8 s8 mPost sPost evsPost →
        SailDWalk canRead 0 m s mPost sPost (evs ++ evsPost) := fun mPost sPost evsPost hw =>
      SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
        SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
        SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
        SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
        SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' (
        SailDWalk.step (by rfl) (by rfl) hm6 hs6_val ha6' (
        SailDWalk.step (by rfl) (by rfl) hm7 hs7_val ha7' (
        SailDWalk.step (by rfl) (by rfl) hm8 hs8_val ha8' hw)))))))
    refine ⟨m8, s8, evs, hLift, hb8, ha8', rfl, ?_, ?_, ?_, ?_, ?_, hs8_pc, hs8_10, hs8_11, hs8_oth, hs8_mem⟩
    · simp only [loadsPCs, evs, mkEvent, List.map_cons, List.map_nil, hPc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc]
    · dsimp only [evs, mkEvent, targetAt, iLui, iAddi, iCadd, iLd]; simp
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rfl
      · exact hs1_oth 2#5 (by decide)
      · exact hs2_oth 2#5 (by decide)
      · exact hs3_oth 2#5 (by decide)
      · exact hs4_oth 2#5 (by decide) (by decide)
      · exact hs5_oth 2#5 (by decide) (by decide)
      · exact hs6_oth 2#5 (by decide) (by decide)
      · exact hs7_oth 2#5 (by decide) (by decide)
    · dsimp only [evs, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iLui, iAddi, iCadd, iLd]
      simp [hs3_17, hs7_17]
    · dsimp only [evs, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iLui, iAddi, iCadd, iLd]; simp
  · -- minimal: 0x2e..0x46
    -- 0x2e: c.lui a7(17), 1
    obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s iClui1 := ⟨_, rfl⟩
    obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m s hBoard hAgree base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x2e (by decide) hWinText hAlign (by decide)
      (by rw [hPc]; exact hSpan 0x2e 2 (by decide))
      (fun _ => by rw [hPc]; exact hSpan 0x2e 4 (by decide))
      hCode hPc 0x6885#16 (by rw [hL 0x2e (by decide)]; exact nh_2e) (by decide)
      iClui1 (.Make_instruction_U (.UTYPE (1#20, .Regidx 17#5, .LUI))) 17#5 0x1000#64 (dec_clui1 m hBoard)
      (by dsimp only [executeSupported, executeScalar, iClui1]; rfl)
      (by
        have he := exec_UTYPE_LUI (setNextPC m (cpuAdvance s 2).pc) 1#20 17#5
        rw [show ((1#20 : BitVec 20) +++ 0#12).signExtend 64 = 0x1000#64 from by decide] at he; exact he)
    have hs1_def : s1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := by rw [hs1_val]; rfl
    have ha1' : StateAgrees canRead m1 s1 := hs1_def.symm ▸ ha1
    have hs1_pc : s1.pc = base + 0x30#64 := by
      rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hPc, BitVec.add_assoc, show (0x2e#64 : Addr) + 2#64 = 0x30#64 from by decide]
    have hs1_17 : s1.reg 17#5 = 0x1000#64 := by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    have hs1_oth : ∀ r, r ≠ 17#5 → s1.reg r = s.reg r := fun r hr => by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
    -- 0x30: addi a7, a7, 0x130
    obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x130#12 17#5 17#5) := ⟨_, rfl⟩
    have ⟨hb1_0, hb1_1, hb1_2, hb1_3⟩ := linkedByte_of_rWord .minimal hi1 lo1 0x30 (by decide) 0x13088893#32 nw_30
    obtain ⟨m2, hm2, hb2, ha2⟩ := step_base_gpr m1 s1 hb1 ha1' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x30 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs1_pc]; exact hSpan 0x30 4 (by decide))
      (fun _ => by rw [hs1_pc]; exact hSpan 0x30 2 (by decide))
      (fun _ => by rw [hs1_pc, BitVec.add_assoc]; exact hSpan 0x32 2 (by decide))
      (hs1_mem ▸ hCode) hs1_pc 0x13088893#32 hb1_0 hb1_1 hb1_2 hb1_3 (by decide)
      (iAddi 0x130#12 17#5 17#5) (dec_addi_130 m1 hb1) 17#5 (s1.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64)
      (exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _) 0x130#12 17#5 17#5 .ADDI)
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 17#5 (s1.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by rw [hs2_val]; rfl
    have ha2' : StateAgrees canRead m2 s2 := hs2_def.symm ▸ ha2
    have hs2_pc : s2.pc = base + 0x34#64 := by
      rw [hs2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs1_pc, BitVec.add_assoc, show (0x30#64 : Addr) + 4#64 = 0x34#64 from by decide]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .minimal) := by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_17]; decide
    have hs2_oth : ∀ r, r ≠ 17#5 → s2.reg r = s.reg r := fun r hr => by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs1_oth r hr]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; exact hs1_mem
    -- 0x34: c.add a7, s1(9)
    obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 17#5 9#5) := ⟨_, rfl⟩
    obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_gpr m2 s2 hb2 ha2' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x34 (by decide) hWinText hAlign (by decide)
      (by rw [hs2_pc]; exact hSpan 0x34 2 (by decide))
      (fun _ => by rw [hs2_pc]; exact hSpan 0x34 4 (by decide))
      (hs2_mem ▸ hCode) hs2_pc 0x98a6#16 (by rw [hL 0x34 (by decide)]; exact nh_34) (by decide)
      (iCadd 17#5 9#5) (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 17#5, .Regidx 17#5, .ADD)))
      17#5 (s2.reg 17#5 + s2.reg 9#5) (dec_cadd_17_9 m2 hb2)
      (by dsimp only [executeSupported, executeScalar, iCadd]; rfl)
      (by
        have he := exec_RTYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (ha2'.regs.next _) 9#5 17#5 17#5 .ADD
        dsimp only at he; exact he)
      (hOk4 := by intro _; decide)
    have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 17#5 (s2.reg 17#5 + s2.reg 9#5) := by rw [hs3_val]; rfl
    have ha3' : StateAgrees canRead m3 s3 := hs3_def.symm ▸ ha3
    have hs3_pc : s3.pc = base + 0x36#64 := by
      rw [hs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs2_pc, BitVec.add_assoc, show (0x34#64 : Addr) + 2#64 = 0x36#64 from by decide]
    have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset .minimal) := by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs2_17, hs2_oth 9#5 (by decide), hS1,
        BitVec.add_comm, addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hs3_oth : ∀ r, r ≠ 17#5 → s3.reg r = s.reg r := fun r hr => by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs2_oth r hr]
    have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; exact hs2_mem
    -- 0x36: ld a1(11), 0(a7)
    obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 (iLd 0#12 17#5 11#5) := ⟨_, rfl⟩
    have ⟨hb3_0, hb3_1, hb3_2, hb3_3⟩ := linkedByte_of_rWord .minimal hi1 lo1 0x36 (by decide) 0x0008b583#32 nw_36
    have hEa3 : s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset .minimal) := by
      rw [hs3_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    obtain ⟨m4, hm4, hb4, ha4⟩ := step_base_load8 m3 s3 hb3 ha3' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x36 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs3_pc]; exact hSpan 0x36 4 (by decide))
      (fun _ => by rw [hs3_pc]; exact hSpan 0x36 2 (by decide))
      (fun _ => by rw [hs3_pc, BitVec.add_assoc]; exact hSpan 0x38 2 (by decide))
      (hs3_mem ▸ hCode) hs3_pc 0x0008b583#32 hb3_0 hb3_1 hb3_2 hb3_3 (by decide)
      0#12 17#5 11#5 (dec_ld_0_17_11 m3 hb3) (hEa3 ▸ hVcWin) (hEa3 ▸ hVcAlign) (hEa3 ▸ hVcSpan)
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 11#5 (read64Mem s3.mem (s3.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
      rw [hs4_val]; rfl
    have ha4' : StateAgrees canRead m4 s4 := hs4_def.symm ▸ ha4
    have hs4_pc : s4.pc = base + 0x3a#64 := by
      rw [hs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs3_pc, BitVec.add_assoc, show (0x36#64 : Addr) + 4#64 = 0x3a#64 from by decide]
    have hs4_11 : s4.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa3, hs3_mem]; exact hVcVal
    have hs4_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s4.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr11, cpuAdvance_reg, hs3_oth r hr17]
    have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; exact hs3_mem
    -- 0x3a: c.lui a7, 1
    obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 iClui1 := ⟨_, rfl⟩
    obtain ⟨m5, hm5, hb5, ha5⟩ := step_rvc_gpr m4 s4 hb4 ha4' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x3a (by decide) hWinText hAlign (by decide)
      (by rw [hs4_pc]; exact hSpan 0x3a 2 (by decide))
      (fun _ => by rw [hs4_pc]; exact hSpan 0x3a 4 (by decide))
      (hs4_mem ▸ hCode) hs4_pc 0x6885#16 (by rw [hL 0x3a (by decide)]; exact nh_3a) (by decide)
      iClui1 (.Make_instruction_U (.UTYPE (1#20, .Regidx 17#5, .LUI))) 17#5 0x1000#64 (dec_clui1 m4 hb4)
      (by dsimp only [executeSupported, executeScalar, iClui1]; rfl)
      (by
        have he := exec_UTYPE_LUI (setNextPC m4 (cpuAdvance s4 2).pc) 1#20 17#5
        rw [show ((1#20 : BitVec 20) +++ 0#12).signExtend 64 = 0x1000#64 from by decide] at he; exact he)
    have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 17#5 0x1000#64 := by rw [hs5_val]; rfl
    have ha5' : StateAgrees canRead m5 s5 := hs5_def.symm ▸ ha5
    have hs5_pc : s5.pc = base + 0x3c#64 := by
      rw [hs5_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs4_pc, BitVec.add_assoc, show (0x3a#64 : Addr) + 2#64 = 0x3c#64 from by decide]
    have hs5_17 : s5.reg 17#5 = 0x1000#64 := by
      rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    have hs5_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s5.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr17, cpuAdvance_reg, hs4_oth r hr11 hr17]
    have hs5_11 : s5.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_11]
    have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; exact hs4_mem
    -- 0x3c: addi a7, a7, 0x128
    obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (iAddi 0x128#12 17#5 17#5) := ⟨_, rfl⟩
    have ⟨hb5_0, hb5_1, hb5_2, hb5_3⟩ := linkedByte_of_rWord .minimal hi1 lo1 0x3c (by decide) 0x12888893#32 nw_3c
    obtain ⟨m6, hm6, hb6, ha6⟩ := step_base_gpr m5 s5 hb5 ha5' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x3c (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs5_pc]; exact hSpan 0x3c 4 (by decide))
      (fun _ => by rw [hs5_pc]; exact hSpan 0x3c 2 (by decide))
      (fun _ => by rw [hs5_pc, BitVec.add_assoc]; exact hSpan 0x3e 2 (by decide))
      (hs5_mem ▸ hCode) hs5_pc 0x12888893#32 hb5_0 hb5_1 hb5_2 hb5_3 (by decide)
      (iAddi 0x128#12 17#5 17#5) (dec_addi_128 m5 hb5) 17#5 (s5.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64)
      (exec_ITYPE (setNextPC m5 (cpuAdvance s5 4).pc) s5 (ha5'.regs.next _) 0x128#12 17#5 17#5 .ADDI)
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 17#5 (s5.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by rw [hs6_val]; rfl
    have ha6' : StateAgrees canRead m6 s6 := hs6_def.symm ▸ ha6
    have hs6_pc : s6.pc = base + 0x40#64 := by
      rw [hs6_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs5_pc, BitVec.add_assoc, show (0x3c#64 : Addr) + 4#64 = 0x40#64 from by decide]
    have hs6_17 : s6.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .minimal) := by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs5_17]; decide
    have hs6_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s6.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr17, cpuAdvance_reg, hs5_oth r hr11 hr17]
    have hs6_11 : s6.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_11]
    have hs6_mem : s6.mem = s.mem := by rw [hs6_def]; exact hs5_mem
    -- 0x40: c.add a7, s1(9)
    obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep s6 (iCadd 17#5 9#5) := ⟨_, rfl⟩
    obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr m6 s6 hb6 ha6' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x40 (by decide) hWinText hAlign (by decide)
      (by rw [hs6_pc]; exact hSpan 0x40 2 (by decide))
      (fun _ => by rw [hs6_pc]; exact hSpan 0x40 4 (by decide))
      (hs6_mem ▸ hCode) hs6_pc 0x98a6#16 (by rw [hL 0x40 (by decide)]; exact nh_40) (by decide)
      (iCadd 17#5 9#5) (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 17#5, .Regidx 17#5, .ADD)))
      17#5 (s6.reg 17#5 + s6.reg 9#5) (dec_cadd_17_9 m6 hb6)
      (by dsimp only [executeSupported, executeScalar, iCadd]; rfl)
      (by
        have he := exec_RTYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (ha6'.regs.next _) 9#5 17#5 17#5 .ADD
        dsimp only at he; exact he)
      (hOk4 := by intro _; decide)
    have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 17#5 (s6.reg 17#5 + s6.reg 9#5) := by rw [hs7_val]; rfl
    have ha7' : StateAgrees canRead m7 s7 := hs7_def.symm ▸ ha7
    have hs7_pc : s7.pc = base + 0x42#64 := by
      rw [hs7_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs6_pc, BitVec.add_assoc, show (0x40#64 : Addr) + 2#64 = 0x42#64 from by decide]
    have hs7_17 : s7.reg 17#5 = addr (a.state + validatorsOffset .minimal) := by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs6_17,
        hs6_oth 9#5 (by decide) (by decide), hS1, BitVec.add_comm, addr, Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hs7_oth : ∀ r, r ≠ 11#5 → r ≠ 17#5 → s7.reg r = s.reg r := fun r hr11 hr17 => by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr17, cpuAdvance_reg, hs6_oth r hr11 hr17]
    have hs7_11 : s7.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_11]
    have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; exact hs6_mem
    -- 0x42: ld a0(10), 0(a7)
    obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 (iLd 0#12 17#5 10#5) := ⟨_, rfl⟩
    have ⟨hb7_0, hb7_1, hb7_2, hb7_3⟩ := linkedByte_of_rWord .minimal hi1 lo1 0x42 (by decide) 0x0008b503#32 nw_42
    have hEa7 : s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset .minimal) := by
      rw [hs7_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    obtain ⟨m8, hm8, hb8, ha8⟩ := step_base_load8 m7 s7 hb7 ha7' base (presetTextBytes .minimal) (linkedByte .minimal hi1 lo1)
      0x42 (by decide) hWinText hAlign (by decide)
      (fun _ => by rw [hs7_pc]; exact hSpan 0x42 4 (by decide))
      (fun _ => by rw [hs7_pc]; exact hSpan 0x42 2 (by decide))
      (fun _ => by rw [hs7_pc, BitVec.add_assoc]; exact hSpan 0x44 2 (by decide))
      (hs7_mem ▸ hCode) hs7_pc 0x0008b503#32 hb7_0 hb7_1 hb7_2 hb7_3 (by decide)
      0#12 17#5 10#5 (dec_ld_0_17_10 m7 hb7) (hEa7 ▸ hVoWin) (hEa7 ▸ hVoAlign) (hEa7 ▸ hVoSpan)
    have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 10#5 (read64Mem s7.mem (s7.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
      rw [hs8_val]; rfl
    have ha8' : StateAgrees canRead m8 s8 := hs8_def.symm ▸ ha8
    have hs8_pc : s8.pc = base + BitVec.ofNat 64 (postOff .minimal) := by
      rw [hs8_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs7_pc, BitVec.add_assoc, show (0x42#64 : Addr) + 4#64 = BitVec.ofNat 64 (postOff .minimal) from by decide]
    have hs8_10 : s8.reg 10#5 = BitVec.ofNat 64 (validatorsPartOffset mRef a) := by
      rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa7, hs7_mem]; exact hVoVal
    have hs8_11 : s8.reg 11#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs7_11]
    have hs8_oth : ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 17#5 → s8.reg r = s.reg r := fun r hr10 hr11 hr17 => by
      rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr10, cpuAdvance_reg, hs7_oth r hr11 hr17]
    have hs8_mem : s8.mem = s.mem := by rw [hs8_def]; exact hs7_mem
    let evs := [mkEvent s iClui1, mkEvent s1 (iAddi 0x130#12 17#5 17#5),
      mkEvent s2 (iCadd 17#5 9#5), mkEvent s3 (iLd 0#12 17#5 11#5),
      mkEvent s4 iClui1, mkEvent s5 (iAddi 0x128#12 17#5 17#5),
      mkEvent s6 (iCadd 17#5 9#5), mkEvent s7 (iLd 0#12 17#5 10#5)]
    have hLift : ∀ mPost sPost evsPost, SailDWalk canRead 0 m8 s8 mPost sPost evsPost →
        SailDWalk canRead 0 m s mPost sPost (evs ++ evsPost) := fun mPost sPost evsPost hw =>
      SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
        SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
        SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
        SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
        SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' (
        SailDWalk.step (by rfl) (by rfl) hm6 hs6_val ha6' (
        SailDWalk.step (by rfl) (by rfl) hm7 hs7_val ha7' (
        SailDWalk.step (by rfl) (by rfl) hm8 hs8_val ha8' hw)))))))
    refine ⟨m8, s8, evs, hLift, hb8, ha8', rfl, ?_, ?_, ?_, ?_, ?_, hs8_pc, hs8_10, hs8_11, hs8_oth, hs8_mem⟩
    · simp only [loadsPCs, evs, mkEvent, List.map_cons, List.map_nil, hPc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc]
    · dsimp only [evs, mkEvent, targetAt, iClui1, iAddi, iCadd, iLd]; rfl
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rfl
      · exact hs1_oth 2#5 (by decide)
      · exact hs2_oth 2#5 (by decide)
      · exact hs3_oth 2#5 (by decide)
      · exact hs4_oth 2#5 (by decide) (by decide)
      · exact hs5_oth 2#5 (by decide) (by decide)
      · exact hs6_oth 2#5 (by decide) (by decide)
      · exact hs7_oth 2#5 (by decide) (by decide)
    · dsimp only [evs, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iClui1, iAddi, iCadd, iLd]
      simp [hs3_17, hs7_17]
    · dsimp only [evs, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iClui1, iAddi, iCadd, iLd]; simp

set_option maxHeartbeats 2400000 in
private theorem eval_loop {canRead : Addr → Nat → Bool}
    (rem idx acc : Nat)
    (m : SailMachine) (s : CPU) (p : Preset) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (mRef : Lantern.Reference.Memory) (a : Args) (hp : a.preset = p)
    (hrem : 0 < rem) (hsum : idx + rem = validatorsCount mRef a)
    (hAcc : acc < 2 ^ 64)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hRam1 : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hWin : RAMWindow base (fetchTextBytes p)) (hAlign : base.toNat % 4 = 0)
    (hCR : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hCode : ∀ i < presetTextBytes p, s.mem (base + BitVec.ofNat 64 i) = linkedByte p hi1 lo1 i)
    (hPc : s.pc = base + BitVec.ofNat 64 (loopOff p))
    (hA0 : s.reg 10#5 = addr (validatorAddr mRef a idx))
    (hA1 : s.reg 11#5 = BitVec.ofNat 64 rem)
    (hA2 : s.reg 12#5 = BitVec.ofNat 64 acc)
    (hT6 : s.reg 31#5 = BitVec.ofNat 64 (currentEpoch mRef a))
    (hValFit : Fits (a.state + validatorsPartOffset mRef a) (validatorMemBytes * validatorsCount mRef a))
    (hValAlign : (a.state + validatorsPartOffset mRef a) % 8 = 0)
    (hValCR : ∀ q, Within (a.state + validatorsPartOffset mRef a) (validatorMemBytes * validatorsCount mRef a) q → canRead q 1 = true)
    (hValAgree : ∀ q, Within (a.state + validatorsPartOffset mRef a) (validatorMemBytes * validatorsCount mRef a) q → s.mem q = mRef q) :
    ∃ m' s' evs,
      (∀ mPost sPost evsPost,
        SailDWalk canRead 0 m' s' mPost sPost evsPost →
        SailDWalk canRead 0 m s mPost sPost (evs ++ evsPost)) ∧
      ScalarBoard m' ∧ StateAgrees canRead m' s' ∧
      evs.length = loopSteps mRef a idx acc rem ∧
      evs.map Event.pc = loopPCs base p mRef a idx acc rem ∧
      evs.filterMap Event.target = [] ∧
      (∀ ev ∈ evs, ev.sp = s.reg 2#5) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == false) = loopReads mRef a idx (checkedVisits mRef a idx acc rem) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == true) = [] ∧
      s'.pc = base + BitVec.ofNat 64
        (if 2 ^ 64 ≤ acc + sumActiveBalancesRem mRef a rem idx then overflowOff p else tailOff p) ∧
      (acc + sumActiveBalancesRem mRef a rem idx < 2 ^ 64 →
        s'.reg 12#5 = BitVec.ofNat 64 (acc + sumActiveBalancesRem mRef a rem idx)) ∧
      (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s'.reg r = s.reg r) ∧
      s'.mem = s.mem := by
  induction rem generalizing idx acc m s with
  | zero => omega
  | succ rem' ih =>
    have hidx_lt : idx < validatorsCount mRef a := by omega
    have hlp_ge : 0x28 ≤ loopOff p := by cases p <;> simp [loopOff, postOff]
    have hlp_lt : loopOff p + 0x26 ≤ presetTextBytes p := by
      cases p <;> simp [loopOff, postOff, presetTextBytes]
    have hlp_eq_tl : loopOff p + 0x24 = tailOff p := by cases p <;> simp [loopOff, tailOff, postOff]
    have hlp2 : loopOff p % 2 = 0 := by cases p <;> simp [loopOff, postOff]
    have hFetch_eq : fetchTextBytes p = presetTextBytes p + 2 := rfl
    have hWinText : RAMWindow base (presetTextBytes p) := by
      simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes p) (by omega)
    have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes p → canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true :=
      fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
        have := hWin.noWrap; unfold Fits at this
        have hft : fetchTextBytes p ≤ 232 := by cases p <;> decide
        have hoff64 : off + j < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt (by omega)]; omega
    have hL : ∀ off, 0x28 ≤ off →
        (linkedByte p hi1 lo1 (off + 1)).append (linkedByte p hi1 lo1 off) = rHalf p off := fun off h1 =>
      lHalf_eq_rHalf p hi1 lo1 off (.inr h1)
    have hVaBound : validatorAddr mRef a idx + validatorMemBytes ≤ a.state + validatorsPartOffset mRef a + validatorMemBytes * validatorsCount mRef a := by
      unfold validatorAddr validatorAddrAt validatorsPartOffset
      have hmul : validatorMemBytes * (idx + 1) ≤ validatorMemBytes * validatorsCount mRef a := Nat.mul_le_mul_left _ (by omega)
      have hsucc : validatorMemBytes * (idx + 1) = validatorMemBytes * idx + validatorMemBytes := Nat.mul_succ _ _
      omega
    have hVaGe : a.state + validatorsPartOffset mRef a ≤ validatorAddr mRef a idx := by
      unfold validatorAddr validatorAddrAt validatorsPartOffset; omega
    have hVaFit : Fits (validatorAddr mRef a idx) validatorMemBytes := by
      unfold Fits at hValFit ⊢; omega
    have hFieldWin : ∀ (off : Nat) (h128 : off + 8 ≤ validatorMemBytes) (h8 : off % 8 = 0),
        RAMWindow (addr (validatorAddr mRef a idx) + BitVec.ofNat 64 off) 8 ∧
        (addr (validatorAddr mRef a idx) + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
        canReadSpan canRead (addr (validatorAddr mRef a idx) + BitVec.ofNat 64 off) 8 = true ∧
        read64Mem s.mem (addr (validatorAddr mRef a idx) + BitVec.ofNat 64 off) =
          BitVec.ofNat 64 (u64At mRef (validatorAddr mRef a idx + off)) := by
      intro off h128 h8
      have heq : addr (validatorAddr mRef a idx) + BitVec.ofNat 64 off = addr (validatorAddr mRef a idx + off) := by
        simp only [Lantern.Reference.addr, ← BitVec.ofNat_add]
      have hfit8 : Fits (addr (validatorAddr mRef a idx + off)).toNat 8 := by
        unfold Fits at hVaFit ⊢; simp only [Lantern.Reference.addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : validatorAddr mRef a idx + off < 2 ^ 64)]; omega
      have hcr : ∀ j < 8, canRead (addr (validatorAddr mRef a idx + off) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
        hValCR _ (by
          unfold Within Lantern.Reference.addr; unfold Fits at hVaFit
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      refine ⟨heq ▸ ramWindow_8_of_canRead hRam1 _ hfit8 hcr, ?_, heq ▸ canReadSpan_of_forall _ 8 hcr, ?_⟩
      · rw [heq]
        have hlt : validatorAddr mRef a idx + off < 2 ^ 64 := by unfold Fits at hVaFit; omega
        simp only [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have hv8 : (a.state + validatorsPartOffsetAt a.preset mRef a.state) % 8 = 0 := hValAlign
        unfold validatorAddr validatorAddrAt validatorMemBytes; omega
      · rw [heq]
        exact read64Mem_eq_of_agree s.mem mRef _ (by unfold Fits at hVaFit ⊢; omega) (fun q hq => hValAgree q (by
          unfold Within at hq ⊢; omega))
    obtain ⟨hActWin, hActAlign, hActSpan, hActRead⟩ := hFieldWin 104 (by unfold validatorMemBytes; omega) (by decide)
    obtain ⟨hExWin, hExAlign, hExSpan, hExRead⟩ := hFieldWin 112 (by unfold validatorMemBytes; omega) (by decide)
    obtain ⟨hEffWin, hEffAlign, hEffSpan, hEffRead⟩ := hFieldWin 80 (by unfold validatorMemBytes; omega) (by decide)
    -- Step 0: ld t0(5), 104(a0) at loopOff p + 0x00
    obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s (iLd 104#12 10#5 5#5) := ⟨_, rfl⟩
    have ⟨hb0_0, hb0_1, hb0_2, hb0_3⟩ := linkedByte_of_rWord p hi1 lo1 (loopOff p) (by omega) 0x06853283#32 (cw_lp00 p)
    have hEa0 : s.reg 10#5 + (104#12 : BitVec 12).signExtend 64 = addr (validatorAddr mRef a idx) + 104#64 := by
      rw [hA0, show (104#12 : BitVec 12).signExtend 64 = 104#64 from by decide]
    obtain ⟨m1, hm1, hb1, ha1⟩ := step_base_load8 m s hBoard hAgree base (presetTextBytes p) (linkedByte p hi1 lo1)
      (loopOff p) (by omega) hWinText hAlign hlp2
      (fun _ => by rw [hPc]; exact hSpan (loopOff p) 4 (by omega))
      (fun _ => by rw [hPc]; exact hSpan (loopOff p) 2 (by omega))
      (fun _ => by rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 2) 2 (by omega))
      hCode hPc 0x06853283#32 hb0_0 hb0_1 hb0_2 hb0_3 (by decide)
      104#12 10#5 5#5 (dec_ld_104 m hBoard) (hEa0 ▸ hActWin) (hEa0 ▸ hActAlign) (hEa0 ▸ hActSpan)
    have hs1_def : s1 = cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 10#5 + (104#12 : BitVec 12).signExtend 64)) := by
      rw [hs1_val]; rfl
    have ha1' : StateAgrees canRead m1 s1 := hs1_def.symm ▸ ha1
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (loopOff p + 0x04) := by
      rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (validatorActivationEpoch mRef a idx) := by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa0]; exact hActRead
    have hs1_oth : ∀ r, r ≠ 5#5 → s1.reg r = s.reg r := fun r hr => by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
    -- Step 1: ld t1(6), 112(a0) at loopOff p + 0x04
    obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 (iLd 112#12 10#5 6#5) := ⟨_, rfl⟩
    have ⟨hb1_0, hb1_1, hb1_2, hb1_3⟩ := linkedByte_of_rWord p hi1 lo1 (loopOff p + 0x04) (by omega) 0x07053303#32 (cw_lp04 p)
    have hEa1 : s1.reg 10#5 + (112#12 : BitVec 12).signExtend 64 = addr (validatorAddr mRef a idx) + 112#64 := by
      rw [hs1_oth 10#5 (by decide), hA0, show (112#12 : BitVec 12).signExtend 64 = 112#64 from by decide]
    obtain ⟨m2, hm2, hb2, ha2⟩ := step_base_load8 m1 s1 hb1 ha1' base (presetTextBytes p) (linkedByte p hi1 lo1)
      (loopOff p + 0x04) (by omega) hWinText hAlign (by omega)
      (fun _ => by rw [hs1_pc]; exact hSpan (loopOff p + 4) 4 (by omega))
      (fun _ => by rw [hs1_pc]; exact hSpan (loopOff p + 4) 2 (by omega))
      (fun _ => by rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 6) 2 (by omega))
      (hs1_mem ▸ hCode) hs1_pc 0x07053303#32 hb1_0 hb1_1 hb1_2 hb1_3 (by decide)
      112#12 10#5 6#5 (dec_ld_112 m1 hb1) (hEa1 ▸ hExWin) (hEa1 ▸ hExAlign) (hEa1 ▸ hExSpan)
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem (s1.reg 10#5 + (112#12 : BitVec 12).signExtend 64)) := by
      rw [hs2_val]; rfl
    have ha2' : StateAgrees canRead m2 s2 := hs2_def.symm ▸ ha2
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (loopOff p + 0x08) := by
      rw [hs2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_t1 : s2.reg 6#5 = BitVec.ofNat 64 (validatorExitEpoch mRef a idx) := by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa1, hs1_mem]; exact hExRead
    have hs2_oth : ∀ r, r ≠ 5#5 → r ≠ 6#5 → s2.reg r = s.reg r := fun r hr5 hr6 => by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr6, cpuAdvance_reg, hs1_oth r hr5]
    have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 (validatorActivationEpoch mRef a idx) := by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_t0]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; exact hs1_mem
    -- Step 2: ld t2(7), 80(a0) at loopOff p + 0x08
    obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 (iLd 80#12 10#5 7#5) := ⟨_, rfl⟩
    have ⟨hb2_0, hb2_1, hb2_2, hb2_3⟩ := linkedByte_of_rWord p hi1 lo1 (loopOff p + 0x08) (by omega) 0x05053383#32 (cw_lp08 p)
    have hEa2 : s2.reg 10#5 + (80#12 : BitVec 12).signExtend 64 = addr (validatorAddr mRef a idx) + 80#64 := by
      rw [hs2_oth 10#5 (by decide) (by decide), hA0, show (80#12 : BitVec 12).signExtend 64 = 80#64 from by decide]
    obtain ⟨m3, hm3, hb3, ha3⟩ := step_base_load8 m2 s2 hb2 ha2' base (presetTextBytes p) (linkedByte p hi1 lo1)
      (loopOff p + 0x08) (by omega) hWinText hAlign (by omega)
      (fun _ => by rw [hs2_pc]; exact hSpan (loopOff p + 8) 4 (by omega))
      (fun _ => by rw [hs2_pc]; exact hSpan (loopOff p + 8) 2 (by omega))
      (fun _ => by rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 10) 2 (by omega))
      (hs2_mem ▸ hCode) hs2_pc 0x05053383#32 hb2_0 hb2_1 hb2_2 hb2_3 (by decide)
      80#12 10#5 7#5 (dec_ld_80 m2 hb2) (hEa2 ▸ hEffWin) (hEa2 ▸ hEffAlign) (hEa2 ▸ hEffSpan)
    have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 7#5 (read64Mem s2.mem (s2.reg 10#5 + (80#12 : BitVec 12).signExtend 64)) := by
      rw [hs3_val]; rfl
    have ha3' : StateAgrees canRead m3 s3 := hs3_def.symm ▸ ha3
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (loopOff p + 0x0c) := by
      rw [hs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_t2 : s3.reg 7#5 = BitVec.ofNat 64 (validatorEffectiveBalance mRef a idx) := by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEa2, hs2_mem]; exact hEffRead
    have hs3_oth : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s3.reg r = s.reg r := fun r hr5 hr6 hr7 => by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr7, cpuAdvance_reg, hs2_oth r hr5 hr6]
    have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (validatorActivationEpoch mRef a idx) := by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_t0]
    have hs3_t1 : s3.reg 6#5 = BitVec.ofNat 64 (validatorExitEpoch mRef a idx) := by
      rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_t1]
    have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; exact hs2_mem
    -- Step 3: bltu t6(31), t0(5), +16 at loopOff p + 0x0c
    obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 (iBltu 16#13 31#5 5#5) := ⟨_, rfl⟩
    have ⟨hb3_0, hb3_1, hb3_2, hb3_3⟩ := linkedByte_of_rWord p hi1 lo1 (loopOff p + 0x0c) (by omega) 0x005fe863#32 (cw_lp0c p)
    obtain ⟨m4, hm4, hb4, ha4⟩ := step_base_bltu m3 s3 hb3 ha3' base (presetTextBytes p) (linkedByte p hi1 lo1)
      (loopOff p + 0x0c) (by omega) hWinText hAlign (by omega)
      (fun _ => by rw [hs3_pc]; exact hSpan (loopOff p + 0x0c) 4 (by omega))
      (fun _ => by rw [hs3_pc]; exact hSpan (loopOff p + 0x0c) 2 (by omega))
      (fun _ => by rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 0x0e) 2 (by omega))
      (hs3_mem ▸ hCode) hs3_pc 0x005fe863#32 hb3_0 hb3_1 hb3_2 hb3_3 (by decide)
      16#13 31#5 5#5 (dec_bltu_skip m3 hb3)
      (by
        rw [hs3_pc, show (16#13 : BitVec 13).signExtend 64 = 16#64 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact access0_of_mod2_local (mod2_of_mod4_even hAlign (by have := hWinText.noWrap; omega) (by omega)))
    have hs4_def : s4 = { s3 with pc := if (s3.reg 31#5).toNat < (s3.reg 5#5).toNat
        then s3.pc + (16#13 : BitVec 13).signExtend 64 else (cpuAdvance s3 4).pc } := by
      rw [hs4_val]; rfl
    have ha4' : StateAgrees canRead m4 s4 := hs4_def.symm ▸ ha4
    have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; exact hs3_mem
    have hs4_oth : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s4.reg r = s.reg r := fun r hr5 hr6 hr7 => by
      dsimp only [CPU.reg]; rw [hs4_def]; exact hs3_oth r hr5 hr6 hr7
    have hEp_lt : currentEpoch mRef a < 2 ^ 64 := currentEpoch_lt mRef a
    have hAct_lt : validatorActivationEpoch mRef a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt mRef _
    have hEx_lt : validatorExitEpoch mRef a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt mRef _
    have hCmp1 : ((s3.reg 31#5).toNat < (s3.reg 5#5).toNat) ↔ currentEpoch mRef a < validatorActivationEpoch mRef a idx := by
      rw [hs3_oth 31#5 (by decide) (by decide) (by decide), hT6, hs3_t0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hEp_lt, Nat.mod_eq_of_lt hAct_lt]
    -- Factor tail from loopOff p + 0x1c onwards: addi a0, a0, 128; c.addi a1, -1; c.bnez a1, -34
    have hTail : ∀ (mX : SailMachine) (sX : CPU) (acc' : Nat),
        ScalarBoard mX → StateAgrees canRead mX sX →
        sX.pc = base + BitVec.ofNat 64 (loopOff p + 0x1c) →
        sX.mem = s.mem →
        sX.reg 10#5 = addr (validatorAddr mRef a idx) →
        sX.reg 11#5 = BitVec.ofNat 64 (rem' + 1) →
        sX.reg 12#5 = BitVec.ofNat 64 acc' →
        sX.reg 31#5 = BitVec.ofNat 64 (currentEpoch mRef a) →
        (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → sX.reg r = s.reg r) →
        acc' < 2 ^ 64 →
        acc' + sumActiveBalancesRem mRef a rem' (idx + 1) = acc + sumActiveBalancesRem mRef a (rem' + 1) idx →
        ∃ m' s' evs,
          (∀ mPost sPost evsPost,
            SailDWalk canRead 0 m' s' mPost sPost evsPost →
            SailDWalk canRead 0 mX sX mPost sPost (evs ++ evsPost)) ∧
          ScalarBoard m' ∧ StateAgrees canRead m' s' ∧
          evs.length = 3 + loopSteps mRef a (idx + 1) acc' rem' ∧
          evs.map Event.pc = [base + BitVec.ofNat 64 (loopOff p + 28), base + BitVec.ofNat 64 (loopOff p + 32), base + BitVec.ofNat 64 (loopOff p + 34)] ++ loopPCs base p mRef a (idx + 1) acc' rem' ∧
          evs.filterMap Event.target = [] ∧
          (∀ ev ∈ evs, ev.sp = s.reg 2#5) ∧
          ((evs.flatMap Event.accesses).filter fun da => da.write == false) = loopReads mRef a (idx + 1) (checkedVisits mRef a (idx + 1) acc' rem') ∧
          ((evs.flatMap Event.accesses).filter fun da => da.write == true) = [] ∧
          s'.pc = base + BitVec.ofNat 64
            (if 2 ^ 64 ≤ acc + sumActiveBalancesRem mRef a (rem' + 1) idx then overflowOff p else tailOff p) ∧
          (acc + sumActiveBalancesRem mRef a (rem' + 1) idx < 2 ^ 64 →
            s'.reg 12#5 = BitVec.ofNat 64 (acc + sumActiveBalancesRem mRef a (rem' + 1) idx)) ∧
          (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s'.reg r = s.reg r) ∧
          s'.mem = s.mem := by
      intro mX sX acc' hbX haX hpcX hmemX ha0X ha1X ha2X ht6X hothX hacc' hsumEq
      -- Step T0: addi a0(10), a0(10), 128 at loopOff p + 0x1c
      obtain ⟨sT1, hsT1_val⟩ : ∃ sT1, sT1 = cpuStep sX (iAddi 0x080#12 10#5 10#5) := ⟨_, rfl⟩
      have ⟨hbT0_0, hbT0_1, hbT0_2, hbT0_3⟩ := linkedByte_of_rWord p hi1 lo1 (loopOff p + 0x1c) (by omega) 0x08050513#32 (cw_lp1c p)
      obtain ⟨mT1, hmT1, hbT1, haT1⟩ := step_base_gpr mX sX hbX haX base (presetTextBytes p) (linkedByte p hi1 lo1)
        (loopOff p + 0x1c) (by omega) hWinText hAlign (by omega)
        (fun _ => by rw [hpcX]; exact hSpan (loopOff p + 0x1c) 4 (by omega))
        (fun _ => by rw [hpcX]; exact hSpan (loopOff p + 0x1c) 2 (by omega))
        (fun _ => by rw [hpcX, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 0x1e) 2 (by omega))
        (hmemX ▸ hCode) hpcX 0x08050513#32 hbT0_0 hbT0_1 hbT0_2 hbT0_3 (by decide)
        (iAddi 0x080#12 10#5 10#5) (dec_addi_080 mX hbX) 10#5 (sX.reg 10#5 + (0x080#12 : BitVec 12).signExtend 64)
        (exec_ITYPE (setNextPC mX (cpuAdvance sX 4).pc) sX (haX.regs.next _) 0x080#12 10#5 10#5 .ADDI)
      have hsT1_def : sT1 = cpuPut (cpuAdvance sX 4) 10#5 (sX.reg 10#5 + (0x080#12 : BitVec 12).signExtend 64) := by
        rw [hsT1_val]; rfl
      have haT1' : StateAgrees canRead mT1 sT1 := hsT1_def.symm ▸ haT1
      have hsT1_pc : sT1.pc = base + BitVec.ofNat 64 (loopOff p + 0x20) := by
        rw [hsT1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
        rw [hpcX, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsT1_a0 : sT1.reg 10#5 = addr (validatorAddr mRef a (idx + 1)) := by
        rw [hsT1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), ha0X,
          show (0x080#12 : BitVec 12).signExtend 64 = 128#64 from by decide]
        simp only [Lantern.Reference.addr, validatorAddr, validatorAddrAt, validatorMemBytes, ← BitVec.ofNat_add]
        apply congrArg (BitVec.ofNat 64); rw [Nat.mul_succ]; omega
      have hsT1_oth : ∀ r, r ≠ 10#5 → sT1.reg r = sX.reg r := fun r hr => by
        rw [hsT1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
      have hsT1_mem : sT1.mem = s.mem := by rw [hsT1_def]; exact hmemX
      -- Step T1: c.addi a1(11), -1 at loopOff p + 0x20
      obtain ⟨sT2, hsT2_val⟩ : ∃ sT2, sT2 = cpuStep sT1 (iCaddi 0x3f#6 11#5) := ⟨_, rfl⟩
      obtain ⟨mT2, hmT2, hbT2, haT2⟩ := step_rvc_gpr mT1 sT1 hbT1 haT1' base (presetTextBytes p) (linkedByte p hi1 lo1)
        (loopOff p + 0x20) (by omega) hWinText hAlign (by omega)
        (by rw [hsT1_pc]; exact hSpan (loopOff p + 0x20) 2 (by omega))
        (fun _ => by rw [hsT1_pc]; exact hSpan (loopOff p + 0x20) 4 (by omega))
        (hsT1_mem ▸ hCode) hsT1_pc 0x15fd#16 (by rw [hL (loopOff p + 0x20) (by omega)]; exact ch_lp20 p) (by decide)
        (iCaddi 0x3f#6 11#5) (.Make_instruction_I (.ITYPE ((0x3f#6 : BitVec 6).signExtend 12, .Regidx 11#5, .Regidx 11#5, .ADDI)))
        11#5 (sT1.reg 11#5 + (0x3f#6 : BitVec 6).signExtend 64) (dec_caddi_11_m1 mT1 hbT1)
        (by dsimp only [executeSupported, executeScalar, iCaddi]; rfl)
        (by
          have he := exec_ITYPE (setNextPC mT1 (cpuAdvance sT1 2).pc) sT1 (haT1'.regs.next _)
            ((0x3f#6 : BitVec 6).signExtend 12) 11#5 11#5 .ADDI
          dsimp only at he
          rw [show ((0x3f#6 : BitVec 6).signExtend 12).signExtend 64 = (0x3f#6 : BitVec 6).signExtend 64 from by decide] at he
          exact he)
      have hsT2_def : sT2 = cpuPut (cpuAdvance sT1 2) 11#5 (sT1.reg 11#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
        rw [hsT2_val]; rfl
      have haT2' : StateAgrees canRead mT2 sT2 := hsT2_def.symm ▸ haT2
      have hsT2_pc : sT2.pc = base + BitVec.ofNat 64 (loopOff p + 0x22) := by
        rw [hsT2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
        rw [hsT1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsT2_a1 : sT2.reg 11#5 = BitVec.ofNat 64 rem' := by
        rw [hsT2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsT1_oth 11#5 (by decide), ha1X,
          show (0x3f#6 : BitVec 6).signExtend 64 = -1#64 from by decide]
        apply BitVec.eq_of_toNat_eq
        have hvc_lt : validatorsCount mRef a < 2 ^ 64 := GetTotalActiveBalance.u64At_lt mRef _
        rw [BitVec.toNat_add, show (-1#64 : Addr).toNat = 2 ^ 64 - 1 from by decide,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
        omega
      have hsT2_oth : ∀ r, r ≠ 11#5 → sT2.reg r = sT1.reg r := fun r hr => by
        rw [hsT2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
      have hsT2_mem : sT2.mem = s.mem := by rw [hsT2_def]; exact hsT1_mem
      -- Step T2: c.bnez a1(11), -28 at loopOff p + 0x22
      obtain ⟨sT3, hsT3_val⟩ : ∃ sT3, sT3 = cpuStep sT2 iBnezLoop := ⟨_, rfl⟩
      obtain ⟨mT3, hmT3, hbT3, haT3⟩ := step_rvc_bnez_loop mT2 sT2 hbT2 haT2' base (presetTextBytes p) (linkedByte p hi1 lo1)
        (loopOff p + 0x22) (by omega) hWinText hAlign (by omega)
        (by rw [hsT2_pc]; exact hSpan (loopOff p + 0x22) 2 (by omega))
        (fun _ => by rw [hsT2_pc]; exact hSpan (loopOff p + 0x22) 4 (by omega))
        (hsT2_mem ▸ hCode) hsT2_pc (by rw [hL (loopOff p + 0x22) (by omega)]; exact ch_lp22 p)
      have hsT3_def : sT3 = { sT2 with pc := if sT2.reg 11#5 ≠ 0#64 then sT2.pc + (-34#64 : Addr) else (cpuAdvance sT2 2).pc } := by
        rw [hsT3_val]; rfl
      have haT3' : StateAgrees canRead mT3 sT3 := hsT3_def.symm ▸ haT3
      have hsT3_mem : sT3.mem = s.mem := by rw [hsT3_def]; exact hsT2_mem
      have hsT3_oth : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → sT3.reg r = s.reg r := by
        intro r h5 h6 h7 h10 h11 h12
        rw [hsT3_def, cpu_with_pc_reg, hsT2_oth r h11, hsT1_oth r h10]; exact hothX r h5 h6 h7 h10 h11 h12
      have hsT3_a2 : sT3.reg 12#5 = BitVec.ofNat 64 acc' := by
        rw [hsT3_def, cpu_with_pc_reg, hsT2_oth 12#5 (by decide), hsT1_oth 12#5 (by decide), ha2X]
      let evsT := [mkEvent sX (iAddi 0x080#12 10#5 10#5), mkEvent sT1 (iCaddi 0x3f#6 11#5), mkEvent sT2 iBnezLoop]
      have hLiftT : ∀ mPost sPost evsPost, SailDWalk canRead 0 mT3 sT3 mPost sPost evsPost →
          SailDWalk canRead 0 mX sX mPost sPost (evsT ++ evsPost) := fun mPost sPost evsPost hw =>
        SailDWalk.step (by rfl) (by rfl) hmT1 hsT1_val haT1' (
          SailDWalk.step (by rfl) (by rfl) hmT2 hsT2_val haT2' (
          SailDWalk.step (by rfl) (by rfl) hmT3 hsT3_val haT3' hw))
      cases rem' with
      | zero =>
        have hzero : sT2.reg 11#5 = 0#64 := hsT2_a1
        have hnot : ¬(sT2.reg 11#5 ≠ 0#64) := fun h => h hzero
        have hsT3_pc : sT3.pc = base + BitVec.ofNat 64 (tailOff p) := by
          rw [hsT3_def]; simp only [hnot, ite_false]; dsimp only [cpuAdvance]
          rw [hsT2_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show loopOff p + 0x22 + 2 = tailOff p from by omega]
        have hsmall : ¬ 2 ^ 64 ≤ acc + sumActiveBalancesRem mRef a (0 + 1) idx := by
          rw [← hsumEq, sumActiveBalancesRem, Nat.add_zero]; omega
        refine ⟨mT3, sT3, evsT, fun mPost sPost evsPost hw => by simpa [evsT] using hLiftT mPost sPost evsPost hw,
          hbT3, haT3', by simp [loopSteps, evsT], ?_, ?_, ?_, ?_, ?_, by rw [ite_eq_right hsmall]; exact hsT3_pc, ?_, hsT3_oth, hsT3_mem⟩
        · simp only [evsT, List.map_cons, List.map_nil, mkEvent, hpcX, hsT1_pc, hsT2_pc, loopPCs, List.append_nil]
        · dsimp only [evsT, mkEvent, targetAt, iAddi, iCaddi, iBnezLoop]; simp
        · intro ev hev; simp only [evsT, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl
          · exact hothX 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact (hsT1_oth 2#5 (by decide)).trans (hothX 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          · exact (hsT2_oth 2#5 (by decide)).trans ((hsT1_oth 2#5 (by decide)).trans (hothX 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
        · dsimp only [evsT, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
            iAddi, iCaddi, iBnezLoop]; simp [loopReads, checkedVisits]
        · dsimp only [evsT, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
            iAddi, iCaddi, iBnezLoop]; simp
        · intro _; simpa only [sumActiveBalancesRem, Nat.add_zero] using hsT3_a2.trans (congrArg (BitVec.ofNat 64) (by simpa only [sumActiveBalancesRem, Nat.add_zero] using hsumEq))
      | succ rem'' =>
        have hnz : sT2.reg 11#5 ≠ 0#64 := by
          rw [hsT2_a1]; intro h
          have hvc_lt : validatorsCount mRef a < 2 ^ 64 := GetTotalActiveBalance.u64At_lt mRef _
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at ht
          simp at ht
        have hsT3_pc : sT3.pc = base + BitVec.ofNat 64 (loopOff p) := by
          rw [hsT3_def]; dsimp only; rw [ite_eq_left hnz]
          rw [hsT2_pc, BitVec.add_assoc]
          have hsub : BitVec.ofNat 64 (loopOff p + 0x22) + (-34#64 : Addr) = BitVec.ofNat 64 (loopOff p) := by
            cases p <;> decide
          rw [hsub]
        have hsT3_a0 : sT3.reg 10#5 = addr (validatorAddr mRef a (idx + 1)) := by
          rw [hsT3_def, cpu_with_pc_reg, hsT2_oth 10#5 (by decide), hsT1_a0]
        have hsT3_a1 : sT3.reg 11#5 = BitVec.ofNat 64 (rem'' + 1) := by
          rw [hsT3_def, cpu_with_pc_reg, hsT2_a1]
        have hsT3_t6 : sT3.reg 31#5 = BitVec.ofNat 64 (currentEpoch mRef a) := by
          rw [hsT3_def, cpu_with_pc_reg, hsT2_oth 31#5 (by decide), hsT1_oth 31#5 (by decide), ht6X]
        obtain ⟨mN, sN, evsN, hLiftN, hbN, haN, hLenN, hNPcs, hTgtN, hSpN, hRdN, hWrN, hPcN, hA2N, hOthN, hMemN⟩ :=
          ih (idx + 1) acc' mT3 sT3 (by omega) (by omega) hacc' hbT3 haT3'
            (hsT3_mem ▸ hCode) hsT3_pc hsT3_a0 hsT3_a1 hsT3_a2 hsT3_t6 (hsT3_mem ▸ hValAgree)
        refine ⟨mN, sN, evsT ++ evsN,
          fun mPost sPost evsPost hw => by rw [List.append_assoc]; exact hLiftT mPost sPost _ (hLiftN mPost sPost evsPost hw),
          hbN, haN, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsumEq]; exact hPcN, ?_, ?_, hMemN.trans hsT3_mem⟩
        · simp only [evsT, List.length_append, List.length_cons, List.length_nil, hLenN]
        · simp only [evsT, List.map_append, List.map_cons, List.map_nil, mkEvent, hpcX, hsT1_pc, hsT2_pc, hNPcs]
        · simp only [evsT, List.filterMap_append, hTgtN, List.append_nil]; rfl
        · intro ev hev; simp only [evsT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl) | hev'
          · exact hothX 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact (hsT1_oth 2#5 (by decide)).trans (hothX 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          · exact (hsT2_oth 2#5 (by decide)).trans ((hsT1_oth 2#5 (by decide)).trans (hothX 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
          · exact (hSpN ev hev').trans (hsT3_oth 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        · have htrd : ((evsT.flatMap Event.accesses).filter fun da => da.write == false) = [] := by
            dsimp only [evsT, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
              iAddi, iCaddi, iBnezLoop]; simp
          simp only [List.flatMap_append, List.filter_append, htrd, hRdN, List.nil_append]
        · have htwr : ((evsT.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
            dsimp only [evsT, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
              iAddi, iCaddi, iBnezLoop]; simp
          simp only [List.flatMap_append, List.filter_append, htwr, hWrN, List.nil_append]
        · intro hlt; rw [← hsumEq] at hlt ⊢; exact hA2N hlt
        · intro r h5 h6 h7 h10 h11 h12
          rw [hOthN r h5 h6 h7 h10 h11 h12, hsT3_oth r h5 h6 h7 h10 h11 h12]
    -- Now split on ep < act vs act ≤ ep
    have hPreRd : ([mkEvent s (iLd 104#12 10#5 5#5), mkEvent s1 (iLd 112#12 10#5 6#5),
        mkEvent s2 (iLd 80#12 10#5 7#5), mkEvent s3 (iBltu 16#13 31#5 5#5)].flatMap Event.accesses |>.filter
        fun da => da.write == false) = iterReads mRef a idx := by
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iLd, iBltu, iterReads]
      simp [hA0, hs1_oth 10#5 (by decide), hs2_oth 10#5 (by decide) (by decide)]
    have hPreWr : ([mkEvent s (iLd 104#12 10#5 5#5), mkEvent s1 (iLd 112#12 10#5 6#5),
        mkEvent s2 (iLd 80#12 10#5 7#5), mkEvent s3 (iBltu 16#13 31#5 5#5)].flatMap Event.accesses |>.filter
        fun da => da.write == true) = [] := by
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iLd, iBltu]; simp
    by_cases hEpAct : currentEpoch mRef a < validatorActivationEpoch mRef a idx
    · -- Branch 1: ep < act -> jump to loopOff p + 0x1c (inactive)
      have hlt1 : (s3.reg 31#5).toNat < (s3.reg 5#5).toNat := hCmp1.mpr hEpAct
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (loopOff p + 0x1c) := by
        rw [hs4_def]; simp only [hlt1, ite_true]
        rw [hs3_pc, show (16#13 : BitVec 13).signExtend 64 = 16#64 from by decide,
          BitVec.add_assoc, ← BitVec.ofNat_add, show loopOff p + 0x0c + 16 = loopOff p + 0x1c from by omega]
      have hInact : isActiveAt mRef a idx = false := by
        unfold isActiveAt; simp [Nat.not_le_of_lt hEpAct]
      have hNoCarry : ¬ 2 ^ 64 ≤ acc := Nat.not_le_of_lt hAcc
      have hsumEq : acc + sumActiveBalancesRem mRef a rem' (idx + 1) = acc + sumActiveBalancesRem mRef a (rem' + 1) idx := by
        simp [sumActiveBalancesRem, hInact]
      obtain ⟨mN, sN, evsT, hLiftT, hbN, haN, hLenT, hTPcs, hTgtT, hSpT, hRdT, hWrT, hPcN, hA2N, hOthN, hMemN⟩ :=
        hTail m4 s4 acc hb4 ha4' hs4_pc hs4_mem
          ((hs4_oth 10#5 (by decide) (by decide) (by decide)).trans hA0)
          ((hs4_oth 11#5 (by decide) (by decide) (by decide)).trans hA1)
          ((hs4_oth 12#5 (by decide) (by decide) (by decide)).trans hA2)
          ((hs4_oth 31#5 (by decide) (by decide) (by decide)).trans hT6)
          (fun r h5 h6 h7 _ _ _ => hs4_oth r h5 h6 h7) hAcc hsumEq
      let evsPre := [mkEvent s (iLd 104#12 10#5 5#5), mkEvent s1 (iLd 112#12 10#5 6#5),
        mkEvent s2 (iLd 80#12 10#5 7#5), mkEvent s3 (iBltu 16#13 31#5 5#5)]
      refine ⟨mN, sN, evsPre ++ evsT, fun mPost sPost evsPost hw => by
        rw [List.append_assoc]
        exact SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
          SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
          SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
          SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (hLiftT mPost sPost evsPost hw)))),
        hbN, haN, ?_, ?_, ?_, ?_, ?_, ?_, hPcN, hA2N, hOthN, hMemN⟩
      · simp only [evsPre, List.length_append, List.length_cons, List.length_nil, hLenT, loopSteps, contribution, hInact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hNoCarry, iterSteps, hEpAct]
        omega
      · simp only [evsPre, List.map_append, hTPcs, List.map_cons, List.map_nil, mkEvent, hPc, hs1_pc, hs2_pc, hs3_pc, loopPCs, contribution, hInact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hNoCarry, hEpAct]
      · simp only [evsPre, List.filterMap_append, hTgtT, List.append_nil]; rfl
      · intro ev hev; simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl) | hev'
        · exact rfl
        · exact hs1_oth 2#5 (by decide)
        · exact hs2_oth 2#5 (by decide) (by decide)
        · exact hs3_oth 2#5 (by decide) (by decide) (by decide)
        · exact hSpT ev hev'
      · simp only [evsPre, List.flatMap_append, List.filter_append, hPreRd, hRdT, checkedVisits, hInact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hNoCarry, loopReads, Nat.add_comm 1]
      · simp only [evsPre, List.flatMap_append, List.filter_append, hPreWr, hWrT, List.nil_append]
    · -- act ≤ ep: fall through to bgeu t6(31), t1(6), +12 at loopOff p + 0x10
      have hnot1 : ¬((s3.reg 31#5).toNat < (s3.reg 5#5).toNat) := fun h => hEpAct (hCmp1.mp h)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (loopOff p + 0x10) := by
        rw [hs4_def]; simp only [hnot1, ite_false]; dsimp only [cpuAdvance]
        rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show loopOff p + 0x0c + 4 = loopOff p + 0x10 from by omega]
      obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (iBgeu 12#13 31#5 6#5) := ⟨_, rfl⟩
      have ⟨hb4_0, hb4_1, hb4_2, hb4_3⟩ := linkedByte_of_rWord p hi1 lo1 (loopOff p + 0x10) (by omega) 0x006ff663#32 (cw_lp10 p)
      obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_bgeu m4 s4 hb4 ha4' base (presetTextBytes p) (linkedByte p hi1 lo1)
        (loopOff p + 0x10) (by omega) hWinText hAlign (by omega)
        (fun _ => by rw [hs4_pc]; exact hSpan (loopOff p + 0x10) 4 (by omega))
        (fun _ => by rw [hs4_pc]; exact hSpan (loopOff p + 0x10) 2 (by omega))
        (fun _ => by rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 0x12) 2 (by omega))
        (hs4_mem ▸ hCode) hs4_pc 0x006ff663#32 hb4_0 hb4_1 hb4_2 hb4_3 (by decide)
        12#13 31#5 6#5 (dec_bgeu_skip m4 hb4) (by decide)
      have hs5_def : s5 = { s4 with pc := if (s4.reg 6#5).toNat ≤ (s4.reg 31#5).toNat
          then s4.pc + (12#13 : BitVec 13).signExtend 64 else (cpuAdvance s4 4).pc } := by
        rw [hs5_val]; rfl
      have ha5' : StateAgrees canRead m5 s5 := hs5_def.symm ▸ ha5
      have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; exact hs4_mem
      have hs5_oth : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s5.reg r = s.reg r := fun r hr5 hr6 hr7 => by
        dsimp only [CPU.reg]; rw [hs5_def]; exact hs4_oth r hr5 hr6 hr7
      have hs5_t2 : s5.reg 7#5 = BitVec.ofNat 64 (validatorEffectiveBalance mRef a idx) := by
        dsimp only [CPU.reg]; rw [hs5_def]; dsimp only [CPU.reg]; rw [hs4_def]; exact hs3_t2
      have hCmp2 : ((s4.reg 6#5).toNat ≤ (s4.reg 31#5).toNat) ↔ validatorExitEpoch mRef a idx ≤ currentEpoch mRef a := by
        have hr6 : s4.reg 6#5 = BitVec.ofNat 64 (validatorExitEpoch mRef a idx) := by
          dsimp only [CPU.reg]; rw [hs4_def]; exact hs3_t1
        rw [hr6, hs4_oth 31#5 (by decide) (by decide) (by decide), hT6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hEx_lt, Nat.mod_eq_of_lt hEp_lt]
      by_cases hExEp : validatorExitEpoch mRef a idx ≤ currentEpoch mRef a
      · -- Branch 2a: exit ≤ ep -> jump to loopOff p + 0x1c (inactive)
        have hle2 : (s4.reg 6#5).toNat ≤ (s4.reg 31#5).toNat := hCmp2.mpr hExEp
        have hs5_pc : s5.pc = base + BitVec.ofNat 64 (loopOff p + 0x1c) := by
          rw [hs5_def]; simp only [hle2, ite_true]
          rw [hs4_pc, show (12#13 : BitVec 13).signExtend 64 = 12#64 from by decide,
            BitVec.add_assoc, ← BitVec.ofNat_add, show loopOff p + 0x10 + 12 = loopOff p + 0x1c from by omega]
        have hInact : isActiveAt mRef a idx = false := by
          unfold isActiveAt; simp [Nat.not_lt_of_ge hExEp]
        have hNoCarry : ¬ 2 ^ 64 ≤ acc := Nat.not_le_of_lt hAcc
        have hsumEq : acc + sumActiveBalancesRem mRef a rem' (idx + 1) = acc + sumActiveBalancesRem mRef a (rem' + 1) idx := by
          simp [sumActiveBalancesRem, hInact]
        obtain ⟨mN, sN, evsT, hLiftT, hbN, haN, hLenT, hTPcs, hTgtT, hSpT, hRdT, hWrT, hPcN, hA2N, hOthN, hMemN⟩ :=
          hTail m5 s5 acc hb5 ha5' hs5_pc hs5_mem
            ((hs5_oth 10#5 (by decide) (by decide) (by decide)).trans hA0)
            ((hs5_oth 11#5 (by decide) (by decide) (by decide)).trans hA1)
            ((hs5_oth 12#5 (by decide) (by decide) (by decide)).trans hA2)
            ((hs5_oth 31#5 (by decide) (by decide) (by decide)).trans hT6)
            (fun r h5 h6 h7 _ _ _ => hs5_oth r h5 h6 h7) hAcc hsumEq
        let evsPre := [mkEvent s (iLd 104#12 10#5 5#5), mkEvent s1 (iLd 112#12 10#5 6#5),
          mkEvent s2 (iLd 80#12 10#5 7#5), mkEvent s3 (iBltu 16#13 31#5 5#5), mkEvent s4 (iBgeu 12#13 31#5 6#5)]
        have hPreRd2 : ((evsPre.flatMap Event.accesses).filter fun da => da.write == false) = iterReads mRef a idx := by
          dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
            iLd, iBltu, iBgeu, iterReads]; simp [hA0, hs1_oth 10#5 (by decide), hs2_oth 10#5 (by decide) (by decide)]
        have hPreWr2 : ((evsPre.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
          dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
            iLd, iBltu, iBgeu]; simp
        refine ⟨mN, sN, evsPre ++ evsT, fun mPost sPost evsPost hw => by
          rw [List.append_assoc]
          exact SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
            SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
            SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
            SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
            SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' (hLiftT mPost sPost evsPost hw))))),
          hbN, haN, ?_, ?_, ?_, ?_, ?_, ?_, hPcN, hA2N, hOthN, hMemN⟩
        · simp only [evsPre, List.length_append, List.length_cons, List.length_nil, hLenT, loopSteps, contribution, hInact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hNoCarry, iterSteps,
            hEpAct, hExEp]; omega
        · simp only [evsPre, List.map_append, hTPcs, List.map_cons, List.map_nil, mkEvent, hPc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, loopPCs, contribution, hInact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hNoCarry, hEpAct, hExEp]
        · simp only [evsPre, List.filterMap_append, hTgtT, List.append_nil]; rfl
        · intro ev hev; simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev'
          · exact rfl
          · exact hs1_oth 2#5 (by decide)
          · exact hs2_oth 2#5 (by decide) (by decide)
          · exact hs3_oth 2#5 (by decide) (by decide) (by decide)
          · exact hs4_oth 2#5 (by decide) (by decide) (by decide)
          · exact hSpT ev hev'
        · simp only [List.flatMap_append, List.filter_append, hPreRd2, hRdT, checkedVisits, hInact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hNoCarry, loopReads, Nat.add_comm 1]
        · simp only [List.flatMap_append, List.filter_append, hPreWr2, hWrT, List.nil_append]
      · -- Branch 2b: act ≤ ep ∧ ep < exit -> active -> c.add a2(12), t2(7) at loopOff p + 0x14
        have hnot2 : ¬((s4.reg 6#5).toNat ≤ (s4.reg 31#5).toNat) := fun h => hExEp (hCmp2.mp h)
        have hs5_pc : s5.pc = base + BitVec.ofNat 64 (loopOff p + 0x14) := by
          rw [hs5_def]; simp only [hnot2, ite_false]; dsimp only [cpuAdvance]
          rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show loopOff p + 0x10 + 4 = loopOff p + 0x14 from by omega]
        obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (iCadd 7#5 12#5) := ⟨_, rfl⟩
        obtain ⟨m6, hm6, hb6, ha6⟩ := step_rvc_gpr m5 s5 hb5 ha5' base (presetTextBytes p) (linkedByte p hi1 lo1)
          (loopOff p + 0x14) (by omega) hWinText hAlign (by omega)
          (by rw [hs5_pc]; exact hSpan (loopOff p + 0x14) 2 (by omega))
          (fun _ => by rw [hs5_pc]; exact hSpan (loopOff p + 0x14) 4 (by omega))
          (hs5_mem ▸ hCode) hs5_pc 0x93b2#16 (by rw [hL (loopOff p + 0x14) (by omega)]; exact ch_lp14 p) (by decide)
          (iCadd 7#5 12#5) (.Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 7#5, .Regidx 7#5, .ADD)))
          7#5 (s5.reg 7#5 + s5.reg 12#5) (dec_cadd_7_12 m5 hb5)
          (by dsimp only [executeSupported, executeScalar, iCadd]; rfl)
          (by
            have he := exec_RTYPE (setNextPC m5 (cpuAdvance s5 2).pc) s5 (ha5'.regs.next _) 12#5 7#5 7#5 .ADD
            dsimp only at he; exact he)
        have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 7#5 (s5.reg 7#5 + s5.reg 12#5) := by rw [hs6_val]; rfl
        have ha6' : StateAgrees canRead m6 s6 := hs6_def.symm ▸ ha6
        have hs6_pc : s6.pc = base + BitVec.ofNat 64 (loopOff p + 0x16) := by
          rw [hs6_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
          rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show loopOff p + 0x14 + 2 = loopOff p + 0x16 from by omega]
        have hs6_t2 : s6.reg 7#5 = BitVec.ofNat 64 (acc + validatorEffectiveBalance mRef a idx) := by
          rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
            hs5_oth 12#5 (by decide) (by decide) (by decide), hA2, hs5_t2, ← BitVec.ofNat_add, Nat.add_comm]
        have hs6_oth : ∀ r, r ≠ 7#5 → s6.reg r = s5.reg r := fun r hr => by
          rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
        have hs6_mem : s6.mem = s.mem := by rw [hs6_def]; exact hs5_mem
        have hAct : isActiveAt mRef a idx = true := by
          unfold isActiveAt
          have h1 : validatorActivationEpoch mRef a idx ≤ currentEpoch mRef a := by omega
          have h2 : currentEpoch mRef a < validatorExitEpoch mRef a idx := by omega
          simp [h1, h2]
        have hsumEq : (acc + validatorEffectiveBalance mRef a idx) + sumActiveBalancesRem mRef a rem' (idx + 1) =
            acc + sumActiveBalancesRem mRef a (rem' + 1) idx := by
          simp [sumActiveBalancesRem, hAct]; omega

        obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep s6 (iBltu 60#13 7#5 12#5) := ⟨_, rfl⟩
        have ⟨hbo_0, hbo_1, hbo_2, hbo_3⟩ :=
          linkedByte_of_rWord p hi1 lo1 (loopOff p + 0x16) (by omega) 0x02c3ee63#32 (cw_lp16 p)
        obtain ⟨m7, hm7, hb7, ha7⟩ := step_base_bltu m6 s6 hb6 ha6' base (presetTextBytes p) (linkedByte p hi1 lo1)
          (loopOff p + 0x16) (by omega) hWinText hAlign (by omega)
          (fun _ => by rw [hs6_pc]; exact hSpan (loopOff p + 0x16) 4 (by omega))
          (fun _ => by rw [hs6_pc]; exact hSpan (loopOff p + 0x16) 2 (by omega))
          (fun _ => by rw [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (loopOff p + 0x18) 2 (by omega))
          (hs6_mem ▸ hCode) hs6_pc 0x02c3ee63#32 hbo_0 hbo_1 hbo_2 hbo_3 (by decide)
          60#13 7#5 12#5 (dec_bltu_overflow m6 hb6)
          (by
            rw [hs6_pc, show (60#13 : BitVec 13).signExtend 64 = 60#64 from by decide,
              BitVec.add_assoc, ← BitVec.ofNat_add]
            have hlt : loopOff p + 0x16 + 60 < presetTextBytes p := by cases p <;> decide
            exact access0_of_mod2_local (mod2_of_mod4_even hAlign (by have := hWinText.noWrap; omega) (by omega)))
        have hs7_def : s7 = { s6 with pc := if (s6.reg 7#5).toNat < (s6.reg 12#5).toNat
          then s6.pc + 60#64 else (cpuAdvance s6 4).pc } := by rw [hs7_val]; rfl
        have ha7' : StateAgrees canRead m7 s7 := hs7_def.symm ▸ ha7
        have hs7_oth : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s7.reg r = s.reg r := by
          intro r h5 h6 h7
          rw [hs7_def, cpu_with_pc_reg, hs6_oth r h7, hs5_oth r h5 h6 h7]
        have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; exact hs6_mem
        have hCarry : (s6.reg 7#5).toNat < (s6.reg 12#5).toNat ↔
            2 ^ 64 ≤ acc + validatorEffectiveBalance mRef a idx := by
          have heff : validatorEffectiveBalance mRef a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt mRef _
          rw [hs6_t2, hs6_oth 12#5 (by decide), hs5_oth 12#5 (by decide) (by decide) (by decide), hA2,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAcc]
          by_cases h : acc + validatorEffectiveBalance mRef a idx < 2 ^ 64
          · rw [Nat.mod_eq_of_lt h]; omega
          · rw [Nat.mod_eq_sub_mod (by omega : 2 ^ 64 ≤ acc + validatorEffectiveBalance mRef a idx),
              Nat.mod_eq_of_lt (by omega : acc + validatorEffectiveBalance mRef a idx - 2 ^ 64 < 2 ^ 64)]
            omega
        let evsPre := [mkEvent s (iLd 104#12 10#5 5#5), mkEvent s1 (iLd 112#12 10#5 6#5),
          mkEvent s2 (iLd 80#12 10#5 7#5), mkEvent s3 (iBltu 16#13 31#5 5#5),
          mkEvent s4 (iBgeu 12#13 31#5 6#5), mkEvent s5 (iCadd 7#5 12#5), mkEvent s6 (iBltu 60#13 7#5 12#5)]
        have hLiftPre : ∀ mPost sPost evsPost, SailDWalk canRead 0 m7 s7 mPost sPost evsPost →
            SailDWalk canRead 0 m s mPost sPost (evsPre ++ evsPost) := by
          intro mPost sPost evsPost hw
          exact SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
            SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
            SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
            SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
            SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' (
            SailDWalk.step (by rfl) (by rfl) hm6 hs6_val ha6' (
            SailDWalk.step (by rfl) (by rfl) hm7 hs7_val ha7' hw))))))
        have hPreSp : ∀ ev ∈ evsPre, ev.sp = s.reg 2#5 := by
          intro ev hev
          simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact hs1_oth 2#5 (by decide)
          · exact hs2_oth 2#5 (by decide) (by decide)
          · exact hs3_oth 2#5 (by decide) (by decide) (by decide)
          · exact hs4_oth 2#5 (by decide) (by decide) (by decide)
          · exact hs5_oth 2#5 (by decide) (by decide) (by decide)
          · exact (hs6_oth 2#5 (by decide)).trans (hs5_oth 2#5 (by decide) (by decide) (by decide))
        have hPreRd3 : ((evsPre.flatMap Event.accesses).filter fun da => da.write == false) = iterReads mRef a idx := by
          dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
            iLd, iBltu, iBgeu, iCadd, iterReads]; simp [hA0, hs1_oth 10#5 (by decide), hs2_oth 10#5 (by decide) (by decide)]
        have hPreWr3 : ((evsPre.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
          dsimp only [evsPre, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
            iLd, iBltu, iBgeu, iCadd]; simp
        have hv : acc + contribution mRef a idx = acc + validatorEffectiveBalance mRef a idx := by
          simp [contribution, hAct]
        by_cases hOv : 2 ^ 64 ≤ acc + validatorEffectiveBalance mRef a idx
        · have hfull : 2 ^ 64 ≤ acc + sumActiveBalancesRem mRef a (rem' + 1) idx := by
            rw [← hsumEq]; omega
          have hs7_pc : s7.pc = base + BitVec.ofNat 64 (overflowOff p) := by
            rw [hs7_def, ite_eq_left (hCarry.mpr hOv), hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hoff : loopOff p + 0x16 + 60 = overflowOff p := by cases p <;> decide
            rw [hoff]
          refine ⟨m7, s7, evsPre, hLiftPre, hb7, ha7', ?_, ?_, rfl, hPreSp, ?_, hPreWr3,
            by rw [ite_eq_left hfull]; exact hs7_pc, fun h => False.elim (Nat.not_lt_of_ge hfull h),
            fun r h5 h6 h7 _ _ _ => hs7_oth r h5 h6 h7, hs7_mem⟩
          · rw [loopSteps, hv, ite_eq_left hOv]; rfl
          · rw [loopPCs, hv, ite_eq_left hOv]
            simp only [evsPre, List.map_cons, List.map_nil, mkEvent, hPc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc]
          · rw [checkedVisits]
            change _ = loopReads mRef a idx (if 2 ^ 64 ≤ acc + contribution mRef a idx then 1 else _)
            rw [hv, ite_eq_left hOv]
            simpa only [loopReads, List.append_nil] using hPreRd3
        · have hs7_pc : s7.pc = base + BitVec.ofNat 64 (loopOff p + 0x1a) := by
            rw [hs7_def, ite_eq_right (fun h => hOv (hCarry.mp h))]
            dsimp only [cpuAdvance]
            rw [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 (iCmv 12#5 7#5) := ⟨_, rfl⟩
          obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_gpr m7 s7 hb7 ha7' base (presetTextBytes p) (linkedByte p hi1 lo1)
            (loopOff p + 0x1a) (by omega) hWinText hAlign (by omega)
            (by rw [hs7_pc]; exact hSpan (loopOff p + 0x1a) 2 (by omega))
            (fun _ => by rw [hs7_pc]; exact hSpan (loopOff p + 0x1a) 4 (by omega))
            (hs7_mem ▸ hCode) hs7_pc 0x861e#16 (by rw [hL (loopOff p + 0x1a) (by omega)]; exact ch_lp1a p) (by decide)
            (iCmv 12#5 7#5) (.Make_instruction_R (.RTYPE (.Regidx 7#5, .Regidx 0#5, .Regidx 12#5, .ADD)))
            12#5 (s7.reg 7#5) (dec_cmv_12_7 m7 hb7)
            (by dsimp only [executeSupported, executeScalar, iCmv]; rfl)
            (by
              have he := exec_RTYPE (setNextPC m7 (cpuAdvance s7 2).pc) s7 (ha7'.regs.next _) 7#5 0#5 12#5 .ADD
              dsimp only at he
              rw [show s7.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he
              exact he)
          have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 12#5 (s7.reg 7#5) := by rw [hs8_val]; rfl
          have ha8' : StateAgrees canRead m8 s8 := hs8_def.symm ▸ ha8
          have hs8_pc : s8.pc = base + BitVec.ofNat 64 (loopOff p + 0x1c) := by
            rw [hs8_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
            rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hs8_oth : ∀ r, r ≠ 12#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → s8.reg r = s.reg r := by
            intro r h12 h5 h6 h7
            rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ h12, cpuAdvance_reg, hs7_oth r h5 h6 h7]
          have hs8_a2 : s8.reg 12#5 = BitVec.ofNat 64 (acc + validatorEffectiveBalance mRef a idx) := by
            rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs7_def, cpu_with_pc_reg, hs6_t2]
          have hs8_mem : s8.mem = s.mem := by rw [hs8_def]; exact hs7_mem
          obtain ⟨mN, sN, evsT, hLiftT, hbN, haN, hLenT, hTPcs, hTgtT, hSpT, hRdT, hWrT, hPcN, hA2N, hOthN, hMemN⟩ :=
            hTail m8 s8 (acc + validatorEffectiveBalance mRef a idx) hb8 ha8' hs8_pc hs8_mem
              ((hs8_oth 10#5 (by decide) (by decide) (by decide) (by decide)).trans hA0)
              ((hs8_oth 11#5 (by decide) (by decide) (by decide) (by decide)).trans hA1) hs8_a2
              ((hs8_oth 31#5 (by decide) (by decide) (by decide) (by decide)).trans hT6)
              (fun r h5 h6 h7 _ _ h12 => hs8_oth r h12 h5 h6 h7) (Nat.lt_of_not_ge hOv) hsumEq
          let ev := mkEvent s7 (iCmv 12#5 7#5)
          refine ⟨mN, sN, evsPre ++ (ev :: evsT), ?_, hbN, haN, ?_, ?_, ?_, ?_, ?_, ?_, hPcN, hA2N, hOthN, hMemN⟩
          · intro mPost sPost evsPost hw
            rw [List.append_assoc]
            exact hLiftPre mPost sPost _ (.step (by rfl) (by rfl) hm8 hs8_val ha8' (hLiftT mPost sPost evsPost hw))
          · rw [loopSteps, hv, ite_eq_right hOv]
            simp only [iterSteps, hEpAct, hExEp, ↓reduceIte, List.length_append, List.length_cons, hLenT]
            change 7 + (3 + loopSteps _ _ _ _ _ + 1) = _
            omega
          · rw [loopPCs, hv, ite_eq_right hOv]
            simp only [evsPre, ev, hTPcs, List.map_cons, mkEvent, hPc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc, hEpAct, hExEp, ↓reduceIte, List.cons_append, List.nil_append]
          · change evsPre.filterMap Event.target ++ (ev :: evsT).filterMap Event.target = []
            simp only [List.filterMap_cons, show ev.target = none from rfl, hTgtT]
            rfl
          · intro e he
            simp only [List.mem_append, List.mem_cons] at he
            rcases he with he | rfl | he
            · exact hPreSp e he
            · exact hs7_oth 2#5 (by decide) (by decide) (by decide)
            · exact hSpT e he
          · rw [checkedVisits]
            change _ = loopReads mRef a idx (if 2 ^ 64 ≤ acc + contribution mRef a idx then 1 else _)
            rw [hv, ite_eq_right hOv, Nat.add_comm 1, loopReads]
            simp only [List.flatMap_append, List.filter_append, hPreRd3, List.flatMap_cons,
              show ev.accesses = [] from rfl, List.nil_append, hRdT, hAct, ↓reduceIte]
          · simp only [List.flatMap_append, List.filter_append, hPreWr3, List.flatMap_cons,
              show ev.accesses = [] from rfl, List.nil_append, hWrT]

private theorem u64At_of_sameBytes (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ k < 8, m1 (BitVec.ofNat 64 (a + k)) = m2 (BitVec.ofNat 64 (a + k))) :
    u64At m1 a = u64At m2 a := by
  have b0 := h 0 (by omega); simp only [Nat.add_zero] at b0
  have b1 := h 1 (by omega); have b2 := h 2 (by omega); have b3 := h 3 (by omega)
  have b4 := h 4 (by omega); have b5 := h 5 (by omega); have b6 := h 6 (by omega); have b7 := h 7 (by omega)
  simp only [u64At, readLE, byteAt, addr, Lantern.Reference.addr, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]

abbrev overflows (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  2 ^ 64 ≤ sumActiveBalances m a

def balanceTailSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if overflows m a then 14 else if effectiveBalanceIncrement < sumActiveBalances m a then 18 else 19

def prePCs (base c1Base c3Base : Addr) (p : Preset) : List Addr :=
  [base, base + 2#64, base + 4#64, base + 6#64, base + 8#64, base + 10#64, base + 12#64, base + 14#64, base + 16#64, base + 18#64, base + 20#64, base + 22#64, base + 24#64, base + 26#64, base + 28#64, base + 30#64, base + 32#64, base + 36#64] ++
  ([c1Base, c1Base + 2#64, c1Base + 4#64, c1Base + 8#64, c1Base + 12#64] ++ ([c3Base, c3Base + 2#64, c3Base + 4#64, c3Base + 6#64, c3Base + 8#64] ++ [c1Base + 16#64, c1Base + 18#64, c1Base + 20#64])) ++
  [base + 40#64, base + 44#64] ++
  (loadsPCs base p) ++
  [base + BitVec.ofNat 64 (postOff p), base + BitVec.ofNat 64 (postOff p + 2), base + BitVec.ofNat 64 (postOff p + 6), base + BitVec.ofNat 64 (postOff p + 8)]

def tailPCs (base : Addr) (m : Lantern.Reference.Memory) (a : Args) : List Addr :=
  if overflows m a then [base + BitVec.ofNat 64 (overflowOff a.preset), base + BitVec.ofNat 64 (overflowOff a.preset + 2), base + BitVec.ofNat 64 (overflowOff a.preset + 4), base + BitVec.ofNat 64 (overflowOff a.preset + 6), base + BitVec.ofNat 64 (overflowOff a.preset + 8), base + BitVec.ofNat 64 (overflowOff a.preset + 10), base + BitVec.ofNat 64 (overflowOff a.preset + 12), base + BitVec.ofNat 64 (overflowOff a.preset + 14), base + BitVec.ofNat 64 (overflowOff a.preset + 16), base + BitVec.ofNat 64 (overflowOff a.preset + 18), base + BitVec.ofNat 64 (overflowOff a.preset + 20), base + BitVec.ofNat 64 (overflowOff a.preset + 22), base + BitVec.ofNat 64 (overflowOff a.preset + 24), base + BitVec.ofNat 64 (overflowOff a.preset + 26)]
  else (if effectiveBalanceIncrement < sumActiveBalances m a then [base + BitVec.ofNat 64 (tailOff a.preset), base + BitVec.ofNat 64 (tailOff a.preset + 4), base + BitVec.ofNat 64 (tailOff a.preset + 8), base + BitVec.ofNat 64 (tailOff a.preset + 14)]
        else [base + BitVec.ofNat 64 (tailOff a.preset), base + BitVec.ofNat 64 (tailOff a.preset + 4), base + BitVec.ofNat 64 (tailOff a.preset + 8), base + BitVec.ofNat 64 (tailOff a.preset + 12), base + BitVec.ofNat 64 (tailOff a.preset + 14)]) ++
       [base + BitVec.ofNat 64 (okEpiOff a.preset), base + BitVec.ofNat 64 (okEpiOff a.preset + 2), base + BitVec.ofNat 64 (okEpiOff a.preset + 4), base + BitVec.ofNat 64 (okEpiOff a.preset + 6), base + BitVec.ofNat 64 (okEpiOff a.preset + 8), base + BitVec.ofNat 64 (okEpiOff a.preset + 10), base + BitVec.ofNat 64 (okEpiOff a.preset + 12), base + BitVec.ofNat 64 (okEpiOff a.preset + 14), base + BitVec.ofNat 64 (okEpiOff a.preset + 16), base + BitVec.ofNat 64 (okEpiOff a.preset + 18), base + BitVec.ofNat 64 (okEpiOff a.preset + 20), base + BitVec.ofNat 64 (okEpiOff a.preset + 22), base + BitVec.ofNat 64 (okEpiOff a.preset + 24), base + BitVec.ofNat 64 (okEpiOff a.preset + 26)]

def controlPCs (base c1Base c3Base : Addr) (m : Lantern.Reference.Memory) (a : Args) : List Addr :=
  if scratchSize m a < requiredScratchSize m a then
    prePCs base c1Base c3Base a.preset ++ [base + BitVec.ofNat 64 (errOff a.preset), base + BitVec.ofNat 64 (errOff a.preset + 2), base + BitVec.ofNat 64 (errOff a.preset + 4), base + BitVec.ofNat 64 (errOff a.preset + 6), base + BitVec.ofNat 64 (errOff a.preset + 8), base + BitVec.ofNat 64 (errOff a.preset + 10), base + BitVec.ofNat 64 (errOff a.preset + 12), base + BitVec.ofNat 64 (errOff a.preset + 14), base + BitVec.ofNat 64 (errOff a.preset + 16), base + BitVec.ofNat 64 (errOff a.preset + 18), base + BitVec.ofNat 64 (errOff a.preset + 20), base + BitVec.ofNat 64 (errOff a.preset + 22), base + BitVec.ofNat 64 (errOff a.preset + 24), base + BitVec.ofNat 64 (errOff a.preset + 26)]
  else prePCs base c1Base c3Base a.preset ++ [base + BitVec.ofNat 64 (postOff a.preset + 12), base + BitVec.ofNat 64 (postOff a.preset + 14), base + BitVec.ofNat 64 (postOff a.preset + 16)] ++
    loopPCs base a.preset m a 0 0 (validatorsCount m a) ++ tailPCs base m a

def allReads (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + 48), 8⟩,
   ⟨false, addr a.scratch, 8⟩,
   ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] ++
  (if scratchSize m a < requiredScratchSize m a then []
   else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))

theorem observedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) :
    ∀ q, q ∈ ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack e q) && !decide (image e q)) →
      spec.readable m a q := by
  obtain ⟨_, hstFit, _, _, hvalFit, hscrBuf, _, _, _, _, _, _, _, _⟩ := hent
  intro q hq
  simp only [List.mem_filter, List.mem_flatMap, allReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨⟨da, hda, hqa⟩, _⟩
  have hda_sub : ∀ (b : Nat) (sz : Nat) (hfit : Fits b sz) (hmem : ∀ p, Within b sz p → spec.readable m a p),
      ∀ p ∈ DataAccess.addresses ⟨false, addr b, sz⟩, spec.readable m a p := fun b sz hfit hmem p hp => by
    obtain ⟨j, hj, rfl⟩ := by simpa [DataAccess.addresses] using hp
    apply hmem; unfold Within Lantern.Reference.addr; unfold Fits at hfit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rcases hda with (rfl | rfl | rfl | rfl) | hlp
  · have h48 : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    refine hda_sub (a.state + 48) 8 (by unfold Fits at hstFit ⊢; omega)
      (fun p hp => Or.inl (by unfold Within at hp ⊢; omega)) q hqa
  · refine hda_sub a.scratch 8 (by obtain ⟨_, h8s, hfs⟩ := hscrBuf; unfold Fits at hfs ⊢; omega)
      (fun p hp => Or.inr (Or.inr hp)) q hqa
  · have hvc_fit : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    refine hda_sub (a.state + validatorsCountOffset a.preset) 8 (by unfold Fits at hstFit ⊢; omega)
      (fun p hp => Or.inl (by unfold Within at hp ⊢; omega)) q hqa
  · have hvo_le : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    refine hda_sub (a.state + validatorsOffset a.preset) 8 (by unfold Fits at hstFit ⊢; omega)
      (fun p hp => Or.inl (by unfold Within at hp ⊢; omega)) q hqa
  · split at hlp
    · simp at hlp
    · have hmem_lp : ∀ rem idx, idx + rem ≤ validatorsCount m a →
          da ∈ loopReads m a idx rem → ∃ i < validatorsCount m a,
            da = ⟨false, addr (validatorAddr m a i) + 104#64, 8⟩ ∨
            da = ⟨false, addr (validatorAddr m a i) + 112#64, 8⟩ ∨
            da = ⟨false, addr (validatorAddr m a i) + 80#64, 8⟩ := by
        intro rem; induction rem with
        | zero => intro idx _ h; simp [loopReads] at h
        | succ rem' ih =>
          intro idx hsum h; simp only [loopReads, iterReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with (rfl | rfl | rfl) | h'
          · exact ⟨idx, by omega, Or.inl rfl⟩
          · exact ⟨idx, by omega, Or.inr (Or.inl rfl)⟩
          · exact ⟨idx, by omega, Or.inr (Or.inr rfl)⟩
          · exact ih (idx + 1) (by omega) h'
      obtain ⟨i, hi, hdi⟩ := hmem_lp (checkedVisits m a 0 0 (validatorsCount m a)) 0 (by simpa using checkedVisits_le m a 0 0 _) hlp
      have hvb : validatorAddr m a i + validatorMemBytes ≤ a.state + validatorsPartOffset m a + validatorMemBytes * validatorsCount m a := by
        unfold validatorAddr validatorAddrAt validatorsPartOffset
        have hmul : validatorMemBytes * (i + 1) ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ (by omega)
        have hsucc : validatorMemBytes * (i + 1) = validatorMemBytes * i + validatorMemBytes := Nat.mul_succ _ _
        omega
      have hvge : a.state + validatorsPartOffset m a ≤ validatorAddr m a i := by unfold validatorAddr validatorAddrAt validatorsPartOffset; omega
      have hvfit : Fits (validatorAddr m a i) validatorMemBytes := by
        unfold Fits at hvalFit ⊢
        have : validatorMemBytes = 128 := rfl
        rw [this] at hvalFit hvb ⊢
        omega
      have hda_off : ∀ off, off + 8 ≤ validatorMemBytes →
          da = ⟨false, addr (validatorAddr m a i) + BitVec.ofNat 64 off, 8⟩ →
          spec.readable m a q := fun off h128 heq => by
        rw [heq, show addr (validatorAddr m a i) + BitVec.ofNat 64 off = addr (validatorAddr m a i + off) from by
          simp [Lantern.Reference.addr, ← BitVec.ofNat_add]] at hqa
        refine hda_sub (validatorAddr m a i + off) 8 (by unfold Fits at hvfit ⊢; omega)
          (fun p hp => Or.inr (Or.inl (by unfold Within at hp ⊢; omega))) q hqa
      rcases hdi with h | h | h
      · exact hda_off 104 (by unfold validatorMemBytes; omega) h
      · exact hda_off 112 (by unfold validatorMemBytes; omega) h
      · exact hda_off 80 (by unfold validatorMemBytes; omega) h


/-- Observe only data accesses from the enclosing frame. CPU, Sail state,
    instruction count, stack bound and call targets are those of the callee. -/
def projectFor (e viewer : Env) (f : CPU) (evs : List Event) : Lantern.Contract.Run where
  status := (f.reg 10).toNat
  after := f.mem
  reads := dataBytes viewer false evs
  writes := dataBytes viewer true evs
  calls := calls e evs
  effects := []
  stack := stackUse e evs
  steps := evs.length

private theorem preReadsValid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) :
    ∀ q, q ∈ ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack e q) && !decide (image e q)) →
      spec.readable m a q ∨ spec.writable m a q ∨ spec.resourceFootprint m a q := by
  exact fun q hq => Or.inl (observedReads e m a hent q hq)

private theorem epReads_filt_nil (e : Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p)
    (hSpFit112 : Fits (e.cpu.reg 2#5 - 112#64).toNat 112)
    (hStackWithin : ∀ d (sz : Nat), d ≤ 128 → sz ≤ d →
      ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat sz q → stack e q) :
    ∀ spX, spX = e.cpu.reg 2#5 - 112#64 →
      (((epilogueReads spX).flatMap DataAccess.addresses).filter fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
  intro spX hspX; subst hspX
  rw [List.filter_eq_nil_iff]; intro q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro ⟨hns, _⟩; apply hns; apply incl; apply hStackWithin 112 112 (by omega) (by omega)
  simp only [epilogueReads, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, DataAccess.addresses,
    List.mem_map, List.mem_range] at hq
  have hst_mem : ∀ (off : Nat), off + 8 ≤ 112 → ∀ q, (∃ j < 8, (e.cpu.reg 2#5 - 112#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 j = q) →
      Within (e.cpu.reg 2#5 - 112#64).toNat 112 q := fun off hoff q ⟨j, hj, hqj⟩ => by
    subst hqj; unfold Within; unfold Fits at hSpFit112
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsum : (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (off + j)).toNat = (e.cpu.reg 2#5 - 112#64).toNat + (off + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsum]; omega
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact hst_mem 16 (by decide) q hq
  · exact hst_mem 24 (by decide) q hq
  · exact hst_mem 32 (by decide) q hq
  · exact hst_mem 40 (by decide) q hq
  · exact hst_mem 48 (by decide) q hq
  · exact hst_mem 56 (by decide) q hq
  · exact hst_mem 64 (by decide) q hq
  · exact hst_mem 72 (by decide) q hq
  · exact hst_mem 80 (by decide) q hq
  · exact hst_mem 88 (by decide) q hq
  · exact hst_mem 96 (by decide) q hq

set_option maxHeartbeats 1600000 in
private theorem eval_pre (e : Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (c1Base c3Base : Addr) (link : LinkedAt e a.preset c1Base c3Base) :
    ∃ mQ4 sQ4 evsPre hi1 lo1,
      (∀ mPost sPost evsPost,
        SailDWalk e.canRead 0 mQ4 sQ4 mPost sPost evsPost →
        SailDWalk e.canRead 0 e.sail e.cpu mPost sPost (evsPre ++ evsPost)) ∧
      ScalarBoard mQ4 ∧ StateAgrees e.canRead mQ4 sQ4 ∧
      RAMWindow e.base (fetchTextBytes a.preset) ∧ e.base.toNat % 4 = 0 ∧
      (∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true) ∧
      (∀ i < presetTextBytes a.preset, sQ4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 i) ∧
      (∀ q, spec.readable m a q → sQ4.mem q = m q) ∧
      (∀ q, ¬stack e q → sQ4.mem q = m q) ∧
      read64Mem sQ4.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = e.cpu.reg 1#5 ∧
      (∀ k r, (k, r) ∈ [(3, 9), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (12, 26)] →
        read64Mem sQ4.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      read64Mem sQ4.mem (e.cpu.reg 2#5 - 112#64) = BitVec.ofNat 64 (currentEpoch m a) ∧
      evsPre.length = 45 ∧
      evsPre.map Event.pc = prePCs e.base c1Base c3Base a.preset ∧
      (∀ evsTail, evsTail.filterMap Event.target = [] →
        calls e (evsPre ++ evsTail) = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"]) ∧
      (∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      (((evsPre.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
          (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
        (([⟨false, addr (a.state + 48), 8⟩, ⟨false, addr a.scratch, 8⟩,
           ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
           ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩]).flatMap DataAccess.addresses).filter
          (fun q => !decide (stack viewer q) && !decide (image viewer q)) ∧
      (((evsPre.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
          (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] ∧
      (scratchSize m a < requiredScratchSize m a → sQ4.pc = e.base + BitVec.ofNat 64 (errOff a.preset)) ∧
      (¬scratchSize m a < requiredScratchSize m a → sQ4.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x0c)) ∧
      sQ4.reg 2#5 = e.cpu.reg 2#5 - 112#64 ∧
      sQ4.reg 10#5 = addr (validatorAddr m a 0) ∧
      sQ4.reg 11#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      sQ4.reg 19#5 = addr a.out ∧
      (∀ r ∈ [3, 4, 8, 27], sQ4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      Fits (e.cpu.reg 2#5 - 112#64).toNat 112 ∧
      (∀ d (sz : Nat), d ≤ 128 → sz ≤ d →
        ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat sz q → stack e q) ∧
      (∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8) ∧
      (∀ k, 2 ≤ k → k ≤ 12 → (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0) ∧
      (∀ k, 2 ≤ k → k ≤ 12 → canReadSpan e.canRead (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8 = true) ∧
      RAMWindow (e.cpu.reg 2#5 - 112#64) 8 ∧
      (e.cpu.reg 2#5 - 112#64).toNat % 8 = 0 ∧
      canReadSpan e.canRead (e.cpu.reg 2#5 - 112#64) 8 = true ∧
      (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 112#64)).toNat = 112 := by
  obtain ⟨hst8, hstFit, hvoGe, hvo8, hvalFit, hscrBuf, hout8, houtFit,
    _, _, _, _, _, _⟩ := hent
  rcases hadm with ⟨⟨_, hBaseAdm⟩, hCP, _⟩
  rcases hCP with ⟨htext, heo, hboard_eq, hview_eq, himg_eq, hram1, hexec_eq,
    _⟩
  rcases link with ⟨hi1, hi3, lo1, lo3, hname1, hname3, hcall1, hcall3, hplaced_eq,
    hc1Win, hc1Align, hc1CR, hc1Disj, hcode1, hc3Win, hc3Align, hc3CR, hc3Disj, hcode3⟩
  have hBoard0 : ScalarBoard e.sail := hboard_eq ▸ hBaseAdm.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hview_eq ▸ hBaseAdm.view
  obtain ⟨hWin, hAlign, hCode⟩ := hplaced_eq ▸ hBaseAdm.placed
  have hCR : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := fun q hq =>
    (himg_eq ▸ hBaseAdm.imageRead) q (by unfold image; rw [htext]; exact hq)
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hBaseAdm.pc, heo]
  have hA0_0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, Lantern.Reference.GetTotalActiveBalance.argsList] using
      hBaseAdm.argRegs 0 (by simp [argsList, Lantern.Reference.GetTotalActiveBalance.argsList])
  have hA1_0 : e.cpu.reg 11#5 = addr a.scratch := by
    simpa [argsList, Lantern.Reference.GetTotalActiveBalance.argsList] using
      hBaseAdm.argRegs 1 (by simp [argsList, Lantern.Reference.GetTotalActiveBalance.argsList])
  have hA2_0 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, Lantern.Reference.GetTotalActiveBalance.argsList] using
      hBaseAdm.argRegs 2 (by simp [argsList, Lantern.Reference.GetTotalActiveBalance.argsList])
  have hBound128 : e.bound = 128 := by rw [hBaseAdm.stackBound]; rfl
  have hSpAlign16 : (e.cpu.reg 2#5).toNat % 16 = 0 := hBaseAdm.spAligned
  have hSpRAM : 0x80000000 + 128 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [spec, GetTotalActiveBalance.spec, GetTotalActiveBalance.stackBytes] using hBaseAdm.stackRAM
  have hSpSubSub112 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 112#64)).toNat = 112 := by
    have h112 : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
        show (112#64 : Addr).toNat = 112 from rfl]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h112]; omega)), h112]; omega
  have hSpSubSub128 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 128#64)).toNat = 128 := by
    have h128 : (e.cpu.reg 2#5 - 128#64).toNat = (e.cpu.reg 2#5).toNat - 128 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (128#64 : Addr).toNat = 128 from rfl]; omega)),
        show (128#64 : Addr).toNat = 128 from rfl]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h128]; omega)), h128]; omega
  have hStackWithin : ∀ d (sz : Nat), d ≤ 128 → sz ≤ d →
      ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat sz q → stack e q := by
    intro d sz hd hsz q hq
    unfold stack; rw [hBound128, show (2 : BitVec 5) = 2#5 from rfl]
    unfold Within at hq
    have hd_sub : (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat = (e.cpu.reg 2#5).toNat - d := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    rw [hd_sub] at hq
    omega
  have hSpFit112 : Fits (e.cpu.reg 2#5 - 112#64).toNat 112 := by
    unfold Fits
    have hsub : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
        show (112#64 : Addr).toNat = 112 from rfl]
    omega
  have hSpSlotWin : ∀ d, d ≤ 128 → (∀ sz, sz ≤ d → RAMWindow (e.cpu.reg 2#5 - BitVec.ofNat 64 d) sz) := by
    intro d hd sz hsz
    have hsub : (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat = (e.cpu.reg 2#5).toNat - d := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    unfold RAMWindow; omega
  have hSpWin112 : ∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8 := by
    intro k hk1 hk2
    have hsum : (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat = (e.cpu.reg 2#5 - 112#64).toNat + 8 * k := by
      unfold Fits at hSpFit112
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hw := hSpSlotWin 112 (by omega) 112 (by omega)
    unfold RAMWindow at hw ⊢; omega
  have hSpAlign112 : ∀ k, 2 ≤ k → k ≤ 12 → (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
    intro k hk1 hk2
    unfold Fits at hSpFit112
    have hsub : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
        show (112#64 : Addr).toNat = 112 from rfl]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 112 + 8 * k < 2 ^ 64)]
    omega
  have hSpCR112 : ∀ k, 2 ≤ k → k ≤ 12 → canReadSpan e.canRead (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8 = true := by
    intro k hk1 hk2
    refine canReadSpan_of_forall _ 8 (fun j hj => (hBaseAdm.stackPerm _ ?_).1)
    apply hStackWithin 112 112 (by omega) (by omega)
    unfold Within; unfold Fits at hSpFit112
    have hsum : (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat = (e.cpu.reg 2#5 - 112#64).toNat + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsum, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hSpDisjCode112 : ∀ q, Within (e.cpu.reg 2#5 - 112#64).toNat 112 q → ¬Within e.base.toNat (fetchTextBytes a.preset) q := by
    intro q hq him
    apply (hBaseAdm.stackApart q (hStackWithin 112 112 (by omega) (by omega) q hq)).1
    unfold image; rw [htext]; exact him
  have hC1Align : c1Base.toNat % 2 = 0 := by omega
  -- 1. Prologue
  obtain ⟨mP, sP, evsP, hLiftP, hbP, haP, hLenP, hPpcs, hTgtP, hSpP, hRdP, hWrP, hPcP, hRaP, hSpValP,
      hS1P, hA0P, hA1P, hS2P, hS3P, hPresP, hMemOutP, hRaSlotP, hSavedP⟩ :=
    eval_prologue e.sail e.cpu a.preset e.base c1Base hi1 lo1 hBoard0 hAgree0 hWin hAlign hCR hCode hPc0
      hSpFit112 hSpWin112 hSpAlign112 hSpDisjCode112 hcall1 hC1Align
  -- 2. Callee c1
  have hSp128_eq : sP.reg 2#5 - 16#64 = e.cpu.reg 2#5 - 128#64 := by
    rw [hSpValP]; apply BitVec.eq_of_toNat_eq
    have h112 : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
        show (112#64 : Addr).toNat = 112 from rfl]
    have h128 : (e.cpu.reg 2#5 - 128#64).toNat = (e.cpu.reg 2#5).toNat - 128 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (128#64 : Addr).toNat = 128 from rfl]; omega)),
        show (128#64 : Addr).toNat = 128 from rfl]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h112, show (16#64 : Addr).toNat = 16 from rfl]; omega)),
      h112, h128, show (16#64 : Addr).toNat = 16 from rfl]
    omega
  have hSpWin1 : RAMWindow (sP.reg 2#5 - 16#64) 8 := hSp128_eq ▸ hSpSlotWin 128 (by omega) 8 (by omega)
  have hSpAlign1 : (sP.reg 2#5 - 16#64).toNat % 8 = 0 := by
    rw [hSp128_eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (128#64 : Addr).toNat = 128 from rfl]; omega)),
      show (128#64 : Addr).toNat = 128 from rfl]
    omega
  have hSpCR1 : canReadSpan e.canRead (sP.reg 2#5 - 16#64) 8 = true := by
    refine canReadSpan_of_forall _ 8 (fun j hj => (hBaseAdm.stackPerm _ ?_).1)
    apply hStackWithin 128 8 (by omega) (by omega)
    unfold Within; rw [← hSp128_eq]
    have hw := hSpWin1.noWrap; unfold Fits at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpDisjC1Code : ∀ q, Within (sP.reg 2#5 - 16#64).toNat 8 q →
      ¬Within c1Base.toNat 24 q ∧ ¬Within c3Base.toNat 10 q := by
    intro q hq
    have hstk : stack e q := hStackWithin 128 8 (by omega) (by omega) q (hSp128_eq ▸ hq)
    refine ⟨?_, ?_⟩
    · exact fun hc => (hc1Disj q hc).2.1 hstk
    · exact fun hc => (hc3Disj q (by unfold Within at hc ⊢; omega)).2.1 hstk
  have hSlot48 : 48 + 8 ≤ beaconStateMinBytes a.preset := by
    have : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold beaconStateSlotOffset at this; exact this
  have hSlotFit8 : Fits (sP.reg 10#5 + 48#64).toNat 8 := by
    rw [hA0P, hA0_0]; unfold Fits at hstFit ⊢
    simp only [Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat, show (48#64 : Addr).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.state + 48 < 2 ^ 64)]
    omega
  have hSlotInSt : ∀ j < 8, Within a.state (beaconStateMinBytes a.preset) ((sP.reg 10#5 + 48#64) + BitVec.ofNat 64 j) := by
    intro j hj; unfold Within; rw [hA0P, hA0_0]; unfold Fits at hstFit
    have ha48 : (addr a.state + 48#64).toNat = a.state + 48 := by
      simp only [Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (48#64 : Addr).toNat = 48 from rfl,
        Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.state + 48 < 2 ^ 64)]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha48, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hSlotWin : RAMWindow (sP.reg 10#5 + 48#64) 8 :=
    ramWindow_8_of_canRead hram1 _ hSlotFit8 (fun j hj => hBaseAdm.readPerm _ (Or.inl (hSlotInSt j hj)))
  have hSlotAlign : (sP.reg 10#5 + 48#64).toNat % 8 = 0 := by
    rw [hA0P, hA0_0]; unfold Fits at hstFit
    rw [Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64), show (48#64 : Addr).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega : a.state + 48 < 2 ^ 64)]
    omega
  have hSlotCR : canReadSpan e.canRead (sP.reg 10#5 + 48#64) 8 = true :=
    canReadSpan_of_forall _ 8 (fun j hj => hBaseAdm.readPerm _ (Or.inl (hSlotInSt j hj)))
  have hSlotDisjSp : ∀ q, Within (sP.reg 10#5 + 48#64).toNat 8 q → ¬Within (sP.reg 2#5 - 16#64).toNat 8 q := by
    intro q hq hsp
    have hstk := hStackWithin 128 8 (by omega) (by omega) q (hSp128_eq ▸ hsp)
    apply (hBaseAdm.stackApart q hstk).2.1
    refine Or.inl ?_
    unfold Within at hq ⊢; rw [hA0P, hA0_0] at hq; unfold Fits at hstFit
    have ha48 : (addr a.state + 48#64).toNat = a.state + 48 := by
      simp only [Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (48#64 : Addr).toNat = 48 from rfl,
        Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.state + 48 < 2 ^ 64)]
    rw [ha48] at hq; omega
  have hTmpWin : RAMWindow (sP.reg 11#5) 8 := hA1P ▸ hSpSlotWin 112 (by omega) 8 (by omega)
  have hTmpAlign : (sP.reg 11#5).toNat % 8 = 0 := by
    rw [hA1P, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
      show (112#64 : Addr).toNat = 112 from rfl]
    omega
  have hTmpCR : canReadSpan e.canRead (e.cpu.reg 2#5 - 112#64) 8 = true := by
    refine canReadSpan_of_forall _ 8 (fun j hj => (hBaseAdm.stackPerm _ ?_).1)
    apply hStackWithin 112 8 (by omega) (by omega)
    unfold Within; have hw := (hSpSlotWin 112 (by omega) 8 (by omega)).noWrap; unfold Fits at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hTmpDisjCode : ∀ q, Within (sP.reg 11#5).toNat 8 q →
      ¬Within c1Base.toNat 24 q ∧ ¬Within c3Base.toNat 10 q := by
    intro q hq
    have hstk : stack e q := hStackWithin 112 8 (by omega) (by omega) q (hA1P ▸ hq)
    refine ⟨?_, ?_⟩
    · exact fun hc => (hc1Disj q hc).2.1 hstk
    · exact fun hc => (hc3Disj q (by unfold Within at hc ⊢; omega)).2.1 hstk
  have hTmpDisjSp : ∀ q, Within (sP.reg 11#5).toNat 8 q → ¬Within (sP.reg 2#5 - 16#64).toNat 8 q := by
    intro q hq hsp
    unfold Within at hq hsp; rw [hA1P] at hq
    have h112 : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
        show (112#64 : Addr).toNat = 112 from rfl]
    have h128 : (sP.reg 2#5 - 16#64).toNat = (e.cpu.reg 2#5).toNat - 128 := by
      rw [hSp128_eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (128#64 : Addr).toNat = 128 from rfl]; omega)),
        show (128#64 : Addr).toNat = 128 from rfl]
    rw [h112] at hq; rw [h128] at hsp; omega
  have hCode1_sP : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
      sP.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := by
    intro i hi
    have hn112 : ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 (c1Base + BitVec.ofNat 64 i) := by
      intro hq
      have hstk := hStackWithin 112 112 (by omega) (by omega) _ hq
      have hi24 : i < 24 := by
        have : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl
        omega
      refine (hc1Disj (c1Base + BitVec.ofNat 64 i) ?_).2.1 hstk
      unfold Within; have hw := hc1Win.noWrap; unfold Fits at hw
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hMemOutP _ hn112]; exact hcode1 i hi
  have hCode3_sP : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset).size,
      sP.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset)[i]!.toBitVec := by
    intro i hi
    have hn112 : ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 (c3Base + BitVec.ofNat 64 i) := by
      intro hq
      have hstk := hStackWithin 112 112 (by omega) (by omega) _ hq
      have hi10 : i < 10 := by
        have : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset).size = 10 := by
          cases a.preset <;> decide
        omega
      refine (hc3Disj (c3Base + BitVec.ofNat 64 i) ?_).2.1 hstk
      unfold Within; have hw := hc3Win.noWrap; unfold Fits at hw
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hMemOutP _ hn112]; exact hcode3 i hi
  have hRaP2 : (e.base + 0x28#64).toNat % 2 = 0 := by
    have hft : 228 ≤ fetchTextBytes a.preset := by cases a.preset <;> decide
    have := hWin.noWrap; unfold Fits at this
    have h40eq : (e.base + 0x28#64).toNat = e.base.toNat + 40 := by
      rw [BitVec.toNat_add, show (0x28#64 : Addr).toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [h40eq]; omega
  obtain ⟨mC1, sC1, evsC1, hLiftC1, hbC1, haC1, hPcC1, hSpC1_eq, _, hC1Oth, hMemOutC1, hEpochMem,
      hLenC1, hC1pcs, hTgtC1, hSpC1, hRdC1, hWrC1⟩ :=
    c1_run mP sP a.preset c1Base c3Base hi3 lo3 (e.base + 0x28#64)
      hbP haP hc1Win hc1Align hc1CR hCode1_sP hc3Win hc3Align hc3CR hCode3_sP hcall3
      hPcP hRaP (hRaP ▸ hRaP2) hSpWin1 hSpAlign1 hSpCR1 hSpDisjC1Code
      hSlotWin hSlotAlign hSlotCR hSlotDisjSp hTmpWin hTmpAlign hTmpDisjCode hTmpDisjSp
  have hC1_outStack : ∀ q, ¬stack e q → sC1.mem q = m q := fun q hnq => by
    have hn16 : ¬Within (sP.reg 2#5 - 16#64).toNat 8 q := fun hq =>
      hnq (hStackWithin 128 8 (by omega) (by omega) q (hSp128_eq ▸ hq))
    have hnTmp : ¬Within (sP.reg 11#5).toNat 8 q := fun hq =>
      hnq (hStackWithin 112 8 (by omega) (by omega) q (hA1P ▸ hq))
    have hn112 : ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 q := fun hq =>
      hnq (hStackWithin 112 112 (by omega) (by omega) q hq)
    rw [hMemOutC1 q hnTmp hn16, hMemOutP q hn112, hBaseAdm.memory]
  have hCode_c1 : ∀ i < presetTextBytes a.preset, sC1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 i := by
    intro i hi
    have hns : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hs => (hBaseAdm.stackApart _ hs).1 (by
      unfold image; rw [htext]; unfold Within; have hw := hWin.noWrap; unfold Fits at hw
      have hpt0 : presetTextBytes a.preset ≤ 230 := by cases a.preset <;> decide
      have hi64 : i < 2 ^ 64 := by omega
      have hft : presetTextBytes a.preset < fetchTextBytes a.preset := by simp [fetchTextBytes]
      have hpt : presetTextBytes a.preset ≤ 230 := by cases a.preset <;> decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hC1_outStack _ hns, ← hBaseAdm.memory]; exact hCode i hi
  have hRead_c1 : ∀ q, spec.readable m a q → sC1.mem q = m q := fun q hq =>
    hC1_outStack q (fun hs => (hBaseAdm.stackApart q hs).2.1 hq)
  have hSlotC1_eq : ∀ k, 2 ≤ k → k ≤ 12 →
      read64Mem sC1.mem (sC1.reg 2#5 + BitVec.ofNat 64 (8 * k)) =
      read64Mem sP.mem (sP.reg 2#5 + BitVec.ofNat 64 (8 * k)) := by
    intro k hk1 hk2
    rw [hSpC1_eq]
    refine read64Mem_eq_of_mem_agree sC1.mem sP.mem _ (hSpValP ▸ hSpWin112 k hk1 hk2).noWrap (fun q hq => ?_)
    have hsum : (sP.reg 2#5 + BitVec.ofNat 64 (8 * k)).toNat = (e.cpu.reg 2#5 - 112#64).toNat + 8 * k := by
      rw [hSpValP]; unfold Fits at hSpFit112
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    unfold Within at hq; rw [hsum] at hq
    refine hMemOutC1 q ?_ ?_
    · unfold Within; rw [hA1P]; omega
    · unfold Within; rw [hSp128_eq]
      have h128 : (e.cpu.reg 2#5 - 128#64).toNat = (e.cpu.reg 2#5).toNat - 128 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (128#64 : Addr).toNat = 128 from rfl]; omega)),
          show (128#64 : Addr).toNat = 128 from rfl]
      have h112 : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Addr).toNat = 112 from rfl]; omega)),
          show (112#64 : Addr).toNat = 112 from rfl]
      rw [h128]; rw [h112] at hq; omega
  have hRaSlotC1 : read64Mem sC1.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = e.cpu.reg 1#5 := by
    have h2 := hSlotC1_eq 2 (by decide) (by decide)
    rw [hSpC1_eq, hSpValP] at h2
    simpa using h2.trans hRaSlotP
  have hSavedC1 : ∀ k r, (k, r) ∈ [(3, 9), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (12, 26)] →
      read64Mem sC1.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) = e.cpu.reg (BitVec.ofNat 5 r) := fun k r hkr => by
    have hk_b : 2 ≤ k ∧ k ≤ 12 := by
      rcases (by simpa using hkr : (k = 3 ∧ r = 9) ∨ (k = 4 ∧ r = 18) ∨ (k = 5 ∧ r = 19) ∨ (k = 6 ∧ r = 20) ∨
        (k = 7 ∧ r = 21) ∨ (k = 8 ∧ r = 22) ∨ (k = 9 ∧ r = 23) ∨ (k = 10 ∧ r = 24) ∨ (k = 11 ∧ r = 25) ∨ (k = 12 ∧ r = 26)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have h := hSlotC1_eq k hk_b.1 hk_b.2
    rw [hSpC1_eq, hSpValP] at h
    exact h.trans (hSavedP k r hkr)
  have hEpochSlotC1 : read64Mem sC1.mem (e.cpu.reg 2#5 - 112#64) = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [← hA1P, hEpochMem, hA0P, hA0_0]
    have hm_eq : read64Mem sP.mem (addr a.state + 48#64) = BitVec.ofNat 64 (u64At m (a.state + 48)) := by
      have hst112_agree : ∀ q, Within (a.state + 48) 8 q → sP.mem q = m q := fun q hq => by
        have hns : ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 q := fun hsp =>
          (hBaseAdm.stackApart q (hStackWithin 112 112 (by omega) (by omega) q hsp)).2.1
            (Or.inl (by unfold Within at hq ⊢; omega))
        rw [hMemOutP q hns, hBaseAdm.memory]
      rw [show addr a.state + 48#64 = addr (a.state + 48) from by
        rw [show (48#64 : Addr) = BitVec.ofNat 64 48 from rfl]
        simp [Lantern.Reference.addr, ← BitVec.ofNat_add]]
      exact read64Mem_eq_of_agree sP.mem m (a.state + 48) (by unfold Fits at hstFit ⊢; omega) hst112_agree
    rw [hm_eq]
    apply BitVec.eq_of_toNat_eq
    have hce_lt := currentEpoch_lt m a
    have hu_lt : u64At m (a.state + 48) < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hce_lt]
    unfold currentEpoch beaconStateSlotOffset
    rw [ComputeEpochAtSlot.ref_eq_shift a.preset _ hu_lt]
    cases a.preset <;> rfl
  have hWinText : RAMWindow e.base (presetTextBytes a.preset) := by
    simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes a.preset) (by cases a.preset <;> decide)
  have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes a.preset → canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
      have := hWin.noWrap; unfold Fits at this
      have hft : fetchTextBytes a.preset ≤ 232 := by cases a.preset <;> decide
      have hoff64 : off + j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt (by omega)]; omega
  have hL : ∀ off, 0x28 ≤ off →
      (linkedByte a.preset hi1 lo1 (off + 1)).append (linkedByte a.preset hi1 lo1 off) = rHalf a.preset off := fun off h1 =>
    lHalf_eq_rHalf a.preset hi1 lo1 off (.inr h1)
  have hC1_s1 : sC1.reg 9#5 = addr a.state := (hC1Oth 9#5 (by decide) (by decide) (by decide)).trans (hS1P.trans hA0_0)
  have hC1_s2 : sC1.reg 18#5 = addr a.scratch := (hC1Oth 18#5 (by decide) (by decide) (by decide)).trans (hS2P.trans hA1_0)
  have hC1_s3 : sC1.reg 19#5 = addr a.out := (hC1Oth 19#5 (by decide) (by decide) (by decide)).trans (hS3P.trans hA2_0)
  have hC1_sp : sC1.reg 2#5 = e.cpu.reg 2#5 - 112#64 := hSpC1_eq.trans hSpValP
  have hC1_pres : ∀ r ∈ [3, 4, 8, 27], sC1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    have hne : BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 := by
      rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide⟩
    exact (hC1Oth _ hne.1 hne.2.1 hne.2.2).trans (hPresP r hr)
  -- 3. Step 0x28: ld t0(5), 0(s2)
  have hScrFit : Fits (addr a.scratch).toNat 8 := by
    obtain ⟨_, _, hf⟩ := hscrBuf
    unfold Fits at hf ⊢; simp only [Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.scratch < 2 ^ 64)]; omega
  have hScrCR : ∀ j < 8, e.canRead (addr a.scratch + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hBaseAdm.readPerm _ (Or.inr (Or.inr (by
      obtain ⟨_, _, hf⟩ := hscrBuf; unfold Fits at hf; unfold Within Lantern.Reference.addr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)))
  have hScrWin : RAMWindow (addr a.scratch) 8 := ramWindow_8_of_canRead hram1 _ hScrFit hScrCR
  have hScrAlign : (addr a.scratch).toNat % 8 = 0 := by
    obtain ⟨ha8, h8, hf⟩ := hscrBuf; unfold Fits at hf
    rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.scratch < 2 ^ 64)]; exact ha8
  have hScrSpan : canReadSpan e.canRead (addr a.scratch) 8 = true := canReadSpan_of_forall _ 8 hScrCR
  obtain ⟨sM1, hsM1_val⟩ : ∃ sM1, sM1 = cpuStep sC1 (iLd 0#12 18#5 5#5) := ⟨_, rfl⟩
  have ⟨hbM0_0, hbM0_1, hbM0_2, hbM0_3⟩ := linkedByte_of_rWord a.preset hi1 lo1 0x28 (by decide) 0x00093283#32 (ch_p18 a.preset)
  have hEaScr : sC1.reg 18#5 + (0#12 : BitVec 12).signExtend 64 = addr a.scratch := by
    rw [hC1_s2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
  obtain ⟨mM1, hmM1, hbM1, haM1⟩ := step_base_load8 mC1 sC1 hbC1 haC1 e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
    0x28 (by cases a.preset <;> decide) hWinText hAlign (by decide)
    (fun _ => by rw [hPcC1]; exact hSpan 0x28 4 (by cases a.preset <;> decide))
    (fun _ => by rw [hPcC1]; exact hSpan 0x28 2 (by cases a.preset <;> decide))
    (fun _ => by rw [hPcC1, BitVec.add_assoc]; exact hSpan 0x2a 2 (by cases a.preset <;> decide))
    hCode_c1 hPcC1 0x00093283#32 hbM0_0 hbM0_1 hbM0_2 hbM0_3 (by decide)
    0#12 18#5 5#5 (dec_ld_0_18_5 mC1 hbC1) (hEaScr ▸ hScrWin) (hEaScr ▸ hScrAlign) (hEaScr ▸ hScrSpan)
  have hsM1_def : sM1 = cpuPut (cpuAdvance sC1 4) 5#5 (read64Mem sC1.mem (sC1.reg 18#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [hsM1_val]; rfl
  have haM1' : StateAgrees e.canRead mM1 sM1 := hsM1_def.symm ▸ haM1
  have hsM1_pc : sM1.pc = e.base + 0x2c#64 := by
    rw [hsM1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hPcC1, BitVec.add_assoc, show (0x28#64 : Addr) + 4#64 = 0x2c#64 from by decide]
  have hsM1_t0 : sM1.reg 5#5 = BitVec.ofNat 64 (scratchSize m a) := by
    rw [hsM1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hEaScr]
    have hagree_scr : ∀ q, Within a.scratch 8 q → sC1.mem q = m q := fun q hq => hRead_c1 q (Or.inr (Or.inr hq))
    have hscr_fit8 : Fits a.scratch 8 := by
      obtain ⟨_, h8, hf⟩ := hscrBuf; unfold Fits at hf ⊢; omega
    rw [read64Mem_eq_of_agree sC1.mem m _ hscr_fit8 hagree_scr]
    rfl
  have hsM1_oth : ∀ r, r ≠ 5#5 → sM1.reg r = sC1.reg r := fun r hr => by
    rw [hsM1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hsM1_mem : sM1.mem = sC1.mem := by rw [hsM1_def]; rfl
  -- 4. Step 0x2c: c.addi t0(5), -8
  obtain ⟨sM2, hsM2_val⟩ : ∃ sM2, sM2 = cpuStep sM1 (iCaddi 0x38#6 5#5) := ⟨_, rfl⟩
  obtain ⟨mM2, hmM2, hbM2, haM2⟩ := step_rvc_gpr mM1 sM1 hbM1 haM1' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
    0x2c (by cases a.preset <;> decide) hWinText hAlign (by decide)
    (by rw [hsM1_pc]; exact hSpan 0x2c 2 (by cases a.preset <;> decide))
    (fun _ => by rw [hsM1_pc]; exact hSpan 0x2c 4 (by cases a.preset <;> decide))
    (hsM1_mem ▸ hCode_c1) hsM1_pc 0x12e1#16 (by rw [hL 0x2c (by decide)]; exact ch_p19 a.preset) (by decide)
    (iCaddi 0x38#6 5#5) (.Make_instruction_I (.ITYPE ((0x38#6 : BitVec 6).signExtend 12, .Regidx 5#5, .Regidx 5#5, .ADDI)))
    5#5 (sM1.reg 5#5 + (0x38#6 : BitVec 6).signExtend 64) (dec_caddi_5_m8 mM1 hbM1)
    (by dsimp only [executeSupported, executeScalar, iCaddi]; rfl)
    (by
      have he := exec_ITYPE (setNextPC mM1 (cpuAdvance sM1 2).pc) sM1 (haM1'.regs.next _)
        ((0x38#6 : BitVec 6).signExtend 12) 5#5 5#5 .ADDI
      dsimp only at he
      rw [show ((0x38#6 : BitVec 6).signExtend 12).signExtend 64 = (0x38#6 : BitVec 6).signExtend 64 from by decide] at he
      exact he)
    (hOk4 := by intro _; cases a.preset <;> decide)
  have hsM2_def : sM2 = cpuPut (cpuAdvance sM1 2) 5#5 (sM1.reg 5#5 + (0x38#6 : BitVec 6).signExtend 64) := by
    rw [hsM2_val]; rfl
  have haM2' : StateAgrees e.canRead mM2 sM2 := hsM2_def.symm ▸ haM2
  have hsM2_pc : sM2.pc = e.base + 0x2e#64 := by
    rw [hsM2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hsM1_pc, BitVec.add_assoc, show (0x2c#64 : Addr) + 2#64 = 0x2e#64 from by decide]
  have h8leScr : 8 ≤ scratchSize m a := hscrBuf.2.1
  have hScr_lt : scratchSize m a < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
  have hsM2_t0 : sM2.reg 5#5 = BitVec.ofNat 64 (scratchSize m a - 8) := by
    rw [hsM2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsM1_t0,
      show (0x38#6 : BitVec 6).signExtend 64 = -8#64 from by decide, ← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 (scratchSize m a)).toNat = scratchSize m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hScr_lt]
    have h2 : (8#64 : Addr).toNat = 8 := rfl
    have h3 : (BitVec.ofNat 64 (scratchSize m a) - 8#64).toNat = scratchSize m a - 8 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, h2]; exact h8leScr)), h1, h2]
    rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : scratchSize m a - 8 < 2 ^ 64)]
  have hsM2_oth : ∀ r, r ≠ 5#5 → sM2.reg r = sC1.reg r := fun r hr => by
    rw [hsM2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hsM1_oth r hr]
  have hsM2_mem : sM2.mem = sC1.mem := by rw [hsM2_def]; exact hsM1_mem
  -- 5. Preset loads
  obtain ⟨mL, sL, evsL, hLiftL, hbL, haL, hLenL, hLpcs, hTgtL, hSpL, hRdL, hWrL, hPcL, hA0L, hA1L, hOthL, hMemL⟩ :=
    eval_preset_loads mM2 sM2 a.preset e.base hi1 lo1 m a rfl hbM2 haM2' hram1 hWin hAlign hCR
      (hsM2_mem ▸ hCode_c1) hsM2_pc ((hsM2_oth 9#5 (by decide)).trans hC1_s1)
      hstFit hst8 (fun q hq => hBaseAdm.readPerm q (Or.inl hq))
      (fun q hq => hsM2_mem ▸ hRead_c1 q (Or.inl hq))
  have hsL_mem : sL.mem = sC1.mem := hMemL.trans hsM2_mem
  have hsL_t0 : sL.reg 5#5 = BitVec.ofNat 64 (scratchSize m a - 8) := (hOthL 5#5 (by decide) (by decide) (by decide)).trans hsM2_t0
  have hsL_s1 : sL.reg 9#5 = addr a.state := (hOthL 9#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 9#5 (by decide)).trans hC1_s1)
  have hsL_s2 : sL.reg 18#5 = addr a.scratch := (hOthL 18#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 18#5 (by decide)).trans hC1_s2)
  have hsL_s3 : sL.reg 19#5 = addr a.out := (hOthL 19#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 19#5 (by decide)).trans hC1_s3)
  have hsL_sp : sL.reg 2#5 = e.cpu.reg 2#5 - 112#64 := (hOthL 2#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 2#5 (by decide)).trans hC1_sp)
  have hpo_ge : 0x28 ≤ postOff a.preset := by cases a.preset <;> decide
  have hpo_lt : postOff a.preset + 0x12 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
  have hpo2 : postOff a.preset % 2 = 0 := by cases a.preset <;> decide
  -- 6. Post-preset setup
  obtain ⟨sQ1, hsQ1_val⟩ : ∃ sQ1, sQ1 = cpuStep sL (iCadd 10#5 9#5) := ⟨_, rfl⟩
  obtain ⟨mQ1, hmQ1, hbQ1, haQ1⟩ := step_rvc_gpr mL sL hbL haL e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
    (postOff a.preset) (by omega) hWinText hAlign hpo2
    (by rw [hPcL]; exact hSpan (postOff a.preset) 2 (by cases a.preset <;> decide))
    (fun _ => by rw [hPcL]; exact hSpan (postOff a.preset) 4 (by cases a.preset <;> decide))
    (hsL_mem ▸ hCode_c1) hPcL 0x9526#16 (by rw [hL (postOff a.preset) hpo_ge]; exact ch_q00 a.preset) (by decide)
    (iCadd 10#5 9#5) (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 10#5, .Regidx 10#5, .ADD)))
    10#5 (sL.reg 10#5 + sL.reg 9#5) (dec_cadd_10_9 mL hbL)
    (by dsimp only [executeSupported, executeScalar, iCadd]; rfl)
    (by
      have he := exec_RTYPE (setNextPC mL (cpuAdvance sL 2).pc) sL (haL.regs.next _) 9#5 10#5 10#5 .ADD
      dsimp only at he; exact he)
    (hOk4 := by intro _; cases a.preset <;> decide)
  have hsQ1_def : sQ1 = cpuPut (cpuAdvance sL 2) 10#5 (sL.reg 10#5 + sL.reg 9#5) := by rw [hsQ1_val]; rfl
  have haQ1' : StateAgrees e.canRead mQ1 sQ1 := hsQ1_def.symm ▸ haQ1
  have hsQ1_pc : sQ1.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x02) := by
    rw [hsQ1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hPcL, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsQ1_a0 : sQ1.reg 10#5 = addr (validatorAddr m a 0) := by
    rw [hsQ1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hA0L, hsL_s1]
    unfold validatorAddr validatorAddrAt validatorsPartOffset
    simp only [Lantern.Reference.addr, Nat.mul_zero, Nat.add_zero, ← BitVec.ofNat_add]
    congr 1; omega
  have hsQ1_oth : ∀ r, r ≠ 10#5 → sQ1.reg r = sL.reg r := fun r hr => by
    rw [hsQ1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hsQ1_mem : sQ1.mem = sC1.mem := by rw [hsQ1_def]; exact hsL_mem
  obtain ⟨sQ2, hsQ2_val⟩ : ∃ sQ2, sQ2 = cpuStep sQ1 iSlli3 := ⟨_, rfl⟩
  have ⟨hbQ1_0, hbQ1_1, hbQ1_2, hbQ1_3⟩ := linkedByte_of_rWord a.preset hi1 lo1 (postOff a.preset + 0x02) (by omega) 0x00359313#32 (cw_q02 a.preset)
  obtain ⟨mQ2, hmQ2, hbQ2, haQ2⟩ := step_base_gpr mQ1 sQ1 hbQ1 haQ1' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
    (postOff a.preset + 0x02) (by omega) hWinText hAlign (by omega)
    (fun _ => by rw [hsQ1_pc]; exact hSpan (postOff a.preset + 2) 4 (by cases a.preset <;> decide))
    (fun _ => by rw [hsQ1_pc]; exact hSpan (postOff a.preset + 2) 2 (by cases a.preset <;> decide))
    (fun _ => by rw [hsQ1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (postOff a.preset + 4) 2 (by cases a.preset <;> decide))
    (hsQ1_mem ▸ hCode_c1) hsQ1_pc 0x00359313#32 hbQ1_0 hbQ1_1 hbQ1_2 hbQ1_3 (by decide)
    iSlli3 (dec_slli3 mQ1 hbQ1) 6#5 (sQ1.reg 11#5 <<< 3)
    (exec_SHIFTIOP (setNextPC mQ1 (cpuAdvance sQ1 4).pc) sQ1 (haQ1'.regs.next _) 3#6 11#5 6#5 .SLLI)
  have hsQ2_def : sQ2 = cpuPut (cpuAdvance sQ1 4) 6#5 (sQ1.reg 11#5 <<< 3) := by rw [hsQ2_val]; rfl
  have haQ2' : StateAgrees e.canRead mQ2 sQ2 := hsQ2_def.symm ▸ haQ2
  have hsQ2_pc : sQ2.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x06) := by
    rw [hsQ2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hsQ1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hVc_fit : 128 * validatorsCount m a < 2 ^ 64 := by
    unfold Fits validatorMemBytes at hvalFit; omega
  have hsQ2_t1 : sQ2.reg 6#5 = BitVec.ofNat 64 (8 * validatorsCount m a) := by
    rw [hsQ2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsQ1_oth 11#5 (by decide), hA1L]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : validatorsCount m a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * validatorsCount m a < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsQ2_oth : ∀ r, r ≠ 6#5 → r ≠ 10#5 → sQ2.reg r = sL.reg r := fun r hr6 hr10 => by
    rw [hsQ2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr6, cpuAdvance_reg, hsQ1_oth r hr10]
  have hsQ2_a0 : sQ2.reg 10#5 = addr (validatorAddr m a 0) := by
    rw [hsQ2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hsQ1_a0]
  have hsQ2_mem : sQ2.mem = sC1.mem := by rw [hsQ2_def]; exact hsQ1_mem
  obtain ⟨sQ3, hsQ3_val⟩ : ∃ sQ3, sQ3 = cpuStep sQ2 (iCaddi 24#6 6#5) := ⟨_, rfl⟩
  obtain ⟨mQ3, hmQ3, hbQ3, haQ3⟩ := step_rvc_gpr mQ2 sQ2 hbQ2 haQ2' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
    (postOff a.preset + 0x06) (by omega) hWinText hAlign (by omega)
    (by rw [hsQ2_pc]; exact hSpan (postOff a.preset + 6) 2 (by cases a.preset <;> decide))
    (fun _ => by rw [hsQ2_pc]; exact hSpan (postOff a.preset + 6) 4 (by cases a.preset <;> decide))
    (hsQ2_mem ▸ hCode_c1) hsQ2_pc 0x0361#16 (by rw [hL (postOff a.preset + 6) (by omega)]; exact ch_q06 a.preset) (by decide)
    (iCaddi 24#6 6#5) (.Make_instruction_I (.ITYPE ((24#6 : BitVec 6).signExtend 12, .Regidx 6#5, .Regidx 6#5, .ADDI)))
    6#5 (sQ2.reg 6#5 + (24#6 : BitVec 6).signExtend 64) (dec_caddi_6_24 mQ2 hbQ2)
    (by dsimp only [executeSupported, executeScalar, iCaddi]; rfl)
    (by
      have he := exec_ITYPE (setNextPC mQ2 (cpuAdvance sQ2 2).pc) sQ2 (haQ2'.regs.next _)
        ((24#6 : BitVec 6).signExtend 12) 6#5 6#5 .ADDI
      dsimp only at he
      rw [show ((24#6 : BitVec 6).signExtend 12).signExtend 64 = (24#6 : BitVec 6).signExtend 64 from by decide] at he
      exact he)
    (hOk4 := by intro _; cases a.preset <;> decide)
  have hsQ3_def : sQ3 = cpuPut (cpuAdvance sQ2 2) 6#5 (sQ2.reg 6#5 + (24#6 : BitVec 6).signExtend 64) := by rw [hsQ3_val]; rfl
  have haQ3' : StateAgrees e.canRead mQ3 sQ3 := hsQ3_def.symm ▸ haQ3
  have hsQ3_pc : sQ3.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x08) := by
    rw [hsQ3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
    rw [hsQ2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsQ3_t1 : sQ3.reg 6#5 = BitVec.ofNat 64 (24 + 8 * validatorsCount m a) := by
    rw [hsQ3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsQ2_t1,
      show (24#6 : BitVec 6).signExtend 64 = 24#64 from by decide, ← BitVec.ofNat_add]
    congr 1; omega
  have hsQ3_oth : ∀ r, r ≠ 6#5 → r ≠ 10#5 → sQ3.reg r = sL.reg r := fun r hr6 hr10 => by
    rw [hsQ3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr6, cpuAdvance_reg, hsQ2_oth r hr6 hr10]
  have hsQ3_a0 : sQ3.reg 10#5 = addr (validatorAddr m a 0) := by
    rw [hsQ3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hsQ2_a0]
  have hsQ3_mem : sQ3.mem = sC1.mem := by rw [hsQ3_def]; exact hsQ2_mem
  obtain ⟨sQ4, hsQ4_val⟩ : ∃ sQ4, sQ4 = cpuStep sQ3 (iBltu 120#13 5#5 6#5) := ⟨_, rfl⟩
  have ⟨hbQ3_0, hbQ3_1, hbQ3_2, hbQ3_3⟩ := linkedByte_of_rWord a.preset hi1 lo1 (postOff a.preset + 0x08) (by omega) 0x0662ec63#32 (cw_q08 a.preset)
  obtain ⟨mQ4, hmQ4, hbQ4, haQ4⟩ := step_base_bltu mQ3 sQ3 hbQ3 haQ3' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
    (postOff a.preset + 0x08) (by omega) hWinText hAlign (by omega)
    (fun _ => by rw [hsQ3_pc]; exact hSpan (postOff a.preset + 8) 4 (by cases a.preset <;> decide))
    (fun _ => by rw [hsQ3_pc]; exact hSpan (postOff a.preset + 8) 2 (by cases a.preset <;> decide))
    (fun _ => by rw [hsQ3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hSpan (postOff a.preset + 10) 2 (by cases a.preset <;> decide))
    (hsQ3_mem ▸ hCode_c1) hsQ3_pc 0x0662ec63#32 hbQ3_0 hbQ3_1 hbQ3_2 hbQ3_3 (by decide)
    120#13 5#5 6#5 (dec_bltu_small mQ3 hbQ3)
    (by
      rw [hsQ3_pc, show (120#13 : BitVec 13).signExtend 64 = 120#64 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hpo_ub : postOff a.preset + 129 ≤ presetTextBytes a.preset := by cases a.preset <;> decide
      have hnw := hWinText.noWrap; unfold Fits at hnw
      have hev : (postOff a.preset + 8 + 120) % 2 = 0 := by cases a.preset <;> decide
      exact access0_of_mod2_local (mod2_of_mod4_even hAlign (by omega : e.base.toNat + (postOff a.preset + 8 + 120) < 2 ^ 64) hev))
  have hsQ4_def : sQ4 = { sQ3 with pc := if (sQ3.reg 5#5).toNat < (sQ3.reg 6#5).toNat
      then sQ3.pc + (120#13 : BitVec 13).signExtend 64 else (cpuAdvance sQ3 4).pc } := by
    rw [hsQ4_val]; rfl
  have haQ4' : StateAgrees e.canRead mQ4 sQ4 := hsQ4_def.symm ▸ haQ4
  have hsQ4_mem : sQ4.mem = sC1.mem := by rw [hsQ4_def]; exact hsQ3_mem
  have hsQ4_oth : ∀ r, r ≠ 6#5 → r ≠ 10#5 → sQ4.reg r = sL.reg r := fun r hr6 hr10 => by
    rw [hsQ4_def, cpu_with_pc_reg, hsQ3_oth r hr6 hr10]
  have hsQ4_a0 : sQ4.reg 10#5 = addr (validatorAddr m a 0) := by
    rw [hsQ4_def, cpu_with_pc_reg, hsQ3_a0]
  have hsQ4_a1 : sQ4.reg 11#5 = BitVec.ofNat 64 (validatorsCount m a) :=
    (hsQ4_oth 11#5 (by decide) (by decide)).trans hA1L
  have hsQ4_sp : sQ4.reg 2#5 = e.cpu.reg 2#5 - 112#64 := (hsQ4_oth 2#5 (by decide) (by decide)).trans hsL_sp
  have hsQ4_s3 : sQ4.reg 19#5 = addr a.out := (hsQ4_oth 19#5 (by decide) (by decide)).trans hsL_s3
  have hsQ4_pres4 : ∀ r ∈ [3, 4, 8, 27], sQ4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl
    · exact (hsQ4_oth 3#5 (by decide) (by decide)).trans ((hOthL 3#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 3#5 (by decide)).trans (hC1_pres 3 (by decide))))
    · exact (hsQ4_oth 4#5 (by decide) (by decide)).trans ((hOthL 4#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 4#5 (by decide)).trans (hC1_pres 4 (by decide))))
    · exact (hsQ4_oth 8#5 (by decide) (by decide)).trans ((hOthL 8#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 8#5 (by decide)).trans (hC1_pres 8 (by decide))))
    · exact (hsQ4_oth 27#5 (by decide) (by decide)).trans ((hOthL 27#5 (by decide) (by decide) (by decide)).trans ((hsM2_oth 27#5 (by decide)).trans (hC1_pres 27 (by decide))))
  have hCmpSmall : ((sQ3.reg 5#5).toNat < (sQ3.reg 6#5).toNat) ↔ scratchSize m a < requiredScratchSize m a := by
    have hreq_lt : 24 + 8 * validatorsCount m a < 2 ^ 64 := by omega
    rw [hsQ3_oth 5#5 (by decide) (by decide), hsL_t0, hsQ3_t1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : scratchSize m a - 8 < 2 ^ 64), Nat.mod_eq_of_lt hreq_lt]
    unfold requiredScratchSize; omega
  let evsPre := evsP ++ evsC1 ++ [mkEvent sC1 (iLd 0#12 18#5 5#5), mkEvent sM1 (iCaddi 0x38#6 5#5)] ++
    evsL ++ [mkEvent sL (iCadd 10#5 9#5), mkEvent sQ1 iSlli3, mkEvent sQ2 (iCaddi 24#6 6#5), mkEvent sQ3 (iBltu 120#13 5#5 6#5)]
  have hLiftPre : ∀ mPost sPost evsPost,
      SailDWalk e.canRead 0 mQ4 sQ4 mPost sPost evsPost →
      SailDWalk e.canRead 0 e.sail e.cpu mPost sPost (evsPre ++ evsPost) := fun mPost sPost evsPost hw => by
    simp only [evsPre, List.append_assoc]
    refine hLiftP mPost sPost _ (hLiftC1 mPost sPost _ (
      SailDWalk.step (by rfl) (by rfl) hmM1 hsM1_val haM1' (
      SailDWalk.step (by rfl) (by rfl) hmM2 hsM2_val haM2' (
      hLiftL mPost sPost _ (
      SailDWalk.step (by rfl) (by rfl) hmQ1 hsQ1_val haQ1' (
      SailDWalk.step (by rfl) (by rfl) hmQ2 hsQ2_val haQ2' (
      SailDWalk.step (by rfl) (by rfl) hmQ3 hsQ3_val haQ3' (
      SailDWalk.step (by rfl) (by rfl) hmQ4 hsQ4_val haQ4' hw))))))))
  have hPreLen : evsPre.length = 45 := by simp [evsPre, hLenP, hLenC1, hLenL]
  have hPreTgt : evsPre.filterMap Event.target = [c1Base, c3Base] := by
    simp only [evsPre, List.filterMap_append, hTgtP, hTgtC1, hTgtL]
    dsimp only [mkEvent, targetAt, iLd, iCaddi, iCadd, iSlli3, iBltu]; simp
  have hSpBd : ∀ spX, (spX = e.cpu.reg 2#5 ∨ spX = e.cpu.reg 2#5 - 112#64 ∨ spX = e.cpu.reg 2#5 - 128#64) →
      (e.cpu.reg 2#5 - spX).toNat ≤ 128 := by
    intro spX h
    rcases h with rfl | rfl | rfl
    · simp
    · omega
    · omega
  have hPreSp : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev
    simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((hev | hev) | (rfl | rfl)) | hev) | (rfl | rfl | rfl | rfl)
    · rcases hSpP ev hev with h | h; exact hSpBd _ (Or.inl h); exact hSpBd _ (Or.inr (Or.inl h))
    · rcases hSpC1 ev hev with h | h
      · exact hSpBd _ (Or.inr (Or.inl (h.trans hSpValP)))
      · exact hSpBd _ (Or.inr (Or.inr (h.trans hSp128_eq)))
    · exact hSpBd _ (Or.inr (Or.inl hC1_sp))
    · exact hSpBd _ (Or.inr (Or.inl ((hsM1_oth 2#5 (by decide)).trans hC1_sp)))
    · exact hSpBd _ (Or.inr (Or.inl ((hSpL ev hev).trans ((hsM2_oth 2#5 (by decide)).trans hC1_sp))))
    · exact hSpBd _ (Or.inr (Or.inl hsL_sp))
    · exact hSpBd _ (Or.inr (Or.inl ((hsQ1_oth 2#5 (by decide)).trans hsL_sp)))
    · exact hSpBd _ (Or.inr (Or.inl ((hsQ2_oth 2#5 (by decide) (by decide)).trans hsL_sp)))
    · exact hSpBd _ (Or.inr (Or.inl ((hsQ3_oth 2#5 (by decide) (by decide)).trans hsL_sp)))
  have hPreRd : (((evsPre.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
      (([⟨false, addr (a.state + 48), 8⟩, ⟨false, addr a.scratch, 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩]).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
    have hc1rd_filt : (((evsC1.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
        (DataAccess.addresses ⟨false, addr (a.state + 48), 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
      rw [hRdC1, hA0P, hA0_0]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      have hst0 : (DataAccess.addresses ⟨false, sP.reg 2#5 - 16#64, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        intro ⟨hns, _⟩; apply hns; apply incl; apply hStackWithin 128 8 (by omega) (by omega)
        obtain ⟨j, hj, rfl⟩ := by simpa [DataAccess.addresses] using hq
        unfold Within; rw [← hSp128_eq]; have hw := hSpWin1.noWrap; unfold Fits at hw
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hst0, List.append_nil]
      congr 2
      rw [show (48#64 : Addr) = BitVec.ofNat 64 48 from rfl]
      simp only [Lantern.Reference.addr, ← BitVec.ofNat_add]
    have hmid_rd : (([mkEvent sC1 (iLd 0#12 18#5 5#5), mkEvent sM1 (iCaddi 0x38#6 5#5)].flatMap Event.accesses).filter
        fun da => da.write == false) = [⟨false, addr a.scratch, 8⟩] := by
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, iLd, iCaddi]
      simp [hC1_s2]
    have hq_rd : (([mkEvent sL (iCadd 10#5 9#5), mkEvent sQ1 iSlli3, mkEvent sQ2 (iCaddi 24#6 6#5),
        mkEvent sQ3 (iBltu 120#13 5#5 6#5)].flatMap Event.accesses).filter fun da => da.write == false) = [] := by
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iCadd, iSlli3, iCaddi, iBltu]; simp
    simp only [evsPre, List.flatMap_append, List.filter_append, hRdP, hmid_rd, hRdL, hq_rd, hc1rd_filt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.filter_append, List.filter_nil, List.append_assoc]
  have hPreWr : (((evsPre.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
    have hpw_filt : (((evsP.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
      rw [hWrP, List.filter_eq_nil_iff]; intro q hq; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      intro ⟨hns, _⟩; apply hns; apply incl; apply hStackWithin 112 112 (by omega) (by omega)
      simp only [prologueWrites, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, DataAccess.addresses,
        List.mem_map, List.mem_range] at hq
      have hst_mem : ∀ (off : Nat), off + 8 ≤ 112 → ∀ q, (∃ j < 8, (e.cpu.reg 2#5 - 112#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 j = q) →
          Within (e.cpu.reg 2#5 - 112#64).toNat 112 q := fun off hoff q ⟨j, hj, hqj⟩ => by
        subst hqj; unfold Within; unfold Fits at hSpFit112
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hsum : (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (off + j)).toNat = (e.cpu.reg 2#5 - 112#64).toNat + (off + j) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsum]; omega
      rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
      · exact hst_mem 16 (by decide) q hq
      · exact hst_mem 24 (by decide) q hq
      · exact hst_mem 32 (by decide) q hq
      · exact hst_mem 40 (by decide) q hq
      · exact hst_mem 48 (by decide) q hq
      · exact hst_mem 56 (by decide) q hq
      · exact hst_mem 64 (by decide) q hq
      · exact hst_mem 72 (by decide) q hq
      · exact hst_mem 80 (by decide) q hq
      · exact hst_mem 88 (by decide) q hq
      · exact hst_mem 96 (by decide) q hq
    have hc1w_filt : (((evsC1.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
      rw [hWrC1, List.filter_eq_nil_iff]; intro q hq; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      intro ⟨hns, _⟩; apply hns; apply incl
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, DataAccess.addresses,
        List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · apply hStackWithin 128 8 (by omega) (by omega); unfold Within; rw [← hSp128_eq]; have hw := hSpWin1.noWrap; unfold Fits at hw
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · apply hStackWithin 112 8 (by omega) (by omega); unfold Within; rw [← hA1P]; have hw := hTmpWin.noWrap; unfold Fits at hw
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hmw : (([mkEvent sC1 (iLd 0#12 18#5 5#5), mkEvent sM1 (iCaddi 0x38#6 5#5)].flatMap Event.accesses).filter
        fun da => da.write == true) = [] := by
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, iLd, iCaddi]; simp
    have hqw : (([mkEvent sL (iCadd 10#5 9#5), mkEvent sQ1 iSlli3, mkEvent sQ2 (iCaddi 24#6 6#5),
        mkEvent sQ3 (iBltu 120#13 5#5 6#5)].flatMap Event.accesses).filter fun da => da.write == true) = [] := by
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iCadd, iSlli3, iCaddi, iBltu]; simp
    simp only [evsPre, List.flatMap_append, List.filter_append, hmw, hWrL, hqw, hpw_filt, hc1w_filt,
      List.append_nil]
  have hCalls_helper : ∀ evsTail, evsTail.filterMap Event.target = [] →
      calls e (evsPre ++ evsTail) = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] := by
    intro evsTail htg
    have hMap : ∀ (l : List Event),
        (l.filterMap fun ev => ev.target.map e.calleeName) = (l.filterMap Event.target).map e.calleeName := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases hxt : x.target with
        | none => simp [hxt, ih]
        | some t => simp [hxt, ih]
    unfold calls; simp only [List.filterMap_append]
    rw [hMap evsPre, hMap evsTail, hPreTgt, htg]; simp [hname1, hname3]
  have hsQ4_pc_small : scratchSize m a < requiredScratchSize m a → sQ4.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := by
    intro hSmall
    have hlt : (sQ3.reg 5#5).toNat < (sQ3.reg 6#5).toNat := hCmpSmall.mpr hSmall
    rw [hsQ4_def]; simp only [hlt, ite_true]
    rw [hsQ3_pc, show (120#13 : BitVec 13).signExtend 64 = 120#64 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add,
      show postOff a.preset + 8 + 120 = errOff a.preset from by cases a.preset <;> decide]
  have hsQ4_pc_ok : ¬scratchSize m a < requiredScratchSize m a → sQ4.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x0c) := by
    intro hLarge
    have hnot : ¬((sQ3.reg 5#5).toNat < (sQ3.reg 6#5).toNat) := fun h => hLarge (hCmpSmall.mp h)
    rw [hsQ4_def]; simp only [hnot, ite_false]; dsimp only [cpuAdvance]
    rw [hsQ3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show postOff a.preset + 8 + 4 = postOff a.preset + 0x0c from by omega]
  exact ⟨mQ4, sQ4, evsPre, hi1, lo1, hLiftPre, hbQ4, haQ4', hWin, hAlign, hCR,
    hsQ4_mem ▸ hCode_c1, hsQ4_mem ▸ hRead_c1, hsQ4_mem ▸ hC1_outStack,
    hsQ4_mem ▸ hRaSlotC1, fun k r hkr => hsQ4_mem ▸ hSavedC1 k r hkr, hsQ4_mem ▸ hEpochSlotC1,
    hPreLen, by simp only [evsPre, List.map_append, hPpcs, hC1pcs, hLpcs, List.map_cons, List.map_nil, mkEvent, hPcC1, hsM1_pc, hPcL, hsQ1_pc, hsQ2_pc, hsQ3_pc, prePCs], hCalls_helper, hPreSp, hPreRd, hPreWr,
    hsQ4_pc_small, hsQ4_pc_ok, hsQ4_sp, hsQ4_a0, hsQ4_a1, hsQ4_s3, hsQ4_pres4,
    hSpFit112, hStackWithin, hSpWin112, hSpAlign112, hSpCR112,
    hSpSlotWin 112 (by omega) 8 (by omega), hA1P ▸ hTmpAlign, hTmpCR, hSpSubSub112⟩

private theorem eval_ok_empty (e : Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (mQ7 : SailMachine) (sQ7 : CPU) (evsPre evsMid2 : List Event) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (c1Base c3Base : Addr) (prefixPC : evsPre.map Event.pc = prePCs e.base c1Base c3Base a.preset)
    (midPC : evsMid2.map Event.pc = [e.base + BitVec.ofNat 64 (postOff a.preset + 12), e.base + BitVec.ofNat 64 (postOff a.preset + 14), e.base + BitVec.ofNat 64 (postOff a.preset + 16)])
    (hSmall : ¬scratchSize m a < requiredScratchSize m a) (hVc0 : validatorsCount m a = 0)
    (hLiftPre : ∀ mPost sPost evsPost,
      SailDWalk e.canRead 0 mQ7 sQ7 mPost sPost evsPost →
      SailDWalk e.canRead 0 e.sail e.cpu mPost sPost (evsPre ++ evsMid2 ++ evsPost))
    (hbQ7 : ScalarBoard mQ7) (haQ7' : StateAgrees e.canRead mQ7 sQ7)
    (hWin : RAMWindow e.base (fetchTextBytes a.preset)) (hAlign : e.base.toNat % 4 = 0)
    (hCR : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hCodeQ7 : ∀ i < presetTextBytes a.preset, sQ7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 i)
    (hOutStackQ7 : ∀ q, ¬stack e q → sQ7.mem q = m q)
    (hRaSlotQ7 : read64Mem sQ7.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = e.cpu.reg 1#5)
    (hSavedQ7 : ∀ k r, (k, r) ∈ [(3, 9), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (12, 26)] →
      read64Mem sQ7.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) = e.cpu.reg (BitVec.ofNat 5 r))
    (hPreLen : evsPre.length = 45) (hMid2Len : evsMid2.length = 3)
    (hCalls_helper : ∀ evsTail, evsTail.filterMap Event.target = [] →
      calls e (evsPre ++ evsTail) = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"])
    (hMid2Tgt : evsMid2.filterMap Event.target = [])
    (hPreSp : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128)
    (hMid2Sp : ∀ ev ∈ evsMid2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128)
    (hPreRd : (((evsPre.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
      (([⟨false, addr (a.state + 48), 8⟩, ⟨false, addr a.scratch, 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩]).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)))
    (hMid2Rd : (((evsMid2.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [])
    (hPreWr : (((evsPre.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [])
    (hMid2Wr : ((evsMid2.flatMap Event.accesses).filter fun da => da.write == true) = [])
    (hsQ7_pc : sQ7.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hsQ7_sp : sQ7.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hsQ7_a2 : sQ7.reg 12#5 = BitVec.ofNat 64 0)
    (hsQ7_s3 : sQ7.reg 19#5 = addr a.out)
    (hsQ7_pres4 : ∀ r ∈ [3, 4, 8, 27], sQ7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hSpFit112 : Fits (e.cpu.reg 2#5 - 112#64).toNat 112)
    (hStackWithin : ∀ d (sz : Nat), d ≤ 128 → sz ≤ d →
      ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat sz q → stack e q)
    (hSpWin112 : ∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8)
    (hSpAlign112 : ∀ k, 2 ≤ k → k ≤ 12 → (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hSpCR112 : ∀ k, 2 ≤ k → k ≤ 12 → canReadSpan e.canRead (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hSpSubSub112 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 112#64)).toNat = 112)
    (hOutWin : RAMWindow (addr a.out) 8)
    (hOutAlign : (addr a.out).toNat % 8 = 0)
    (hOutDisjCode : ∀ q, Within (addr a.out).toNat 8 q → ¬Within e.base.toNat (fetchTextBytes a.preset) q)
    (hOutDisjSp : ∀ q, Within (addr a.out).toNat 8 q → ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 q) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      ScalarBoard fSail ∧ evs.map Event.pc = controlPCs e.base c1Base c3Base m a ∧
      spec.Guarantees .riscv64 stepBound (machine.stack e) m a (projectFor e viewer fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes viewer false evs =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) ∧
      dataBytes viewer true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then 59
         else 48 + loopSteps m a 0 0 (validatorsCount m a) +
           balanceTailSteps m a) := by
  have hPreReadsValid := preReadsValid viewer m a hent
  obtain ⟨_, _, _, _, _, _, _, houtFit, _, _, _, _, _, _⟩ := hent
  rcases hadm with ⟨⟨_, hBaseAdm⟩, _, _⟩
  have hFoldMax : ∀ (l : List Nat) (acc : Nat), acc ≤ 128 → (∀ x ∈ l, x ≤ 128) → l.foldl max acc ≤ 128 := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hl
      exact ih (max acc x) (Nat.max_le.mpr ⟨ha, hl x List.mem_cons_self⟩) (fun y hy => hl y (List.mem_cons_of_mem x hy))
  have hEpRdFilt_helper := epReads_filt_nil e viewer incl hSpFit112 hStackWithin
  have hSum0 : sumActiveBalances m a = 0 := by simp [sumActiveBalances, hVc0, sumActiveBalancesRem]
  have hsumLt : sumActiveBalances m a < 2 ^ 64 := by rw [hSum0]; decide
  have hNoOv : ¬ overflows m a := Nat.not_le_of_lt hsumLt
  obtain ⟨mF, sF, evsTl, hWalkTl, hbTl, hLenTl, hTailPCs, hTgtTl, hSpTl, hRdTl, hWrTl, hPcTl, hSpFTl, hA0Tl, hMemTl, hPresTl, hOthTl⟩ :=
    eval_tail_ok mQ7 sQ7 a.preset e.base (e.cpu.reg 1#5) (e.cpu.reg 2#5) (addr a.out) 0 hi1 lo1 (by decide)
      hbQ7 haQ7' hWin hAlign hCR hCodeQ7 hsQ7_pc hsQ7_sp hSpFit112 hsQ7_a2 hsQ7_s3
      hOutWin hOutAlign hOutDisjCode hOutDisjSp
      (fun k hk1 hk2 => hsQ7_sp ▸ hSpWin112 k hk1 hk2)
      (fun k hk1 hk2 => hsQ7_sp ▸ hSpAlign112 k hk1 hk2)
      (fun k hk1 hk2 => hsQ7_sp ▸ hSpCR112 k hk1 hk2)
      (by rw [hsQ7_sp]; exact hRaSlotQ7) hBaseAdm.raEven
  have hTlRdFilt : (((evsTl.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
    rw [hRdTl]; exact hEpRdFilt_helper _ rfl
  have hTlWrFilt : (((evsTl.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
    rw [hWrTl]; rfl
  have hRdTot : dataBytes viewer false (evsPre ++ evsMid2 ++ evsTl) =
      ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
    unfold dataBytes
    simp only [List.append_assoc, List.flatMap_append, List.filter_append, hPreRd, hMid2Rd, hTlRdFilt, List.append_nil]
    simp [allReads, hSmall, hVc0, checkedVisits, loopReads]
  have hWrTot : dataBytes viewer true (evsPre ++ evsMid2 ++ evsTl) =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
    unfold dataBytes
    simp only [List.append_assoc, List.flatMap_append, List.filter_append, hPreWr, hMid2Wr, hTlWrFilt,
      List.nil_append]
  have hCallsTot : calls e (evsPre ++ evsMid2 ++ evsTl) = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] := by
    simpa only [List.append_assoc] using hCalls_helper (evsMid2 ++ evsTl) (by simp [hMid2Tgt, hTgtTl])
  have hStkTot : stackUse e (evsPre ++ evsMid2 ++ evsTl) ≤ 128 := by
    unfold stackUse; simp only [show (2 : BitVec 5) = 2#5 from rfl]; refine hFoldMax _ 0 (by omega) ?_
    intro x hx; simp only [List.mem_map, List.mem_append] at hx
    rcases hx with ⟨ev, (hev | hev) | hev, rfl⟩
    · exact hPreSp ev hev
    · exact hMid2Sp ev hev
    · rcases hSpTl ev hev with h | h
      · rw [h, hSpSubSub112]; decide
      · rw [h]; simp
  have hRetTot : Returned e ⟨mF, sF⟩ := by
    refine ⟨hPcTl, fun r hr => ?_⟩
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSpFTl
    · exact (hOthTl 3 (by decide)).trans (hsQ7_pres4 3 (by decide))
    · exact (hOthTl 4 (by decide)).trans (hsQ7_pres4 4 (by decide))
    · exact (hOthTl 8 (by decide)).trans (hsQ7_pres4 8 (by decide))
    · rw [hPresTl 9 (by decide)]; exact hSavedQ7 3 9 (by decide)
    · rw [hPresTl 18 (by decide)]; exact hSavedQ7 4 18 (by decide)
    · rw [hPresTl 19 (by decide)]; exact hSavedQ7 5 19 (by decide)
    · rw [hPresTl 20 (by decide)]; exact hSavedQ7 6 20 (by decide)
    · rw [hPresTl 21 (by decide)]; exact hSavedQ7 7 21 (by decide)
    · rw [hPresTl 22 (by decide)]; exact hSavedQ7 8 22 (by decide)
    · rw [hPresTl 23 (by decide)]; exact hSavedQ7 9 23 (by decide)
    · rw [hPresTl 24 (by decide)]; exact hSavedQ7 10 24 (by decide)
    · rw [hPresTl 25 (by decide)]; exact hSavedQ7 11 25 (by decide)
    · rw [hPresTl 26 (by decide)]; exact hSavedQ7 12 26 (by decide)
    · exact (hOthTl 27 (by decide)).trans (hsQ7_pres4 27 (by decide))
  obtain ⟨evsTot, hevsTot⟩ : ∃ l : List Event, l = evsPre ++ evsMid2 ++ evsTl := ⟨_, rfl⟩
  have hWalkTot : SailDWalk e.canRead 0 e.sail e.cpu mF sF evsTot := by
    rw [hevsTot]; exact hLiftPre mF sF evsTl hWalkTl
  have hRdTot' : dataBytes viewer false evsTot =
      ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) :=
    hevsTot ▸ hRdTot
  have hWrTot' : dataBytes viewer true evsTot =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) :=
    hevsTot ▸ hWrTot
  have hWrTot_eq : dataBytes viewer true evsTot =
      (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
       else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q))) := by
    simp [hSmall, hNoOv, hWrTot']
  have hCallsTot' : calls e evsTot = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] :=
    hevsTot ▸ hCallsTot
  have hStkTot' : stackUse e evsTot ≤ 128 := hevsTot ▸ hStkTot
  have hLenTot : evsTot.length = 67 := by
    rw [hevsTot]
    simp [hMid2Len, hPreLen, hLenTl, show ¬(effectiveBalanceIncrement < 0) by unfold effectiveBalanceIncrement; decide]
  have hGuarTot : spec.Guarantees .riscv64 stepBound (stack e) m a (projectFor e viewer sF evsTot) :=
    { result := by
        dsimp only [projectFor, spec, GetTotalActiveBalance.spec]
        rw [GetTotalActiveBalance.result_ok (Nat.le_of_not_lt hSmall) hsumLt, show (sF.reg 10).toNat = 0 from by
          simpa using congrArg BitVec.toNat hA0Tl]
        refine ⟨rfl, UInt64.ofNat (expectedTotalActiveBalance m a),
          GetTotalActiveBalance.ethLibTotalActiveBalance_eq_getTotalActiveBalance m a hsumLt, ?_⟩
        unfold HoldsU64
        have hOut_addr : (addr a.out).toNat = a.out := by
          unfold Fits at houtFit
          rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hu := u64At_memWrite64 sQ7.mem (addr a.out) (BitVec.ofNat 64 (max effectiveBalanceIncrement 0)) hOutWin.noWrap
        rw [hOut_addr] at hu
        rw [hMemTl, hu]
        have hexp : expectedTotalActiveBalance m a = max effectiveBalanceIncrement 0 := by
          unfold expectedTotalActiveBalance; rw [hSum0]
        have hexp_lt : expectedTotalActiveBalance m a < 2 ^ 64 := GetTotalActiveBalance.expectedTotalActiveBalance_lt m a hsumLt
        rw [← hexp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexp_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hexp_lt]
        exact ⟨hexp_lt, rfl⟩
      writes := fun p hp => by
        change p ∈ dataBytes viewer true evsTot at hp
        rw [hWrTot'] at hp
        obtain ⟨⟨j, hj, rfl⟩, _⟩ := by simpa [DataAccess.addresses] using hp
        left; change Within a.out 8 _; unfold Within Lantern.Reference.addr; unfold Fits at houtFit
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      reads := fun p hp => by
        change p ∈ dataBytes viewer false evsTot at hp
        rw [hRdTot'] at hp; exact hPreReadsValid p hp
      unchanged := fun q hnw _ hns => by
        dsimp only [projectFor]; rw [hMemTl]
        have hnw' : ¬Within (addr a.out).toNat 8 q := fun hw => hnw (by
          change Within a.out 8 q; unfold Within at hw ⊢; unfold Fits at houtFit
          rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw; exact hw)
        rw [memWrite64_outside _ _ _ hOutWin.noWrap q hnw']
        exact hOutStackQ7 q hns
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evsTot at hc; rw [hCallsTot'] at hc
        change c ∈ ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"]; exact hc
      stack := by
        change stackUse e evsTot ≤ 128; exact hStkTot'
      steps := by dsimp only [projectFor]; rw [hLenTot]; unfold stepBound; omega
      effects := rfl }
  exact ⟨mF, sF, evsTot, hWalkTot, hbTl, by
      rw [hevsTot, List.map_append, List.map_append, prefixPC, midPC, controlPCs, ite_eq_right hSmall, hVc0, loopPCs, List.append_nil, hTailPCs, tailPCs, ite_eq_right (Nat.not_le_of_lt hsumLt), hSum0]; rfl, hGuarTot, hRetTot,
    hRdTot', hWrTot_eq, hCallsTot', by simp [hSmall, hVc0, loopSteps, balanceTailSteps, hSum0, effectiveBalanceIncrement, hLenTot]⟩

set_option maxHeartbeats 1500000 in
private theorem eval_nonempty (e : Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (mQ7 : SailMachine) (sQ7 : CPU) (evsPre evsMid2 : List Event) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (c1Base c3Base : Addr) (prefixPC : evsPre.map Event.pc = prePCs e.base c1Base c3Base a.preset)
    (midPC : evsMid2.map Event.pc = [e.base + BitVec.ofNat 64 (postOff a.preset + 12), e.base + BitVec.ofNat 64 (postOff a.preset + 14), e.base + BitVec.ofNat 64 (postOff a.preset + 16)])
    (hSmall : ¬scratchSize m a < requiredScratchSize m a) (hvc_pos : 0 < validatorsCount m a)
    (hLiftPre : ∀ mPost sPost evsPost,
      SailDWalk e.canRead 0 mQ7 sQ7 mPost sPost evsPost →
      SailDWalk e.canRead 0 e.sail e.cpu mPost sPost (evsPre ++ evsMid2 ++ evsPost))
    (hbQ7 : ScalarBoard mQ7) (haQ7' : StateAgrees e.canRead mQ7 sQ7)
    (hWin : RAMWindow e.base (fetchTextBytes a.preset)) (hAlign : e.base.toNat % 4 = 0)
    (hCR : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hCodeQ7 : ∀ i < presetTextBytes a.preset, sQ7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi1 lo1 i)
    (hReadQ7 : ∀ q, spec.readable m a q → sQ7.mem q = m q)
    (hOutStackQ7 : ∀ q, ¬stack e q → sQ7.mem q = m q)
    (hRaSlotQ7 : read64Mem sQ7.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = e.cpu.reg 1#5)
    (hSavedQ7 : ∀ k r, (k, r) ∈ [(3, 9), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (12, 26)] →
      read64Mem sQ7.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) = e.cpu.reg (BitVec.ofNat 5 r))
    (hPreLen : evsPre.length = 45) (hMid2Len : evsMid2.length = 3)
    (hCalls_helper : ∀ evsTail, evsTail.filterMap Event.target = [] →
      calls e (evsPre ++ evsTail) = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"])
    (hMid2Tgt : evsMid2.filterMap Event.target = [])
    (hPreSp : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128)
    (hMid2Sp : ∀ ev ∈ evsMid2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128)
    (hPreRd : (((evsPre.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
      (([⟨false, addr (a.state + 48), 8⟩, ⟨false, addr a.scratch, 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩]).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)))
    (hMid2Rd : (((evsMid2.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [])
    (hPreWr : (((evsPre.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [])
    (hMid2Wr : ((evsMid2.flatMap Event.accesses).filter fun da => da.write == true) = [])
    (hsQ7_pc : sQ7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hsQ7_sp : sQ7.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hsQ7_a0 : sQ7.reg 10#5 = addr (validatorAddr m a 0))
    (hsQ7_a1 : sQ7.reg 11#5 = BitVec.ofNat 64 (validatorsCount m a))
    (hsQ7_a2 : sQ7.reg 12#5 = BitVec.ofNat 64 0)
    (hsQ7_t6 : sQ7.reg 31#5 = BitVec.ofNat 64 (currentEpoch m a))
    (hsQ7_s3 : sQ7.reg 19#5 = addr a.out)
    (hsQ7_pres4 : ∀ r ∈ [3, 4, 8, 27], sQ7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hSpFit112 : Fits (e.cpu.reg 2#5 - 112#64).toNat 112)
    (hStackWithin : ∀ d (sz : Nat), d ≤ 128 → sz ≤ d →
      ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 d).toNat sz q → stack e q)
    (hSpWin112 : ∀ k, 2 ≤ k → k ≤ 12 → RAMWindow (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8)
    (hSpAlign112 : ∀ k, 2 ≤ k → k ≤ 12 → (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hSpCR112 : ∀ k, 2 ≤ k → k ≤ 12 → canReadSpan e.canRead (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hSpSubSub112 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 112#64)).toNat = 112)
    (hOutWin : RAMWindow (addr a.out) 8)
    (hOutAlign : (addr a.out).toNat % 8 = 0)
    (hOutDisjCode : ∀ q, Within (addr a.out).toNat 8 q → ¬Within e.base.toNat (fetchTextBytes a.preset) q)
    (hOutDisjSp : ∀ q, Within (addr a.out).toNat 8 q → ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 q) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      ScalarBoard fSail ∧ evs.map Event.pc = controlPCs e.base c1Base c3Base m a ∧
      spec.Guarantees .riscv64 stepBound (machine.stack e) m a (projectFor e viewer fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes viewer false evs =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) ∧
      dataBytes viewer true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then 59
         else 48 + loopSteps m a 0 0 (validatorsCount m a) +
           balanceTailSteps m a) := by
  have hPreReadsValid := preReadsValid viewer m a hent
  obtain ⟨_, _, _, hvo8, hvalFit, _, _, houtFit, _, _, _, _, _, _⟩ := hent
  rcases hadm with ⟨⟨_, hBaseAdm⟩, hCP, _⟩
  rcases hCP with ⟨_, _, _, _, _, hram1, _⟩
  have hFoldMax : ∀ (l : List Nat) (acc : Nat), acc ≤ 128 → (∀ x ∈ l, x ≤ 128) → l.foldl max acc ≤ 128 := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hl
      exact ih (max acc x) (Nat.max_le.mpr ⟨ha, hl x List.mem_cons_self⟩) (fun y hy => hl y (List.mem_cons_of_mem x hy))
  have hEpRdFilt_helper := epReads_filt_nil e viewer incl hSpFit112 hStackWithin
  have hValAlign : (a.state + validatorsPartOffset m a) % 8 = 0 := by omega
  obtain ⟨mLp, sLp, evsLp, hLiftLp, hbLp, haLp, hLenLp, hLpPcs, hTgtLp, hSpLp, hRdLp, hWrLp, hPcLp, hA2Lp, hOthLp, hMemLp⟩ :=
    eval_loop (validatorsCount m a) 0 0 mQ7 sQ7 a.preset e.base hi1 lo1 m a rfl hvc_pos (Nat.zero_add _)
      (by decide) hbQ7 haQ7' hram1 hWin hAlign hCR
      hCodeQ7 hsQ7_pc hsQ7_a0 hsQ7_a1 hsQ7_a2 hsQ7_t6
      hvalFit hValAlign (fun q hq => hBaseAdm.readPerm q (Or.inr (Or.inl hq)))
      (fun q hq => hReadQ7 q (Or.inr (Or.inl hq)))
  have hsLp_sp : sLp.reg 2#5 = e.cpu.reg 2#5 - 112#64 :=
    (hOthLp 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsQ7_sp
  have hsLp_s3 : sLp.reg 19#5 = addr a.out :=
    (hOthLp 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsQ7_s3
  rw [Nat.zero_add] at hPcLp hA2Lp
  change sLp.pc = e.base + BitVec.ofNat 64
    (if overflows m a then overflowOff a.preset else tailOff a.preset) at hPcLp
  change sumActiveBalances m a < 2 ^ 64 →
    sLp.reg 12#5 = BitVec.ofNat 64 (sumActiveBalances m a) at hA2Lp
  have hsLp_pres4 : ∀ r ∈ [3, 4, 8, 27], sLp.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    have hne : BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧
        BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 := by
      rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    exact (hOthLp _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2).trans (hsQ7_pres4 r hr)
  have hTail : ∃ mF sF evs,
      SailDWalk e.canRead 0 mLp sLp mF sF evs ∧
      ScalarBoard mF ∧
      evs.map Event.pc = tailPCs e.base m a ∧
      evs.length = balanceTailSteps m a ∧ evs.filterMap Event.target = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 112#64 ∨ ev.sp = e.cpu.reg 2#5) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == false) = epilogueReads (e.cpu.reg 2#5 - 112#64) ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write == true) =
        (if overflows m a then [] else [⟨true, addr a.out, 8⟩]) ∧
      sF.pc = e.cpu.reg 1#5 ∧ sF.reg 2#5 = e.cpu.reg 2#5 ∧
      sF.reg 10#5 = (if overflows m a then 4#64 else 0#64) ∧
      sF.mem = (if overflows m a then sLp.mem else
        memWrite64 sLp.mem (addr a.out) (BitVec.ofNat 64 (max effectiveBalanceIncrement (sumActiveBalances m a)))) ∧
      (∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26],
        sF.reg (BitVec.ofNat 5 r) = read64Mem sLp.mem
          (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * (if r = 9 then 3 else r - 14)))) ∧
      (∀ r ∈ [3, 4, 8, 27], sF.reg (BitVec.ofNat 5 r) = sLp.reg (BitVec.ofNat 5 r)) := by
    by_cases hOv : overflows m a
    · obtain ⟨mF, sF, evs, hw, hbEp, hlen, hEpPCs, ht, hsp, hr, hwr, hpc, hspF, ha0, hm, hp, ho⟩ :=
        eval_epilogue mLp sLp a.preset .overflow e.base (e.cpu.reg 1#5) (e.cpu.reg 2#5)
          hi1 lo1 hbLp haLp hWin hAlign hCR (hMemLp ▸ hCodeQ7)
          (by simpa only [hOv, ↓reduceIte, epilogueOff] using hPcLp) hsLp_sp
          (fun k hk1 hk2 => hsLp_sp ▸ hSpWin112 k hk1 hk2)
          (fun k hk1 hk2 => hsLp_sp ▸ hSpAlign112 k hk1 hk2)
          (fun k hk1 hk2 => hsLp_sp ▸ hSpCR112 k hk1 hk2)
          (by rw [hsLp_sp, hMemLp]; exact hRaSlotQ7) hBaseAdm.raEven
      simp only [hOv, ↓reduceIte, exitImm] at ha0 ⊢
      exact ⟨mF, sF, evs, hw, hbEp, by simpa only [tailPCs,hOv,↓reduceIte,epilogueOff] using hEpPCs, by simpa [balanceTailSteps, hOv] using hlen, ht, hsp, hr, hwr, hpc, hspF, ha0, hm, hp, ho⟩
    · have hsumLt : sumActiveBalances m a < 2 ^ 64 := Nat.lt_of_not_ge hOv
      obtain ⟨mF, sF, evsTl, hWalkTl, hbTl, hLenTl, hTailPCs, hTgtTl, hSpTl, hRdTl, hWrTl, hPcTl, hSpFTl, hA0Tl, hMemTl, hPresTl, hOthTl⟩ :=
        eval_tail_ok mLp sLp a.preset e.base (e.cpu.reg 1#5) (e.cpu.reg 2#5) (addr a.out) (sumActiveBalances m a)
          hi1 lo1 hsumLt hbLp haLp hWin hAlign hCR (hMemLp ▸ hCodeQ7) (by simpa only [hOv, ↓reduceIte] using hPcLp) hsLp_sp hSpFit112 (hA2Lp hsumLt) hsLp_s3
          hOutWin hOutAlign hOutDisjCode hOutDisjSp
          (fun k hk1 hk2 => hsLp_sp ▸ hSpWin112 k hk1 hk2)
          (fun k hk1 hk2 => hsLp_sp ▸ hSpAlign112 k hk1 hk2)
          (fun k hk1 hk2 => hsLp_sp ▸ hSpCR112 k hk1 hk2)
          (by rw [hsLp_sp, hMemLp]; exact hRaSlotQ7) hBaseAdm.raEven
      simp only [hOv, ↓reduceIte]
      exact ⟨mF, sF, evsTl, hWalkTl, hbTl, by simpa only [tailPCs,hOv,↓reduceIte,epilogueOff] using hTailPCs, by
        rw [hLenTl]; unfold balanceTailSteps
        by_cases h : effectiveBalanceIncrement < sumActiveBalances m a <;> simp [hOv, h],
        hTgtTl, hSpTl, hRdTl, hWrTl, hPcTl, hSpFTl, hA0Tl, hMemTl, hPresTl, hOthTl⟩
  obtain ⟨mF, sF, evsTl, hWalkTl, hbTl, hTailPCs, hLenTl, hTgtTl, hSpTl, hRdTl, hWrTl, hPcTl, hSpFTl, hA0Tl, hMemTl, hPresTl, hOthTl⟩ := hTail
  have hLpRdFilt : (((evsLp.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
      ((loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a))).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
    rw [hRdLp]
  have hTlRdFilt : (((evsTl.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
    rw [hRdTl]; exact hEpRdFilt_helper _ rfl
  have hTlWrFilt : (((evsTl.flatMap Event.accesses).filter fun da => da.write == true).flatMap DataAccess.addresses).filter
      (fun q => !decide (stack viewer q) && !decide (image viewer q)) =
      (if overflows m a then [] else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q))) := by
    rw [hWrTl]
    by_cases hov : overflows m a <;> simp only [hov, ↓reduceIte, List.flatMap_nil, List.filter_nil, List.flatMap_cons, List.append_nil]
  have hRdTot : dataBytes viewer false (evsPre ++ evsMid2 ++ evsLp ++ evsTl) =
      ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
    unfold dataBytes
    simp only [List.append_assoc, List.flatMap_append, List.filter_append, hPreRd, hMid2Rd, hLpRdFilt, hTlRdFilt, List.append_nil]
    simp [allReads, hSmall]
  have hWrTot : dataBytes viewer true (evsPre ++ evsMid2 ++ evsLp ++ evsTl) =
      (if overflows m a then [] else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q))) := by
    unfold dataBytes
    simp only [List.append_assoc, List.flatMap_append, List.filter_append, hPreWr, hMid2Wr, hWrLp, hTlWrFilt,
      List.nil_append]
  have hCallsTot : calls e (evsPre ++ evsMid2 ++ evsLp ++ evsTl) = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] := by
    simpa only [List.append_assoc] using hCalls_helper (evsMid2 ++ evsLp ++ evsTl) (by simp [hMid2Tgt, hTgtLp, hTgtTl])
  have hStkTot : stackUse e (evsPre ++ evsMid2 ++ evsLp ++ evsTl) ≤ 128 := by
    unfold stackUse; simp only [show (2 : BitVec 5) = 2#5 from rfl]; refine hFoldMax _ 0 (by omega) ?_
    intro x hx; simp only [List.mem_map, List.mem_append] at hx
    rcases hx with ⟨ev, ((hev | hev) | hev) | hev, rfl⟩
    · exact hPreSp ev hev
    · exact hMid2Sp ev hev
    · rw [hSpLp ev hev, hsQ7_sp, hSpSubSub112]; decide
    · rcases hSpTl ev hev with h | h
      · rw [h, hSpSubSub112]; decide
      · rw [h]; simp
  have hRetTot : Returned e ⟨mF, sF⟩ := by
    refine ⟨hPcTl, fun r hr => ?_⟩
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSpFTl
    · exact (hOthTl 3 (by decide)).trans (hsLp_pres4 3 (by decide))
    · exact (hOthTl 4 (by decide)).trans (hsLp_pres4 4 (by decide))
    · exact (hOthTl 8 (by decide)).trans (hsLp_pres4 8 (by decide))
    · rw [hPresTl 9 (by decide), hMemLp]; exact hSavedQ7 3 9 (by decide)
    · rw [hPresTl 18 (by decide), hMemLp]; exact hSavedQ7 4 18 (by decide)
    · rw [hPresTl 19 (by decide), hMemLp]; exact hSavedQ7 5 19 (by decide)
    · rw [hPresTl 20 (by decide), hMemLp]; exact hSavedQ7 6 20 (by decide)
    · rw [hPresTl 21 (by decide), hMemLp]; exact hSavedQ7 7 21 (by decide)
    · rw [hPresTl 22 (by decide), hMemLp]; exact hSavedQ7 8 22 (by decide)
    · rw [hPresTl 23 (by decide), hMemLp]; exact hSavedQ7 9 23 (by decide)
    · rw [hPresTl 24 (by decide), hMemLp]; exact hSavedQ7 10 24 (by decide)
    · rw [hPresTl 25 (by decide), hMemLp]; exact hSavedQ7 11 25 (by decide)
    · rw [hPresTl 26 (by decide), hMemLp]; exact hSavedQ7 12 26 (by decide)
    · exact (hOthTl 27 (by decide)).trans (hsLp_pres4 27 (by decide))
  obtain ⟨evsTot, hevsTot⟩ : ∃ l : List Event, l = evsPre ++ evsMid2 ++ evsLp ++ evsTl := ⟨_, rfl⟩
  have hWalkTot : SailDWalk e.canRead 0 e.sail e.cpu mF sF evsTot := by
    rw [hevsTot, List.append_assoc (evsPre ++ evsMid2)]
    exact hLiftPre mF sF _ (hLiftLp mF sF evsTl hWalkTl)
  have hRdTot' : dataBytes viewer false evsTot =
      ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) :=
    hevsTot ▸ hRdTot
  have hWrTot' : dataBytes viewer true evsTot =
      (if overflows m a then [] else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q))) :=
    hevsTot ▸ hWrTot
  have hWrTot_eq : dataBytes viewer true evsTot =
      (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
       else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q))) := by
    rw [hWrTot']; simp [hSmall]
  have hCallsTot' : calls e evsTot = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] :=
    hevsTot ▸ hCallsTot
  have hStkTot' : stackUse e evsTot ≤ 128 := hevsTot ▸ hStkTot
  have hLenTot : evsTot.length =
      48 + loopSteps m a 0 0 (validatorsCount m a) + balanceTailSteps m a := by
    rw [hevsTot]
    simp only [List.length_append, hPreLen, hMid2Len, hLenLp, hLenTl]
  have hStepBd : evsTot.length ≤ stepBound m a := by
    rw [hLenTot]; unfold stepBound
    have hle := loopSteps_le m a 0 0 (validatorsCount m a)
    unfold balanceTailSteps
    split
    · omega
    · split <;> omega
  have hGuarTot : spec.Guarantees .riscv64 stepBound (stack e) m a (projectFor e viewer sF evsTot) :=
    { result := by
        dsimp only [projectFor, spec, GetTotalActiveBalance.spec]
        by_cases hOv : overflows m a
        · rw [GetTotalActiveBalance.result_overflow (Nat.le_of_not_lt hSmall) hOv,
            show (sF.reg 10).toNat = 4 from by
              change (sF.reg 10#5).toNat = (4#64).toNat
              exact congrArg BitVec.toNat (by simpa only [hOv, ↓reduceIte] using hA0Tl)]
          exact ⟨rfl, fun q hq => by
            rw [hMemTl, ite_eq_left hOv, hMemLp]
            exact hOutStackQ7 q (fun hs => (hBaseAdm.stackApart q hs).2.2 hq)⟩
        · have hsumLt : sumActiveBalances m a < 2 ^ 64 := Nat.lt_of_not_ge hOv
          rw [GetTotalActiveBalance.result_ok (Nat.le_of_not_lt hSmall) hsumLt, show (sF.reg 10).toNat = 0 from by
            simpa [hOv] using congrArg BitVec.toNat hA0Tl]
          refine ⟨rfl, UInt64.ofNat (expectedTotalActiveBalance m a),
            GetTotalActiveBalance.ethLibTotalActiveBalance_eq_getTotalActiveBalance m a hsumLt, ?_⟩
          unfold HoldsU64
          have hOut_addr : (addr a.out).toNat = a.out := by
            unfold Fits at houtFit
            rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hu := u64At_memWrite64 sQ7.mem (addr a.out) (BitVec.ofNat 64 (max effectiveBalanceIncrement (sumActiveBalances m a))) hOutWin.noWrap
          rw [hOut_addr] at hu
          rw [hMemTl, ite_eq_right hOv, hMemLp, hu]
          have hexp : expectedTotalActiveBalance m a = max effectiveBalanceIncrement (sumActiveBalances m a) := rfl
          have hexp_lt : expectedTotalActiveBalance m a < 2 ^ 64 := GetTotalActiveBalance.expectedTotalActiveBalance_lt m a hsumLt
          rw [← hexp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexp_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hexp_lt]
          exact ⟨hexp_lt, rfl⟩
      writes := fun p hp => by
        change p ∈ dataBytes viewer true evsTot at hp
        rw [hWrTot'] at hp
        by_cases hov : overflows m a
        · simp [hov] at hp
        rw [ite_eq_right hov] at hp
        obtain ⟨⟨j, hj, rfl⟩, _⟩ := by simpa [DataAccess.addresses] using hp
        left; change Within a.out 8 _; unfold Within Lantern.Reference.addr; unfold Fits at houtFit
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      reads := fun p hp => by
        change p ∈ dataBytes viewer false evsTot at hp
        rw [hRdTot'] at hp; exact hPreReadsValid p hp
      unchanged := fun q hnw _ hns => by
        dsimp only [projectFor]; rw [hMemTl]
        by_cases hov : overflows m a
        · rw [ite_eq_left hov, hMemLp]; exact hOutStackQ7 q hns
        rw [ite_eq_right hov, hMemLp]
        have hnw' : ¬Within (addr a.out).toNat 8 q := fun hw => hnw (by
          change Within a.out 8 q; unfold Within at hw ⊢; unfold Fits at houtFit
          rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw; exact hw)
        rw [memWrite64_outside _ _ _ hOutWin.noWrap q hnw']
        exact hOutStackQ7 q hns
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evsTot at hc; rw [hCallsTot'] at hc
        change c ∈ ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"]; exact hc
      stack := by
        change stackUse e evsTot ≤ 128; exact hStkTot'
      steps := by dsimp only [projectFor]; exact hStepBd
      effects := rfl }
  exact ⟨mF, sF, evsTot, hWalkTot, hbTl, by
      rw [hevsTot, List.map_append, List.map_append, List.map_append, prefixPC, midPC, hLpPcs, hTailPCs, controlPCs, ite_eq_right hSmall], hGuarTot, hRetTot,
    hRdTot', hWrTot_eq, hCallsTot', by simp [hSmall, hLenTot]⟩

theorem evalIn (e : Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (c1Base c3Base : Addr) (link : LinkedAt e a.preset c1Base c3Base) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      ScalarBoard fSail ∧ evs.map Event.pc = controlPCs e.base c1Base c3Base m a ∧
      spec.Guarantees .riscv64 stepBound (machine.stack e) m a (projectFor e viewer fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes viewer false evs =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) ∧
      dataBytes viewer true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then 59
         else 48 + loopSteps m a 0 0 (validatorsCount m a) +
           balanceTailSteps m a) := by
  have hPreReadsValid := preReadsValid viewer m a hent
  obtain ⟨mQ4, sQ4, evsPre, hi1, lo1, hLiftPre, hbQ4, haQ4', hWin, hAlign, hCR,
      hCodeQ4, hReadQ4, hOutStackQ4, hRaSlotQ4, hSavedQ4, hEpochSlotQ4,
      hPreLen, prefixPC, hCalls_helper, hPreSp, hPreRd, hPreWr,
      hsQ4_pc_small, hsQ4_pc_ok, hsQ4_sp, hsQ4_a0, hsQ4_a1, hsQ4_s3, hsQ4_pres4,
      hSpFit112, hStackWithin, hSpWin112, hSpAlign112, hSpCR112,
      hSp0Win, hSp0Align, hSp0CR, hSpSubSub112⟩ := eval_pre e viewer incl m a hent hadm c1Base c3Base link
  have ⟨_, _, _, _, _, _, hout8, houtFit, _, _, _, _, _, _⟩ := hent
  have ⟨⟨_, hBaseAdm⟩, hCP, hFull⟩ := hadm
  have ⟨htext, _, _, _, _, hram1, _⟩ := hCP
  have hWinText : RAMWindow e.base (presetTextBytes a.preset) := by
    simpa [BitVec.add_zero] using hWin.offset (k := 0) (size := presetTextBytes a.preset) (by cases a.preset <;> decide)
  have hSpan : ∀ off lim, off + lim ≤ fetchTextBytes a.preset → canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) lim = true :=
    fun off lim hle => canReadSpan_of_forall _ lim fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; apply hCR; unfold Within
      have := hWin.noWrap; unfold Fits at this
      have hft : fetchTextBytes a.preset ≤ 232 := by cases a.preset <;> decide
      have hoff64 : off + j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt (by omega)]; omega
  have hL : ∀ off, 0x28 ≤ off →
      (linkedByte a.preset hi1 lo1 (off + 1)).append (linkedByte a.preset hi1 lo1 off) = rHalf a.preset off := fun off h1 =>
    lHalf_eq_rHalf a.preset hi1 lo1 off (.inr h1)
  have hFoldMax : ∀ (l : List Nat) (acc : Nat), acc ≤ 128 → (∀ x ∈ l, x ≤ 128) → l.foldl max acc ≤ 128 := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hl
      exact ih (max acc x) (Nat.max_le.mpr ⟨ha, hl x List.mem_cons_self⟩) (fun y hy => hl y (List.mem_cons_of_mem x hy))
  have hEpRdFilt_helper := epReads_filt_nil e viewer incl hSpFit112 hStackWithin
  by_cases hSmall : scratchSize m a < requiredScratchSize m a
  · -- Error branch
    have hsQ4_pc : sQ4.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := hsQ4_pc_small hSmall
    obtain ⟨mF, sF, evsEp, hWalkEp, hbEp, hLenEp, hEpPCs, hTgtEp, hSpEp, hRdEp, hWrEp, hPcEp, hSpFEp, hA0Ep, hMemEp, hPresEp, hOthEp⟩ :=
      eval_epilogue mQ4 sQ4 a.preset .tooSmall e.base (e.cpu.reg 1#5) (e.cpu.reg 2#5) hi1 lo1 hbQ4 haQ4' hWin hAlign hCR
        hCodeQ4 hsQ4_pc hsQ4_sp
        (fun k hk1 hk2 => hsQ4_sp ▸ hSpWin112 k hk1 hk2)
        (fun k hk1 hk2 => hsQ4_sp ▸ hSpAlign112 k hk1 hk2)
        (fun k hk1 hk2 => hsQ4_sp ▸ hSpCR112 k hk1 hk2)
        (by rw [hsQ4_sp]; exact hRaSlotQ4) hBaseAdm.raEven
    have hRdTot : dataBytes viewer false (evsPre ++ evsEp) =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) := by
      unfold dataBytes; simp only [List.flatMap_append, List.filter_append, hPreRd, hRdEp,
        hEpRdFilt_helper _ rfl, List.append_nil]
      simp only [allReads, hSmall, ite_true, List.append_nil]
    have hWrTot : dataBytes viewer true (evsPre ++ evsEp) = [] := by
      unfold dataBytes; simp only [List.flatMap_append, List.filter_append, hPreWr, hWrEp, List.append_nil]
    have hCallsTot := hCalls_helper evsEp hTgtEp
    have hStkTot : stackUse e (evsPre ++ evsEp) ≤ 128 := by
      unfold stackUse; simp only [show (2 : BitVec 5) = 2#5 from rfl]; refine hFoldMax _ 0 (by omega) ?_
      intro x hx; simp only [List.mem_map, List.mem_append] at hx
      rcases hx with ⟨ev, hev | hev, rfl⟩
      · exact hPreSp ev hev
      · rcases hSpEp ev hev with h | h
        · rw [h, hSpSubSub112]; decide
        · rw [h]; simp
    have hRetTot : Returned e ⟨mF, sF⟩ := by
      refine ⟨hPcEp, fun r hr => ?_⟩
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSpFEp
      · exact (hOthEp 3 (by decide)).trans (hsQ4_pres4 3 (by decide))
      · exact (hOthEp 4 (by decide)).trans (hsQ4_pres4 4 (by decide))
      · exact (hOthEp 8 (by decide)).trans (hsQ4_pres4 8 (by decide))
      · rw [hPresEp 9 (by decide)]; exact hSavedQ4 3 9 (by decide)
      · rw [hPresEp 18 (by decide)]; exact hSavedQ4 4 18 (by decide)
      · rw [hPresEp 19 (by decide)]; exact hSavedQ4 5 19 (by decide)
      · rw [hPresEp 20 (by decide)]; exact hSavedQ4 6 20 (by decide)
      · rw [hPresEp 21 (by decide)]; exact hSavedQ4 7 21 (by decide)
      · rw [hPresEp 22 (by decide)]; exact hSavedQ4 8 22 (by decide)
      · rw [hPresEp 23 (by decide)]; exact hSavedQ4 9 23 (by decide)
      · rw [hPresEp 24 (by decide)]; exact hSavedQ4 10 24 (by decide)
      · rw [hPresEp 25 (by decide)]; exact hSavedQ4 11 25 (by decide)
      · rw [hPresEp 26 (by decide)]; exact hSavedQ4 12 26 (by decide)
      · exact (hOthEp 27 (by decide)).trans (hsQ4_pres4 27 (by decide))
    obtain ⟨evsTot, hevsTot⟩ : ∃ l : List Event, l = evsPre ++ evsEp := ⟨_, rfl⟩
    have hWalkTot : SailDWalk e.canRead 0 e.sail e.cpu mF sF evsTot := hevsTot ▸ hLiftPre mF sF evsEp hWalkEp
    have hRdTot' : dataBytes viewer false evsTot =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack viewer q) && !decide (image viewer q)) :=
      hevsTot ▸ hRdTot
    have hWrTot' : dataBytes viewer true evsTot = [] := hevsTot ▸ hWrTot
    have hWrTot_eq : dataBytes viewer true evsTot =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack viewer q) && !decide (image viewer q))) := by
      simp [hSmall, hWrTot']
    have hCallsTot' : calls e evsTot = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] :=
      hevsTot ▸ hCallsTot
    have hStkTot' : stackUse e evsTot ≤ 128 := hevsTot ▸ hStkTot
    have hLenTot : evsTot.length = 59 := by rw [hevsTot]; simp [hPreLen, hLenEp]
    have hGuarTot : spec.Guarantees .riscv64 stepBound (stack e) m a (projectFor e viewer sF evsTot) :=
      { result := by
          dsimp only [projectFor, spec, GetTotalActiveBalance.spec]
          rw [GetTotalActiveBalance.result_tooSmall hSmall, show sF.reg 10 = 1#64 from by simpa [exitImm] using hA0Ep]
          exact ⟨rfl, fun q hq => by
            rw [hMemEp]; exact hOutStackQ4 q (fun hs => (hBaseAdm.stackApart q hs).2.2 hq)⟩
        writes := fun p hp => by change p ∈ dataBytes viewer true evsTot at hp; rw [hWrTot'] at hp; simp at hp
        reads := fun p hp => by
          change p ∈ dataBytes viewer false evsTot at hp; rw [hRdTot'] at hp
          exact hPreReadsValid p hp
        unchanged := fun q _ _ hns => by dsimp only [projectFor]; rw [hMemEp]; exact hOutStackQ4 q hns
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ calls e evsTot at hc; rw [hCallsTot'] at hc
          change c ∈ ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"]; exact hc
        stack := by
          change stackUse e evsTot ≤ 128; exact hStkTot'
        steps := by dsimp only [projectFor]; rw [hLenTot]; unfold stepBound; omega
        effects := rfl }
    exact ⟨mF, sF, evsTot, hWalkTot, hbEp, by
        rw [hevsTot, List.map_append, prefixPC, hEpPCs, controlPCs, ite_eq_left hSmall]; rfl, hGuarTot, hRetTot,
      hRdTot', hWrTot_eq, hCallsTot', by simp [hSmall, hLenTot]⟩
  · -- Sufficient scratch branch
    have hsQ4_pc : sQ4.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x0c) := hsQ4_pc_ok hSmall
    obtain ⟨sQ5, hsQ5_val⟩ : ∃ sQ5, sQ5 = cpuStep sQ4 (iLdsp 0#6 31#5) := ⟨_, rfl⟩
    obtain ⟨mQ5, hmQ5, hbQ5, haQ5⟩ := step_ldsp mQ4 sQ4 hbQ4 haQ4' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
      (postOff a.preset + 0x0c) (by cases a.preset <;> decide) hWinText hAlign (by cases a.preset <;> decide)
      (by rw [hsQ4_pc]; exact hSpan (postOff a.preset + 0x0c) 2 (by cases a.preset <;> decide))
      (fun _ => by rw [hsQ4_pc]; exact hSpan (postOff a.preset + 0x0c) 4 (by cases a.preset <;> decide))
      hCodeQ4 hsQ4_pc 0x6f82#16 (by rw [hL (postOff a.preset + 0x0c) (by cases a.preset <;> decide)]; exact ch_q0c a.preset)
      (by decide) 0#6 31#5 (by decide) (dec_ldsp_0_31 mQ4 hbQ4) (by decide) (by rfl)
      (by rw [hsQ4_sp]; simpa only [show (0#6 : BitVec 6).toNat = 0 from rfl, Nat.mul_zero, BitVec.add_zero] using hSp0Win)
      (by rw [hsQ4_sp]; simpa only [show (0#6 : BitVec 6).toNat = 0 from rfl, Nat.mul_zero, BitVec.add_zero] using hSp0Align)
      (by rw [hsQ4_sp]; simpa only [show (0#6 : BitVec 6).toNat = 0 from rfl, Nat.mul_zero, BitVec.add_zero] using hSp0CR)
    have hsQ5_def : sQ5 = cpuPut (cpuAdvance sQ4 2) 31#5 (read64Mem sQ4.mem (sQ4.reg 2#5 + 0#64)) := by
      rw [hsQ5_val]; rfl
    have haQ5' : StateAgrees e.canRead mQ5 sQ5 := hsQ5_def.symm ▸ haQ5
    have hsQ5_pc : sQ5.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x0e) := by
      rw [hsQ5_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hsQ4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsQ5_t6 : sQ5.reg 31#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hsQ5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), BitVec.add_zero, hsQ4_sp]
      exact hEpochSlotQ4
    have hsQ5_oth : ∀ r, r ≠ 31#5 → sQ5.reg r = sQ4.reg r := fun r hr => by
      rw [hsQ5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hsQ5_mem : sQ5.mem = sQ4.mem := by rw [hsQ5_def, cpuPut_eq_writeRegCpu]; rfl
    obtain ⟨sQ6, hsQ6_val⟩ : ∃ sQ6, sQ6 = cpuStep sQ5 (iCli 0#6 12#5) := ⟨_, rfl⟩
    obtain ⟨mQ6, hmQ6, hbQ6, haQ6⟩ := step_rvc_gpr mQ5 sQ5 hbQ5 haQ5' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
      (postOff a.preset + 0x0e) (by cases a.preset <;> decide) hWinText hAlign (by cases a.preset <;> decide)
      (by rw [hsQ5_pc]; exact hSpan (postOff a.preset + 0x0e) 2 (by cases a.preset <;> decide))
      (fun _ => by rw [hsQ5_pc]; exact hSpan (postOff a.preset + 0x0e) 4 (by cases a.preset <;> decide))
      (hsQ5_mem ▸ hCodeQ4) hsQ5_pc 0x4601#16 (by rw [hL (postOff a.preset + 0x0e) (by cases a.preset <;> decide)]; exact ch_q0e a.preset) (by decide)
      (iCli 0#6 12#5) (.Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, .Regidx 0#5, .Regidx 12#5, .ADDI)))
      12#5 0#64 (dec_cli_0_12 mQ5 hbQ5)
      (by dsimp only [executeSupported, executeScalar, iCli]; rfl)
      (by
        have he := exec_ITYPE (setNextPC mQ5 (cpuAdvance sQ5 2).pc) sQ5 (haQ5'.regs.next _)
          ((0#6 : BitVec 6).signExtend 12) 0#5 12#5 .ADDI
        dsimp only at he; rw [show sQ5.reg 0#5 = 0#64 from rfl, BitVec.zero_add] at he; exact he)
      (hOk4 := by intro _; cases a.preset <;> decide)
    have hsQ6_def : sQ6 = cpuPut (cpuAdvance sQ5 2) 12#5 0#64 := by rw [hsQ6_val]; rfl
    have haQ6' : StateAgrees e.canRead mQ6 sQ6 := hsQ6_def.symm ▸ haQ6
    have hsQ6_pc : sQ6.pc = e.base + BitVec.ofNat 64 (postOff a.preset + 0x10) := by
      rw [hsQ6_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [ite_eq_right (by decide)]; dsimp only
      rw [hsQ5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsQ6_a2 : sQ6.reg 12#5 = BitVec.ofNat 64 0 := by
      rw [hsQ6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    have hsQ6_oth : ∀ r, r ≠ 12#5 → sQ6.reg r = sQ5.reg r := fun r hr => by
      rw [hsQ6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hsQ6_mem : sQ6.mem = sQ4.mem := by rw [hsQ6_def, cpuPut_eq_writeRegCpu]; exact hsQ5_mem
    obtain ⟨sQ7, hsQ7_val⟩ : ∃ sQ7, sQ7 = cpuStep sQ6 iBeqzEmpty := ⟨_, rfl⟩
    obtain ⟨mQ7, hmQ7, hbQ7, haQ7⟩ := step_rvc_beqz_empty mQ6 sQ6 hbQ6 haQ6' e.base (presetTextBytes a.preset) (linkedByte a.preset hi1 lo1)
      (postOff a.preset + 0x10) (by cases a.preset <;> decide) hWinText hAlign (by cases a.preset <;> decide)
      (by rw [hsQ6_pc]; exact hSpan (postOff a.preset + 0x10) 2 (by cases a.preset <;> decide))
      (fun _ => by rw [hsQ6_pc]; exact hSpan (postOff a.preset + 0x10) 4 (by cases a.preset <;> decide))
      (hsQ6_mem ▸ hCodeQ4) hsQ6_pc (by rw [hL (postOff a.preset + 0x10) (by cases a.preset <;> decide)]; exact ch_q10 a.preset)
    have hsQ7_def : sQ7 = { sQ6 with pc := if sQ6.reg 11#5 = 0#64 then sQ6.pc + 38#64 else (cpuAdvance sQ6 2).pc } := by
      rw [hsQ7_val]; rfl
    have haQ7' : StateAgrees e.canRead mQ7 sQ7 := hsQ7_def.symm ▸ haQ7
    have hsQ7_mem : sQ7.mem = sQ4.mem := by rw [hsQ7_def]; exact hsQ6_mem
    have hsQ7_a1 : sQ6.reg 11#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hsQ6_oth 11#5 (by decide), hsQ5_oth 11#5 (by decide), hsQ4_a1]
    have hsQ7_oth : ∀ r, r ≠ 12#5 → r ≠ 31#5 → sQ7.reg r = sQ4.reg r := fun r h12 h31 => by
      rw [hsQ7_def, cpu_with_pc_reg, hsQ6_oth r h12, hsQ5_oth r h31]
    have hsQ7_sp : sQ7.reg 2#5 = e.cpu.reg 2#5 - 112#64 :=
      (hsQ7_oth 2#5 (by decide) (by decide)).trans hsQ4_sp
    have hsQ7_s3 : sQ7.reg 19#5 = addr a.out :=
      (hsQ7_oth 19#5 (by decide) (by decide)).trans hsQ4_s3
    have hsQ7_a0 : sQ7.reg 10#5 = addr (validatorAddr m a 0) :=
      (hsQ7_oth 10#5 (by decide) (by decide)).trans hsQ4_a0
    have hsQ7_a2 : sQ7.reg 12#5 = BitVec.ofNat 64 0 := by
      rw [hsQ7_def, cpu_with_pc_reg, hsQ6_a2]
    have hsQ7_t6 : sQ7.reg 31#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hsQ7_def, cpu_with_pc_reg, hsQ6_oth 31#5 (by decide), hsQ5_t6]
    have hsQ7_pres4 : ∀ r ∈ [3, 4, 8, 27], sQ7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      have hne : BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 31#5 := by
        rcases (by simpa using hr : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27) with rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide⟩
      rw [hsQ7_oth _ hne.1 hne.2]; exact hsQ4_pres4 r hr
    let evsMid2 := [mkEvent sQ4 (iLdsp 0#6 31#5), mkEvent sQ5 (iCli 0#6 12#5), mkEvent sQ6 iBeqzEmpty]
    have hLiftMid2 : ∀ mPost sPost evsPost,
        SailDWalk e.canRead 0 mQ7 sQ7 mPost sPost evsPost →
        SailDWalk e.canRead 0 e.sail e.cpu mPost sPost (evsPre ++ evsMid2 ++ evsPost) := fun mPost sPost evsPost hw => by
      rw [List.append_assoc]
      exact hLiftPre mPost sPost _ (
        SailDWalk.step (by rfl) (by rfl) hmQ5 hsQ5_val haQ5' (
        SailDWalk.step (by rfl) (by rfl) hmQ6 hsQ6_val haQ6' (
        SailDWalk.step (by rfl) (by rfl) hmQ7 hsQ7_val haQ7' hw)))
    have hMid2Rd : (((evsMid2.flatMap Event.accesses).filter fun da => da.write == false).flatMap DataAccess.addresses).filter
        (fun q => !decide (stack viewer q) && !decide (image viewer q)) = [] := by
      have hld_rd : (([mkEvent sQ4 (iLdsp 0#6 31#5), mkEvent sQ5 (iCli 0#6 12#5), mkEvent sQ6 iBeqzEmpty].flatMap Event.accesses).filter
          fun da => da.write == false) = [⟨false, sQ4.reg 2#5 + 0#64, 8⟩] := by
        dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
          iLdsp, iCli, iBeqzEmpty]; simp
      rw [hld_rd, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_eq_nil_iff]
      intro q hq; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      intro ⟨hns, _⟩; apply hns; apply incl; apply hStackWithin 112 8 (by omega) (by omega)
      obtain ⟨j, hj, rfl⟩ := by simpa [DataAccess.addresses] using hq
      unfold Within; rw [hsQ4_sp]
      have hw := hSp0Win.noWrap; unfold Fits at hw
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    have hMid2Wr : ((evsMid2.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
      dsimp only [evsMid2, mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        iLdsp, iCli, iBeqzEmpty]; simp
    have hMid2Tgt : evsMid2.filterMap Event.target = [] := by
      dsimp only [evsMid2, mkEvent, targetAt, iLdsp, iCli, iBeqzEmpty]; simp
    have hMid2Sp : ∀ ev ∈ evsMid2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evsMid2, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> dsimp only [mkEvent]
      · rw [hsQ4_sp, hSpSubSub112]; decide
      · rw [hsQ5_oth 2#5 (by decide), hsQ4_sp, hSpSubSub112]; decide
      · rw [hsQ6_oth 2#5 (by decide), hsQ5_oth 2#5 (by decide), hsQ4_sp, hSpSubSub112]; decide
    have hOutWin : RAMWindow (addr a.out) 8 := by
      have hcr : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
        (hBaseAdm.writePerm _ (by
          change Within a.out 8 _; unfold Within Lantern.Reference.addr; unfold Fits at houtFit
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)).1
      exact ramWindow_8_of_canRead hram1 _ (by unfold Fits at houtFit ⊢; simp only [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega) hcr
    have hOutAlign : (addr a.out).toNat % 8 = 0 := by
      unfold Fits at houtFit; rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hout8
    have hOutDisjCode : ∀ q, Within (addr a.out).toNat 8 q → ¬Within e.base.toNat (fetchTextBytes a.preset) q := by
      intro q hq him
      apply (hBaseAdm.dataApart q (by
        change Within a.out 8 q; unfold Within at hq ⊢; unfold Fits at houtFit
        rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq; exact hq))
      unfold image; rw [htext]; exact him
    have hOutDisjSp : ∀ q, Within (addr a.out).toNat 8 q → ¬Within (e.cpu.reg 2#5 - 112#64).toNat 112 q := by
      intro q hq hsp
      apply (hBaseAdm.stackApart q (hStackWithin 112 112 (by omega) (by omega) q hsp)).2.2
      change Within a.out 8 q; unfold Within at hq ⊢; unfold Fits at houtFit
      rw [Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq; exact hq
    by_cases hVc0 : validatorsCount m a = 0
    · have hzero : sQ6.reg 11#5 = 0#64 := by rw [hsQ7_a1, hVc0]
      have hsQ7_pc : sQ7.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
        rw [hsQ7_def]; simp only [hzero, ite_true]
        rw [hsQ6_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show postOff a.preset + 0x10 + 38 = tailOff a.preset from by
          cases a.preset <;> simp [tailOff, postOff]]
      exact eval_ok_empty e viewer incl m a hent ⟨⟨⟨a.preset, hCP⟩, hBaseAdm⟩, hCP, hFull⟩ mQ7 sQ7 evsPre evsMid2 hi1 lo1
        c1Base c3Base prefixPC (by simp only [evsMid2, List.map_cons, List.map_nil, mkEvent, hsQ4_pc, hsQ5_pc, hsQ6_pc]) hSmall hVc0
        hLiftMid2 hbQ7 haQ7' hWin hAlign hCR (hsQ7_mem ▸ hCodeQ4) (hsQ7_mem ▸ hOutStackQ4)
        (hsQ7_mem ▸ hRaSlotQ4) (fun k r hkr => hsQ7_mem ▸ hSavedQ4 k r hkr)
        hPreLen rfl hCalls_helper hMid2Tgt hPreSp hMid2Sp hPreRd hMid2Rd hPreWr hMid2Wr
        hsQ7_pc hsQ7_sp hsQ7_a2 hsQ7_s3 hsQ7_pres4 hSpFit112 hStackWithin hSpWin112 hSpAlign112 hSpCR112
        hSpSubSub112 hOutWin hOutAlign hOutDisjCode hOutDisjSp
    · have hvc_pos : 0 < validatorsCount m a := Nat.pos_of_ne_zero hVc0
      have hnz : sQ6.reg 11#5 ≠ 0#64 := by
        rw [hsQ7_a1]; intro h
        have ht := congrArg BitVec.toNat h
        have hvc_lt : validatorsCount m a < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc_lt, show (0#64 : Addr).toNat = 0 from rfl] at ht
        omega
      have hsQ7_pc : sQ7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
        rw [hsQ7_def]; simp only [hnz, ite_false]; dsimp only [cpuAdvance]
        rw [hsQ6_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show postOff a.preset + 0x10 + 2 = loopOff a.preset from by
          cases a.preset <;> simp [loopOff, postOff]]
      exact eval_nonempty e viewer incl m a hent ⟨⟨⟨a.preset, hCP⟩, hBaseAdm⟩, hCP, hFull⟩ mQ7 sQ7 evsPre evsMid2 hi1 lo1
        c1Base c3Base prefixPC (by simp only [evsMid2, List.map_cons, List.map_nil, mkEvent, hsQ4_pc, hsQ5_pc, hsQ6_pc]) hSmall hvc_pos
        hLiftMid2 hbQ7 haQ7' hWin hAlign hCR (hsQ7_mem ▸ hCodeQ4) (hsQ7_mem ▸ hReadQ4) (hsQ7_mem ▸ hOutStackQ4)
        (hsQ7_mem ▸ hRaSlotQ4) (fun k r hkr => hsQ7_mem ▸ hSavedQ4 k r hkr)
        hPreLen rfl hCalls_helper hMid2Tgt hPreSp hMid2Sp hPreRd hMid2Rd hPreWr hMid2Wr
        hsQ7_pc hsQ7_sp hsQ7_a0 (by rw [hsQ7_def, cpu_with_pc_reg, hsQ7_a1]) hsQ7_a2 hsQ7_t6 hsQ7_s3 hsQ7_pres4
        hSpFit112 hStackWithin hSpWin112 hSpAlign112 hSpCR112 hSpSubSub112 hOutWin hOutAlign hOutDisjCode hOutDisjSp

theorem evalAt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (c1Base c3Base : Addr) (link : LinkedAt e a.preset c1Base c3Base) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      ScalarBoard fSail ∧ evs.map Event.pc = controlPCs e.base c1Base c3Base m a ∧
      spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes e false evs =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack e q) && !decide (image e q)) ∧
      dataBytes e true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack e q) && !decide (image e q))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then 59
         else 48 + loopSteps m a 0 0 (validatorsCount m a) +
           balanceTailSteps m a) := by
  exact evalIn e e (fun _ hp => hp) m a hent hadm c1Base c3Base link

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes e false evs =
        ((allReads m a).flatMap DataAccess.addresses).filter (fun q => !decide (stack e q) && !decide (image e q)) ∧
      dataBytes e true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (fun q => !decide (stack e q) && !decide (image e q))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then 59
         else 48 + loopSteps m a 0 0 (validatorsCount m a) +
           balanceTailSteps m a) := by
  obtain ⟨_, _, _, _, _, _, _, u, v, link⟩ := hadm.2.1
  obtain ⟨sm, cpu, evs, hw, _, _, rest⟩ := evalAt e m a hent hadm u v link
  exact ⟨sm, cpu, evs, hw, rest⟩

/-! ## Contract Theorems: `equal`, `publicTrace`, `nonVacuity` -/

/-- A caller may change private stack bytes or ordinary output data without
    changing any instruction address observed during the active balance call. -/
theorem pcs_congr {m n : Lantern.Reference.Memory} {a : Args}
    (h : BalanceCall.Inputs m n a) (b u v : BitVec 64) :
    controlPCs b u v m a = controlPCs b u v n a := by
  have loop : ∀ k i acc, i + k ≤ validatorsCount m a →
      loopPCs b a.preset m a i acc k = loopPCs b a.preset n a i acc k := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro i acc bound
      have hi : i < validatorsCount m a := by omega
      have c : contribution m a i = contribution n a i := by
        unfold contribution
        rw [h.active i hi, h.effective i hi]
      rw [loopPCs, loopPCs]
      simp only [c, h.epoch, h.activation i hi, h.exitEpoch i hi,
        ih (i+1) (acc + contribution n a i) (by omega)]
  unfold controlPCs tailPCs overflows
  rw [h.scratch, h.required, h.total, ← h.count, loop _ 0 0 (by omega)]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hadm.2.1.2.2.2.2.2.2.1]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hadm.2.1.2.2.2.2.2.2.1] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw' hwalk
    rw [hproj]
    exact ⟨hguar, hret⟩

set_option maxHeartbeats 1200000 in
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ hadm₁ hadm₂ hsame hpubBytes hex₁ hex₂
  obtain ⟨fS₁, fC₁, evs₁, hwalk₁, _, _, hRd₁, hWr₁, hCal₁, hLen₁⟩ := eval_fn e₁ m₁ a hent₁ hadm₁
  obtain ⟨fS₂, fC₂, evs₂, hwalk₂, _, _, hRd₂, hWr₂, hCal₂, hLen₂⟩ := eval_fn e₂ m₂ a hent₂ hadm₂
  obtain ⟨evs₁', hw₁', hproj₁⟩ := hex₁
  rw [hadm₁.2.1.2.2.2.2.2.2.1] at hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₁' hwalk₁
  obtain ⟨evs₂', hw₂', hproj₂⟩ := hex₂
  rw [hadm₂.2.1.2.2.2.2.2.2.1] at hw₂'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₂' hwalk₂
  rcases hsame with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hStkEq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by unfold stack; rw [hsp, hbound]
  have hImgEq : ∀ p, image e₁ p ↔ image e₂ p := fun p => by unfold image; rw [hbase, htext]
  have hFiltPred_fn : ∀ (ea eb : Env), (∀ p, stack ea p ↔ stack eb p) → (∀ p, image ea p ↔ image eb p) →
      (fun q => !decide (stack ea q) && !decide (image ea q)) =
      (fun q => !decide (stack eb q) && !decide (image eb q)) := fun ea eb hs hi => by
    funext q
    by_cases hs1 : stack ea q <;> by_cases hi1 : image ea q
    · simp [hs1, hi1, (hs q).mp hs1, (hi q).mp hi1]
    · have hi2 : ¬image eb q := fun h => hi1 ((hi q).mpr h)
      simp [hs1, hi1, (hs q).mp hs1, hi2]
    · have hs2 : ¬stack eb q := fun h => hs1 ((hs q).mpr h)
      simp [hs1, hi1, hs2, (hi q).mp hi1]
    · have hs2 : ¬stack eb q := fun h => hs1 ((hs q).mpr h)
      have hi2 : ¬image eb q := fun h => hi1 ((hi q).mpr h)
      simp [hs1, hi1, hs2, hi2]
  have hFiltPred := hFiltPred_fn e₁ e₂ hStkEq hImgEq
  have hAgree : ∀ q, spec.readable m₁ a q → m₁ q = m₂ q := fun q hq => hpubBytes q hq not_false
  have hStFit := hent₁.2.1
  have hValFit := hent₁.2.2.2.2.1
  have hScrBuf := hent₁.2.2.2.2.2.1
  have hScrEq : scratchSize m₁ a = scratchSize m₂ a := by
    have h8le := hScrBuf.2.1
    have hsc_fit := hScrBuf.2.2
    unfold Fits at hsc_fit
    have hs : ∀ k < 8, m₁ (BitVec.ofNat 64 (a.scratch + k)) = m₂ (BitVec.ofNat 64 (a.scratch + k)) := fun k hk =>
      hAgree _ (Or.inr (Or.inr (by
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))
    exact u64At_of_sameBytes m₁ m₂ a.scratch hs
  have hVcEq : validatorsCount m₁ a = validatorsCount m₂ a := by
    have hvc_le : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hs : ∀ k < 8, m₁ (BitVec.ofNat 64 (a.state + validatorsCountOffset a.preset + k)) =
        m₂ (BitVec.ofNat 64 (a.state + validatorsCountOffset a.preset + k)) := fun k hk =>
      hAgree _ (Or.inl (by
        unfold Within; unfold Fits at hStFit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
    exact u64At_of_sameBytes m₁ m₂ (a.state + validatorsCountOffset a.preset) hs
  have hVoEq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    have hvo_le : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hs : ∀ k < 8, m₁ (BitVec.ofNat 64 (a.state + validatorsOffset a.preset + k)) =
        m₂ (BitVec.ofNat 64 (a.state + validatorsOffset a.preset + k)) := fun k hk =>
      hAgree _ (Or.inl (by
        unfold Within; unfold Fits at hStFit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
    exact u64At_of_sameBytes m₁ m₂ (a.state + validatorsOffset a.preset) hs
  have hReqEq : requiredScratchSize m₁ a = requiredScratchSize m₂ a := by
    unfold requiredScratchSize; rw [hVcEq]
  have hEpEq : currentEpoch m₁ a = currentEpoch m₂ a := by
    have h48 : 48 + 8 ≤ beaconStateMinBytes a.preset := by
      have : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      unfold beaconStateSlotOffset at this; exact this
    have hs : ∀ k < 8, m₁ (BitVec.ofNat 64 (a.state + beaconStateSlotOffset + k)) =
        m₂ (BitVec.ofNat 64 (a.state + beaconStateSlotOffset + k)) := fun k hk =>
      hAgree _ (Or.inl (by
        unfold Within; unfold Fits at hStFit; unfold beaconStateSlotOffset
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
    have hu := u64At_of_sameBytes m₁ m₂ (a.state + beaconStateSlotOffset) hs
    simp only [currentEpoch, hu]
  have hVaEq : ∀ i, validatorAddr m₁ a i = validatorAddr m₂ a i := fun i => by
    unfold validatorAddr validatorAddrAt; rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffset m₁ a from rfl,
      show validatorsPartOffsetAt a.preset m₂ a.state = validatorsPartOffset m₂ a from rfl, hVoEq]
  have hValFields : ∀ i < validatorsCount m₁ a,
      validatorActivationEpoch m₁ a i = validatorActivationEpoch m₂ a i ∧
      validatorExitEpoch m₁ a i = validatorExitEpoch m₂ a i ∧
      validatorEffectiveBalance m₁ a i = validatorEffectiveBalance m₂ a i := by
    intro i hi
    have hvb : validatorAddr m₁ a i + validatorMemBytes ≤ a.state + validatorsPartOffset m₁ a + validatorMemBytes * validatorsCount m₁ a := by
      unfold validatorAddr validatorAddrAt validatorsPartOffset
      have hmul : validatorMemBytes * (i + 1) ≤ validatorMemBytes * validatorsCount m₁ a := Nat.mul_le_mul_left _ (by omega)
      have hsucc : validatorMemBytes * (i + 1) = validatorMemBytes * i + validatorMemBytes := Nat.mul_succ _ _
      omega
    have hvge : a.state + validatorsPartOffset m₁ a ≤ validatorAddr m₁ a i := by unfold validatorAddr validatorAddrAt validatorsPartOffset; omega
    have hvfit : Fits (validatorAddr m₁ a i) validatorMemBytes := by unfold Fits at hValFit ⊢; omega
    have hfld : ∀ off, off + 8 ≤ validatorMemBytes →
        u64At m₁ (validatorAddr m₁ a i + off) = u64At m₂ (validatorAddr m₂ a i + off) := fun off h128 => by
      rw [← hVaEq i]
      exact u64At_of_sameBytes m₁ m₂ (validatorAddr m₁ a i + off) (fun k hk =>
        hAgree _ (Or.inr (Or.inl (by
          unfold Within; unfold Fits at hvfit
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))))
    exact ⟨hfld 104 (by unfold validatorMemBytes; omega), hfld 112 (by unfold validatorMemBytes; omega),
      hfld 80 (by unfold validatorMemBytes; omega)⟩
  have hActive : ∀ i, i < validatorsCount m₁ a → isActiveAt m₁ a i = isActiveAt m₂ a i := by
    intro i hi
    obtain ⟨hact, hex, _⟩ := hValFields i hi
    unfold isActiveAt
    rw [hEpEq, hact, hex]
  have hContribution : ∀ i, i < validatorsCount m₁ a → contribution m₁ a i = contribution m₂ a i := by
    intro i hi
    unfold contribution
    rw [hActive i hi, (hValFields i hi).2.2]
  have hLoopEq : ∀ (rem idx acc : Nat), idx + rem ≤ validatorsCount m₁ a →
      loopReads m₁ a idx rem = loopReads m₂ a idx rem ∧
      loopSteps m₁ a idx acc rem = loopSteps m₂ a idx acc rem ∧
      sumActiveBalancesRem m₁ a rem idx = sumActiveBalancesRem m₂ a rem idx := by
    intro rem; induction rem with
    | zero => intro idx acc _; exact ⟨rfl, rfl, rfl⟩
    | succ rem' ih =>
      intro idx acc hsum
      have hi : idx < validatorsCount m₁ a := by omega
      obtain ⟨hact, hex, heff⟩ := hValFields idx hi
      have ⟨ihR, ihS, ihB⟩ := ih (idx + 1) (acc + contribution m₂ a idx) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [loopReads, iterReads, hVaEq, ihR]
      · simp only [loopSteps, iterSteps, hContribution idx hi, hEpEq, hact, hex, ihS]
      · simp only [sumActiveBalancesRem, hActive idx hi, heff, ihB]
  obtain ⟨_, hlS, hlB⟩ := hLoopEq (validatorsCount m₁ a) 0 0 (by omega)
  have hSumEq : sumActiveBalances m₁ a = sumActiveBalances m₂ a := by
    unfold sumActiveBalances; rw [← hVcEq, hlB]
  have hov_eq : overflows m₁ a ↔ overflows m₂ a := by unfold overflows; rw [hSumEq]
  have hVisitEq : checkedVisits m₁ a 0 0 (validatorsCount m₁ a) = checkedVisits m₂ a 0 0 (validatorsCount m₂ a) := by
    rw [← hVcEq]
    exact checkedVisits_congr m₁ m₂ a 0 0 _ (fun i _ hi => hActive i (by omega))
      (fun i _ hi => (hValFields i (by omega)).2.2)
  have hAllEq : allReads m₁ a = allReads m₂ a := by
    have hlR := (hLoopEq (checkedVisits m₁ a 0 0 (validatorsCount m₁ a)) 0 0
      (by simpa using checkedVisits_le m₁ a 0 0 _)).1
    unfold allReads
    rw [hlR, hScrEq, hReqEq, hVisitEq]
  rw [hproj₁, hproj₂]
  have hRdEq : (project e₁ f₁.cpu evs₁').reads = (project e₂ f₂.cpu evs₂').reads := by
    change dataBytes e₁ false evs₁' = dataBytes e₂ false evs₂'
    rw [hRd₁, hRd₂, hAllEq]; exact congrArg (List.filter · _) hFiltPred
  have hWrEq : (project e₁ f₁.cpu evs₁').writes = (project e₂ f₂.cpu evs₂').writes := by
    change dataBytes e₁ true evs₁' = dataBytes e₂ true evs₂'
    rw [hWr₁, hWr₂, hScrEq, hReqEq]
    simp only [hov_eq]
    split
    · rfl
    · exact congrArg (List.filter · _) hFiltPred
  have hCalEq : (project e₁ f₁.cpu evs₁').calls = (project e₂ f₂.cpu evs₂').calls := by
    change calls e₁ evs₁' = calls e₂ evs₂'; rw [hCal₁, hCal₂]
  have hStepEq : (project e₁ f₁.cpu evs₁').steps = (project e₂ f₂.cpu evs₂').steps := by
    change evs₁'.length = evs₂'.length
    rw [hLen₁, hLen₂, hlS, hScrEq, hReqEq, hVcEq]
    simp only [balanceTailSteps, hov_eq, hSumEq]
  exact ⟨hRdEq, hWrEq, hCalEq, rfl, hStepEq⟩

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, base ≤ k ∧ k < base + n → (fillZeros acc base n).get? k = some 0#8
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases h : base + n = k
    · simp [h]
    · have hk' : base ≤ k ∧ k < base + n := by omega
      have ih := fillZeros_get? acc base n k hk'
      rw [Std.ExtHashMap.get?_eq_getElem?] at ih
      simp [h, ih]

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some bs[i] := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
        Nat.add_zero, beq_self_eq_true, ↓reduceIte, List.getElem_cons_zero]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0xdb0#12
private def nvHi3 : BitVec 20 := 0#20
private def nvLo3 : BitVec 12 := 0xe38#12

private def nvBase : Addr := 0x800bf6e0#64
private def nvC1Base : Addr := 0x800bf4b0#64
private def nvC3Base : Addr := 0x800bf2f0#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨.minimal, 0x81000000, 0x82000000, 0x83000000, .phase0, 0x1be8, 8⟩

private def nvCallerBytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 226 => linkedByte .minimal nvHi1 nvLo1 i.1)
private def nvC1Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 22 => _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte nvHi3 nvLo3 i.1)
private def nvC3Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 10 => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes .minimal)[i.1]!.toBitVec)

private theorem nvCallerBytes_len : nvCallerBytes.length = 226 := List.length_ofFn
private theorem nvC1Bytes_len : nvC1Bytes.length = 22 := List.length_ofFn
private theorem nvC3Bytes_len : nvC3Bytes.length = 10 := List.length_ofFn

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem list_ofFn_get! {n : Nat} (f : Fin n → BitVec 8) (i : Nat) (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [list_getElem!_eq (List.ofFn f) i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226 then
    nvCallerBytes[p.toNat - 0x800bf6e0]!
  else if 0x800bf4b0 ≤ p.toNat ∧ p.toNat < 0x800bf4b0 + 22 then
    nvC1Bytes[p.toNat - 0x800bf4b0]!
  else if 0x800bf2f0 ≤ p.toNat ∧ p.toNat < 0x800bf2f0 + 10 then
    nvC3Bytes[p.toNat - 0x800bf2f0]!
  else if p.toNat = 0x81000000 then 0xe8#8
  else if p.toNat = 0x81000001 then 0x1b#8
  else if p.toNat = 0x81001138 then 0xe8#8
  else if p.toNat = 0x81001139 then 0x1b#8
  else if p.toNat = 0x81001128 then 0xe8#8
  else if p.toNat = 0x81001129 then 0x1b#8
  else if p.toNat = 0x82000000 then 0x08#8
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  (((((((fillBytes (fillBytes (fillBytes
    (fillZeros ∅ 0x80000000 0x80000000)
    0x800bf6e0 nvCallerBytes)
    0x800bf4b0 nvC1Bytes)
    0x800bf2f0 nvC3Bytes).insert 0x81001128 0xe8#8).insert 0x81001129 0x1b#8).insert 0x82000000 0x08#8).insert 0x81000000 0xe8#8).insert 0x81000001 0x1b#8).insert 0x81001138 0xe8#8).insert 0x81001139 0x1b#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.state
      else if r = 11#5 then addr nvArgs.scratch
      else if r = 12#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  let m0 := fillZeros ∅ 0x80000000 0x80000000
  let m1 := fillBytes m0 0x800bf6e0 nvCallerBytes
  let m2 := fillBytes m1 0x800bf4b0 nvC1Bytes
  let m3 := fillBytes m2 0x800bf2f0 nvC3Bytes
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  by_cases h81001139 : p.toNat = 0x81001139
  · simp [h81001139, nvMem]
  · simp only [beq_iff_eq, show ¬(0x81001139 = p.toNat) by omega, ↓reduceIte, Std.ExtHashMap.getElem?_insert]
    by_cases h81001138 : p.toNat = 0x81001138
    · simp [h81001138, nvMem]
    · simp only [show ¬(0x81001138 = p.toNat) by omega, ↓reduceIte]
      by_cases h81000001 : p.toNat = 0x81000001
      · simp [h81000001, nvMem]
      · simp only [show ¬(0x81000001 = p.toNat) by omega, ↓reduceIte]
        by_cases h81000000 : p.toNat = 0x81000000
        · simp [h81000000, nvMem]
        · simp only [show ¬(0x81000000 = p.toNat) by omega, ↓reduceIte]
          by_cases hsc : p.toNat = 0x82000000
          · simp [hsc, nvMem]
          · simp only [show ¬(0x82000000 = p.toNat) by omega, ↓reduceIte]
            by_cases hv1 : p.toNat = 0x81001129
            · simp [hv1, nvMem]
            · simp only [show ¬(0x81001129 = p.toNat) by omega, ↓reduceIte]
              by_cases hv0 : p.toNat = 0x81001128
              · simp [hv0, nvMem]
              · simp only [show ¬(0x81001128 = p.toNat) by omega, ↓reduceIte]
                change m3.get? p.toNat = some (nvMem p)
                by_cases hc3 : 0x800bf2f0 ≤ p.toNat ∧ p.toNat < 0x800bf2f0 + 10
                · have hlen : p.toNat - 0x800bf2f0 < nvC3Bytes.length := by rw [nvC3Bytes_len]; omega
                  have hhit := fillBytes_get?_hit m2 0x800bf2f0 nvC3Bytes (p.toNat - 0x800bf2f0) hlen
                  rw [show 0x800bf2f0 + (p.toNat - 0x800bf2f0) = p.toNat by omega] at hhit
                  rw [hhit]; dsimp only [nvMem]
                  have h0 : ¬(0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226) := by omega
                  have h1 : ¬(0x800bf4b0 ≤ p.toNat ∧ p.toNat < 0x800bf4b0 + 22) := by omega
                  simp only [h0, h1, hc3, and_self, ↓reduceIte]
                  exact congrArg some (list_getElem!_eq nvC3Bytes (p.toNat - 0x800bf2f0) hlen).symm
                · rw [fillBytes_get?_miss m2 0x800bf2f0 nvC3Bytes p.toNat (by rw [nvC3Bytes_len]; omega)]
                  by_cases hc1 : 0x800bf4b0 ≤ p.toNat ∧ p.toNat < 0x800bf4b0 + 22
                  · have hlen : p.toNat - 0x800bf4b0 < nvC1Bytes.length := by rw [nvC1Bytes_len]; omega
                    have hhit := fillBytes_get?_hit m1 0x800bf4b0 nvC1Bytes (p.toNat - 0x800bf4b0) hlen
                    rw [show 0x800bf4b0 + (p.toNat - 0x800bf4b0) = p.toNat by omega] at hhit
                    rw [hhit]; dsimp only [nvMem]
                    have h0 : ¬(0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226) := by omega
                    simp only [h0, hc1, and_self, ↓reduceIte]
                    exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x800bf4b0) hlen).symm
                  · rw [fillBytes_get?_miss m1 0x800bf4b0 nvC1Bytes p.toNat (by rw [nvC1Bytes_len]; omega)]
                    by_cases hc0 : 0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226
                    · have hlen : p.toNat - 0x800bf6e0 < nvCallerBytes.length := by rw [nvCallerBytes_len]; omega
                      have hhit := fillBytes_get?_hit m0 0x800bf6e0 nvCallerBytes (p.toNat - 0x800bf6e0) hlen
                      rw [show 0x800bf6e0 + (p.toNat - 0x800bf6e0) = p.toNat by omega] at hhit
                      rw [hhit]; dsimp only [nvMem]
                      simp only [hc0, and_self, ↓reduceIte]
                      exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x800bf6e0) hlen).symm
                    · rw [fillBytes_get?_miss m0 0x800bf6e0 nvCallerBytes p.toNat
                          (by rw [nvCallerBytes_len]; omega),
                        fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
                      simp [nvMem, hc0, hc1, hc3, hv0, hv1, hsc, h81001139, h81001138, h81000001, h81000000]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnvBase : nvBase.toNat = 0x800bf6e0 := rfl
  have hnvC1Base : nvC1Base.toNat = 0x800bf4b0 := rfl
  have hnvC3Base : nvC3Base.toNat = 0x800bf2f0 := rfl
  have hnvSp : nvSp.toNat = 0x90000000 := rfl
  have hnvReg2 : nvCpu.reg 2#5 = nvSp := rfl
  have hFetchLen : fetchTextBytes .minimal = 228 := rfl
  have hPresetLen : presetTextBytes .minimal = 226 := rfl
  let canReadPred : Addr → Nat → Bool := fun a n => decide (RAMWindow a n)
  let canWritePred : Addr → Nat → Bool := fun a n => decide (RAMWindow a n ∧ ∀ k < n,
    ¬Within 0x800bf6e0 228 (a + BitVec.ofNat 64 k) ∧
    ¬Within 0x800bf4b0 24 (a + BitVec.ofNat 64 k) ∧
    ¬Within 0x800bf2f0 12 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := fetchTextBytes .minimal
      entryOffset := 0
      bound := 128
      calleeName := fun q =>
        if q = nvC1Base then "lantern_get_current_epoch"
        else if q = nvC3Base then "lantern_compute_epoch_at_slot"
        else ""
      view := StateAgrees canReadPred nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase (fetchTextBytes .minimal) ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < presetTextBytes .minimal, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .minimal nvHi1 nvLo1 i
      imageRead := ∀ q, Within nvBase.toNat (fetchTextBytes .minimal) q → canReadPred q 1 = true
      canRead := canReadPred
      canWrite := canWritePred
      execRun := SailDWalk canReadPred 0 }
  have hPlaced : e.placed := by
    refine ⟨by unfold RAMWindow; rw [hnvBase, hFetchLen]; omega, by decide, fun i hi => ?_⟩
    rw [hPresetLen] at hi
    have hadd : (nvBase + BitVec.ofNat 64 i).toNat = 0x800bf6e0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvBase]
      simp [show (0x800bf6e0 : Nat) + i < 2 ^ 64 by omega]
    dsimp only [e, nvCpu, nvMem]
    rw [hadd]; simp only [show 0x800bf6e0 ≤ 0x800bf6e0 + i ∧ 0x800bf6e0 + i < 0x800bf6e0 + 226 by omega,
      and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    dsimp only [nvCallerBytes]; exact list_ofFn_get! _ i hi
  have hpr : HasCalleePreset e .minimal := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl,
      nvC1Base, nvC3Base, nvHi1, nvHi3, nvLo1, nvLo3,
      rfl, by (have hne : nvC3Base ≠ nvC1Base := by decide); dsimp only [e]; simp [hne], by decide, by decide, rfl,
      by unfold RAMWindow; rw [hnvC1Base]; omega, by decide,
      fun j hj => decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC1Base,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC1Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, show nvCpu.reg 2 = nvSp from rfl, hnvSp]; omega
        · simp only [e, image, Within, nvBase, hFetchLen, BitVec.toNat_ofNat]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.1
          simp only [BitVec.add_zero] at h0
          apply h0; exact hq,
      fun i hi => by
        have hi22 : i < 22 := by
          have : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl
          omega
        have hadd : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x800bf4b0 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC1Base,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hc0 : ¬(0x800bf6e0 ≤ 0x800bf4b0 + i ∧ 0x800bf4b0 + i < 0x800bf6e0 + 226) := by omega
        have hc1 : 0x800bf4b0 ≤ 0x800bf4b0 + i ∧ 0x800bf4b0 + i < 0x800bf4b0 + 22 := by
          have : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl; omega
        dsimp only [e, nvCpu, nvMem]
        rw [hadd]; simp only [hc0, hc1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC1Bytes]; exact list_ofFn_get! _ i (by have : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl; omega),
      by unfold RAMWindow; rw [hnvC3Base]; omega, by decide,
      fun j hj => decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC3Base,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC3Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_, ?_⟩
        · simp only [e, stack, show nvCpu.reg 2 = nvSp from rfl, hnvSp]; omega
        · simp only [e, image, Within, nvBase, hFetchLen, BitVec.toNat_ofNat]; omega
        · simp only [Within, nvC1Base, BitVec.toNat_ofNat]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2
          simp only [BitVec.add_zero] at h0
          apply h0; unfold Within; omega,
      fun i hi => by
        have hsz : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes .minimal).size = 10 := by decide
        have hi10 : i < 10 := hsz ▸ hi
        have hadd : (nvC3Base + BitVec.ofNat 64 i).toNat = 0x800bf2f0 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC3Base,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hc0 : ¬(0x800bf6e0 ≤ 0x800bf2f0 + i ∧ 0x800bf2f0 + i < 0x800bf6e0 + 226) := by omega
        have hc1 : ¬(0x800bf4b0 ≤ 0x800bf2f0 + i ∧ 0x800bf2f0 + i < 0x800bf4b0 + 22) := by omega
        have hc3 : 0x800bf2f0 ≤ 0x800bf2f0 + i ∧ 0x800bf2f0 + i < 0x800bf2f0 + 10 := by omega
        dsimp only [e, nvCpu, nvMem]
        rw [hadd]; simp only [hc0, hc1, hc3, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC3Bytes]; exact list_ofFn_get! _ i hi10⟩
  have hvo : validatorsPartOffset nvMem nvArgs = beaconStateMinBytes .minimal := by
    unfold validatorsPartOffset validatorsPartOffsetAt u64At readLE byteAt nvMem nvArgs validatorsOffset
    decide
  have hvc : validatorsCount nvMem nvArgs = 0 := by
    unfold validatorsCount validatorsCountAt u64At readLE byteAt nvMem nvArgs validatorsCountOffset
    decide
  have hscr : scratchSize nvMem nvArgs = 8 := by
    unfold scratchSize u64At readLE byteAt nvMem nvArgs
    decide
  have hlayout : layout nvMem nvArgs := by
    unfold layout
    rw [hvo, hvc, hscr]
    unfold Fits Apart
    decide +kernel
  have hEnt : spec.entry nvMem nvArgs := by
    have hscr_u : u64At nvMem nvArgs.scratch = 8 := hscr
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, ⟨by decide, ?_, ?_⟩, by decide, by unfold Fits; decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvo]; exact Nat.le_refl _
    · rw [hvo]; decide
    · rw [hvo, hvc]; unfold Fits; decide
    · rw [hscr_u]; decide
    · rw [hscr_u]; unfold Fits; decide
    · unfold Apart; dsimp only [nvArgs, beaconStateMinBytes]; omega
    · rw [hvo, hvc]; unfold Apart; dsimp only [nvArgs, beaconStateMinBytes]; omega
    · change Apart nvArgs.out 8 nvArgs.scratch (scratchSize nvMem nvArgs)
      rw [hscr]; unfold Apart; dsimp only [nvArgs]; omega
    · change Apart nvArgs.scratch (scratchSize nvMem nvArgs) nvArgs.state (beaconStateMinBytes .minimal)
      rw [hscr]; unfold Apart; dsimp only [nvArgs, beaconStateMinBytes]; omega
    · change Apart nvArgs.scratch (scratchSize nvMem nvArgs)
        (nvArgs.state + validatorsPartOffset nvMem nvArgs) (validatorMemBytes * validatorsCount nvMem nvArgs)
      rw [hscr, hvo, hvc]; unfold Apart; dsimp only [nvArgs, beaconStateMinBytes]; omega
    · exact hlayout
  refine ⟨e, nvMem, nvArgs, hEnt, ⟨⟨⟨.minimal, hpr⟩, ?_⟩, hpr, ?_⟩⟩
  rotate_left
  · refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro q hq
      unfold argumentByte Within nvArgs at hq
      simp only [stack, e, show nvCpu.reg 2 = nvSp from rfl, hnvSp]
      dsimp only at hq
      rcases hq with hq | hq | hq <;> omega
    · intro q hq
      unfold Within nvArgs at hq; dsimp only at hq
      simp only [image, e, hnvBase, hFetchLen, Within]
      omega
    · intro q hq
      unfold Within nvArgs at hq; dsimp only at hq
      exact decide_eq_true (by unfold RAMWindow; omega)
    · intro q hq
      unfold Within nvArgs at hq; dsimp only at hq
      refine ⟨decide_eq_true (by unfold RAMWindow; omega),
        decide_eq_true ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩⟩
      have hk0 : k = 0 := by omega
      subst k
      simp only [BitVec.add_zero, Within]
      omega
  · refine {
      board := nvSail_board
      view := nvSail_view
      placed := hPlaced
      imageRead := fun q him => decide_eq_true (by
        simp only [Within, hFetchLen] at him
        rw [hnvBase] at him
        unfold RAMWindow; omega)
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [argsList, Lantern.Reference.GetTotalActiveBalance.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, Lantern.Reference.GetTotalActiveBalance.argsList, List.mem_cons, List.not_mem_nil, or_false, nvArgs] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      spAligned := by dsimp only [e, nvCpu, nvSp]; decide
      stackBound := rfl
      stackRAM := by dsimp only [e, nvCpu, nvSp]; decide
      raEven := by decide
      stackApart := fun q hst => by
        simp only [e, stack, show nvCpu.reg 2 = nvSp from rfl, hnvSp, nvBase, BitVec.toNat_ofNat, spec, GetTotalActiveBalance.spec,
          GetTotalActiveBalance.readable, GetTotalActiveBalance.writable, Within, image, hFetchLen] at hst ⊢
        rw [hvo, hvc]
        dsimp only [nvArgs, beaconStateMinBytes, validatorMemBytes] at hst ⊢
        omega
      dataApart := fun q hw him => by
        simp only [spec, GetTotalActiveBalance.spec, GetTotalActiveBalance.writable, Within, nvArgs,
          image, e, nvBase, BitVec.toNat_ofNat, hFetchLen] at hw him
        omega
      stackPerm := fun q hst => by
        simp only [e, stack, show nvCpu.reg 2 = nvSp from rfl, hnvSp] at hst
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), decide_eq_true ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩⟩
        unfold Within
        have hpk : (q + BitVec.ofNat 64 k).toNat = q.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hpk]; omega
      readPerm := fun q hr => by
        simp only [spec, GetTotalActiveBalance.spec, GetTotalActiveBalance.readable, Within] at hr
        rw [hvo, hvc] at hr
        dsimp only [nvArgs, beaconStateMinBytes, validatorMemBytes] at hr
        exact decide_eq_true (by unfold RAMWindow; omega)
      writePerm := fun q hw => by
        simp only [spec, GetTotalActiveBalance.spec, GetTotalActiveBalance.writable, Within, nvArgs] at hw
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), decide_eq_true ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩⟩
        unfold Within
        have hpk : (q + BitVec.ofNat 64 k).toNat = q.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hpk]; omega }

end Witness

end Lantern.RISCV64.lantern_get_total_active_balance
