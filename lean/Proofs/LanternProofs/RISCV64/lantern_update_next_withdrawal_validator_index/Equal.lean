import LanternReference.UpdateNextWithdrawalValidatorIndex
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_update_next_withdrawal_validator_indexImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_next_withdrawal_validator_index` (`fork` object, 80/74 bytes, presets `mainnet`
and `minimal`, forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`) over `LeanRV64D`
(`stepScalar`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_update_next_withdrawal_validator_index

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_update_next_withdrawal_validator_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalValidatorIndex
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.spec
abbrev argsList := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 21

/-! ## Code Images & Relocation Resolution -/

def forkPresetBytes : Preset → Fork → ByteArray
  | .mainnet, .gloas => bytes1
  | .mainnet, _ => bytes0
  | .minimal, .gloas => bytes3
  | .minimal, _ => bytes2

def presetTextBytes : Preset → Nat
  | .mainnet => 80
  | .minimal => 74

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch (`0x48` in `minimal` is 4B-aligned). -/
def fetchTextBytes : Preset → Nat
  | .mainnet => 80
  | .minimal => 76

def fullOff : Preset → Nat
  | .mainnet => 0x16
  | .minimal => 0x14

def sweepOff : Preset → Nat
  | .mainnet => 0x28
  | .minimal => 0x26

def mergeOff : Preset → Nat
  | .mainnet => 0x3a
  | .minimal => 0x36

def retOff : Preset → Nat
  | .mainnet => 0x4c
  | .minimal => 0x46

/-- Linked image byte at `i`, resolving:
    - `mainnet` (`bytes0`/`bytes1`):
      - `+0x12`: `R_RISCV_BRANCH` `.local+0x28` (`0x00f61b63`, `bne a2, a5, +22`)
      - `+0x26`: `R_RISCV_RVC_BRANCH` `.local+0x3a` (`0xa811`, `c.j +20`)
    - `minimal` (`bytes2`/`bytes3`):
      - `+0x10`: `R_RISCV_BRANCH` `.local+0x26` (`0x00f61b63`, `bne a2, a5, +22`)
      - `+0x24`: `R_RISCV_RVC_BRANCH` `.local+0x36` (`0xa809`, `c.j +18`). -/
def linkedByte (p : Preset) (fk : Fork) (i : Nat) : BitVec 8 :=
  let bs := forkPresetBytes p fk
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x12 then 0x63 else if i = 0x13 then 0x1b
      else if i = 0x26 then 0x11 else if i = 0x27 then 0xa8 else raw
    | .minimal =>
      if i = 0x10 then 0x63 else if i = 0x11 then 0x1b
      else if i = 0x24 then 0x09 else if i = 0x25 then 0xa8 else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (fk : Fork) (off : Nat) : BitVec 16 :=
  (linkedByte p fk (off + 1)).append (linkedByte p fk off)

private def lWord (p : Preset) (fk : Fork) (off : Nat) : BitVec 32 :=
  (((linkedByte p fk (off + 3)).append (linkedByte p fk (off + 2))).append
    (linkedByte p fk (off + 1))).append (linkedByte p fk off)

private theorem relocs_check :
    relocations0 = [⟨0x12, ".local+0x28", "R_RISCV_BRANCH"⟩, ⟨0x26, ".local+0x3a", "R_RISCV_RVC_BRANCH"⟩] ∧
    relocations1 = [⟨0x12, ".local+0x28", "R_RISCV_BRANCH"⟩, ⟨0x26, ".local+0x3a", "R_RISCV_RVC_BRANCH"⟩] ∧
    relocations2 = [⟨0x10, ".local+0x26", "R_RISCV_BRANCH"⟩, ⟨0x24, ".local+0x36", "R_RISCV_RVC_BRANCH"⟩] ∧
    relocations3 = [⟨0x10, ".local+0x26", "R_RISCV_BRANCH"⟩, ⟨0x24, ".local+0x36", "R_RISCV_RVC_BRANCH"⟩] ∧
    bytes0.size = 80 ∧ bytes1.size = 80 ∧ bytes2.size = 74 ∧ bytes3.size = 74 := by
  exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

-- Head words/halfwords
private theorem lw_m00 (fk : Fork) : lWord .mainnet fk 0x00 = 0x000808b7#32 := by cases fk <;> decide
private theorem lw_m04 (fk : Fork) : lWord .mainnet fk 0x04 = 0x13088893#32 := by cases fk <;> decide
private theorem lh_m08 (fk : Fork) : lHalf .mainnet fk 0x08 = 0x98aa#16 := by cases fk <;> decide
private theorem lw_m0a (fk : Fork) : lWord .mainnet fk 0x0a = 0x0008b703#32 := by cases fk <;> decide
private theorem lh_m0e (fk : Fork) : lHalf .mainnet fk 0x0e = 0x6990#16 := by cases fk <;> decide
private theorem lh_m10 (fk : Fork) : lHalf .mainnet fk 0x10 = 0x47c1#16 := by cases fk <;> decide
private theorem lw_m12 (fk : Fork) : lWord .mainnet fk 0x12 = 0x00f61b63#32 := by cases fk <;> decide

private theorem lh_n00 (fk : Fork) : lHalf .minimal fk 0x00 = 0x6885#16 := by cases fk <;> decide
private theorem lw_n02 (fk : Fork) : lWord .minimal fk 0x02 = 0x13088893#32 := by cases fk <;> decide
private theorem lh_n06 (fk : Fork) : lHalf .minimal fk 0x06 = 0x98aa#16 := by cases fk <;> decide
private theorem lw_n08 (fk : Fork) : lWord .minimal fk 0x08 = 0x0008b703#32 := by cases fk <;> decide
private theorem lh_n0c (fk : Fork) : lHalf .minimal fk 0x0c = 0x6990#16 := by cases fk <;> decide
private theorem lh_n0e (fk : Fork) : lHalf .minimal fk 0x0e = 0x4791#16 := by cases fk <;> decide
private theorem lw_n10 (fk : Fork) : lWord .minimal fk 0x10 = 0x00f61b63#32 := by cases fk <;> decide

-- Full branch (relative to fullOff p)
private theorem lh_full0 (p : Preset) (fk : Fork) : lHalf p fk (fullOff p) = 0x167d#16 := by cases p <;> cases fk <;> decide
private theorem lw_full2 (p : Preset) (fk : Fork) : lWord p fk (fullOff p + 2) = 0x03000693#32 := by cases p <;> cases fk <;> decide
private theorem lw_full6 (p : Preset) (fk : Fork) : lWord p fk (fullOff p + 6) = 0x02d606b3#32 := by cases p <;> cases fk <;> decide
private theorem lh_full10 (p : Preset) (fk : Fork) : lHalf p fk (fullOff p + 10) = 0x96ae#16 := by cases p <;> cases fk <;> decide
private theorem lh_full12 (p : Preset) (fk : Fork) : lHalf p fk (fullOff p + 12) = 0x7294#16 := by cases p <;> cases fk <;> decide
private theorem lh_full14 (p : Preset) (fk : Fork) : lHalf p fk (fullOff p + 14) = 0x0685#16 := by cases p <;> cases fk <;> decide
private theorem lh_full16 (p : Preset) (fk : Fork) :
    lHalf p fk (fullOff p + 16) = match p with | .mainnet => 0xa811#16 | .minimal => 0xa809#16 := by
  cases p <;> cases fk <;> decide

-- Sweep branch
private theorem lw_swM0 (fk : Fork) : lWord .mainnet fk 0x28 = 0x0029c8b7#32 := by cases fk <;> decide
private theorem lw_swM4 (fk : Fork) :
    lWord .mainnet fk 0x2c = match fk with | .gloas => 0x28088893#32 | _ => 0x27088893#32 := by
  cases fk <;> decide
private theorem lh_swM8 (fk : Fork) : lHalf .mainnet fk 0x30 = 0x98aa#16 := by cases fk <;> decide
private theorem lw_swMa (fk : Fork) : lWord .mainnet fk 0x32 = 0x0008b683#32 := by cases fk <;> decide
private theorem lh_swMe (fk : Fork) : lHalf .mainnet fk 0x36 = 0x6791#16 := by cases fk <;> decide
private theorem lh_swM10 (fk : Fork) : lHalf .mainnet fk 0x38 = 0x96be#16 := by cases fk <;> decide

private theorem lh_swN0 (fk : Fork) : lHalf .minimal fk 0x26 = 0x688d#16 := by cases fk <;> decide
private theorem lw_swN2 (fk : Fork) :
    lWord .minimal fk 0x28 = match fk with | .gloas => 0x88088893#32 | _ => 0x87088893#32 := by
  cases fk <;> decide
private theorem lh_swN6 (fk : Fork) : lHalf .minimal fk 0x2c = 0x98aa#16 := by cases fk <;> decide
private theorem lw_swN8 (fk : Fork) : lWord .minimal fk 0x2e = 0x0008b683#32 := by cases fk <;> decide
private theorem lh_swNc (fk : Fork) : lHalf .minimal fk 0x32 = 0x47c1#16 := by cases fk <;> decide
private theorem lh_swNe (fk : Fork) : lHalf .minimal fk 0x34 = 0x96be#16 := by cases fk <;> decide

-- Merge + return tail (relative to mergeOff p)
private theorem lw_mg0 (p : Preset) (fk : Fork) : lWord p fk (mergeOff p) = 0x02e6f6b3#32 := by cases p <;> cases fk <;> decide
private theorem lw_mgM4 (fk : Fork) : lWord .mainnet fk (mergeOff .mainnet + 4) = 0x0029c8b7#32 := by cases fk <;> decide
private theorem lw_mgM8 (fk : Fork) :
    lWord .mainnet fk (mergeOff .mainnet + 8) = match fk with | .gloas => 0x28088893#32 | _ => 0x27088893#32 := by
  cases fk <;> decide
private theorem lh_mgMc (fk : Fork) : lHalf .mainnet fk (mergeOff .mainnet + 12) = 0x98aa#16 := by cases fk <;> decide
private theorem lw_mgMe (fk : Fork) : lWord .mainnet fk (mergeOff .mainnet + 14) = 0x00d8b023#32 := by cases fk <;> decide

private theorem lh_mgN4 (fk : Fork) : lHalf .minimal fk (mergeOff .minimal + 4) = 0x688d#16 := by cases fk <;> decide
private theorem lw_mgN6 (fk : Fork) :
    lWord .minimal fk (mergeOff .minimal + 6) = match fk with | .gloas => 0x88088893#32 | _ => 0x87088893#32 := by
  cases fk <;> decide
private theorem lh_mgNa (fk : Fork) : lHalf .minimal fk (mergeOff .minimal + 10) = 0x98aa#16 := by cases fk <;> decide
private theorem lw_mgNc (fk : Fork) : lWord .minimal fk (mergeOff .minimal + 12) = 0x00d8b023#32 := by cases fk <;> decide

private theorem lh_ret0 (p : Preset) (fk : Fork) : lHalf p fk (retOff p) = 0x4501#16 := by cases p <;> cases fk <;> decide
private theorem lh_ret2 (p : Preset) (fk : Fork) : lHalf p fk (retOff p + 2) = 0x8082#16 := by cases p <;> cases fk <;> decide

/-! ## Decoded Instructions -/

private abbrev iLui (imm : BitVec 20) (rd : Reg) : instruction := .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))
private abbrev iClui (imm : BitVec 6) (rd : Reg) : instruction := .Make_instruction_C (.C_LUI (imm, .Regidx rd))
private abbrev iAddi (imm : BitVec 12) (rs1 rd : Reg) : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
private abbrev iCadd (rsd rs2 : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
private abbrev iLd (rd : Reg) : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8))
private abbrev iCldCnt : instruction := .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev iCldVal : instruction := .Make_instruction_C (.C_LD (4#5, .Cregidx 5#3, .Cregidx 5#3))
private abbrev iCli (v : BitVec 6) (rd : Reg) : instruction := .Make_instruction_C (.C_LI (v, .Regidx rd))
private abbrev iBne : instruction := .Make_instruction_B (.BTYPE (0x16#13, .Regidx 15#5, .Regidx 12#5, .BNE))
private abbrev iCaddiM1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5))
private abbrev iCaddiP1 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 13#5))
private abbrev iMul : instruction :=
  .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 13#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev iCj (p : Preset) : instruction :=
  .Make_instruction_C (.C_J (match p with | .mainnet => 0xa#11 | .minimal => 0x9#11))
private abbrev iRemu : instruction :=
  .Make_instruction_R (.REM (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, true))
private abbrev iSd : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 17#5, 8))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui_80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000808b7#32).run m = .ok (iLui 0x80#20 17#5) m := by
  unfold ext_decode encdec_backwards iLui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui_29c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok (iLui 0x29c#20 17#5) m := by
  unfold ext_decode encdec_backwards iLui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok (iClui 1#6 17#5) m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_clui_3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok (iClui 3#6 17#5) m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_clui_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6791#16).run m = .ok (iClui 4#6 15#5) m := by
  have hne : (regidx.Regidx 15#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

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
private theorem dec_addi_48 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03000693#32).run m = .ok (iAddi 48#12 0#5 13#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_270 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x27088893#32).run m = .ok (iAddi 0x270#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_280 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x28088893#32).run m = .ok (iAddi 0x280#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_870 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x87088893#32).run m = .ok (iAddi 0x870#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_880 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x88088893#32).run m = .ok (iAddi 0x880#12 17#5 17#5) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd_a7_a0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok (iCadd 17#5 10#5) m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd_a3_a1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96ae#16).run m = .ok (iCadd 13#5 11#5) m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cadd_a3_a5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96be#16).run m = .ok (iCadd 13#5 15#5) m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok (iLd 14#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b683#32).run m = .ok (iLd 13#5) m := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cld_cnt (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6990#16).run m = .ok iCldCnt m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldCnt
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cld_val (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7294#16).run m = .ok iCldVal m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldVal
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x47c1#16).run m = .ok (iCli 16#6 15#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4791#16).run m = .ok (iCli 4#6 15#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (iCli 0#6 10#5) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00f61b63#32).run m = .ok iBne m := by
  unfold ext_decode encdec_backwards iBne
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi_m1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x167d#16).run m = .ok iCaddiM1 m := by
  have hne : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddiM1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddi_p1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0685#16).run m = .ok iCaddiP1 m := by
  have hne : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddiP1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d606b3#32).run m = .ok iMul m := by
  unfold ext_decode encdec_backwards iMul
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rw [show BitVec.extractLsb' 12 (14 - 12 + 1) (47580851#32 : BitVec 32) = (0#3 : BitVec (14 - 12 + 1)) from by decide]
  rw [show encdec_mul_op_backwards (0#3 : BitVec 3) =
    pure { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } from rfl]
  simp only [run_pure, run_orM, run_ext_m_ok m b, ite_true]
  rfl

private theorem dec_cj_m (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xa811#16).run m = .ok (iCj .mainnet) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCj
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cj_n (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xa809#16).run m = .ok (iCj .minimal) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCj
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_remu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e6f6b3#32).run m = .ok iRemu m := by
  unfold ext_decode encdec_backwards iRemu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d8b023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m b.bare]

/-! ## Contract Machine Setup -/

def CodePlaced (p : Preset) (fk : Fork) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = linkedByte p fk i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, _, false, 8)) =>
      [⟨false, s.reg 17#5, 8⟩]
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨false, s.reg 11#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LD (4#5, .Cregidx 5#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 13#5 + 32#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 17#5, 8)) =>
      [⟨true, s.reg 17#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (((imm.signExtend 20) +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64))
  | .Make_instruction_C (.C_LD (4#5, .Cregidx 5#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 13#5 + 32#64))
  | .Make_instruction_C (.C_LI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (v.signExtend 64)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)) =>
      { s with pc := if s.reg rs1 ≠ s.reg rs2 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 13#5, _)) =>
      cpuPut (cpuAdvance s 4) 13#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_J imm) =>
      { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
  | .Make_instruction_R (.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, true)) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat))
  | .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 17#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 17#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_iLui (s : CPU) (imm : BitVec 20) (rd : Reg) :
    cpuStep s (iLui imm rd) = cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64) := rfl
private theorem cpuStep_iClui (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (iClui imm rd) = cpuPut (cpuAdvance s 2) rd (((imm.signExtend 20) +++ 0#12).signExtend 64) := rfl
private theorem cpuStep_iAddi (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (iAddi imm rs1 rd) = cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64) := rfl
private theorem cpuStep_iCadd (s : CPU) (rsd rs2 : Reg) :
    cpuStep s (iCadd rsd rs2) = cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2) := rfl
private theorem cpuStep_iLd (s : CPU) (rd : Reg) :
    cpuStep s (iLd rd) = cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg 17#5)) := rfl
private theorem cpuStep_iCldCnt (s : CPU) :
    cpuStep s iCldCnt = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64)) := rfl
private theorem cpuStep_iCldVal (s : CPU) :
    cpuStep s iCldVal = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 13#5 + 32#64)) := rfl
private theorem cpuStep_iCli (s : CPU) (v : BitVec 6) (rd : Reg) :
    cpuStep s (iCli v rd) = cpuPut (cpuAdvance s 2) rd (v.signExtend 64) := rfl
private theorem cpuStep_iBne (s : CPU) :
    cpuStep s iBne =
      { s with pc := if s.reg 12#5 ≠ s.reg 15#5 then s.pc + (0x16#13 : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_iCaddiM1 (s : CPU) :
    cpuStep s iCaddiM1 = cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + (0x3f#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_iCaddiP1 (s : CPU) :
    cpuStep s iCaddiP1 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + (1#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_iMul (s : CPU) :
    cpuStep s iMul = cpuPut (cpuAdvance s 4) 13#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_iCj (p : Preset) (s : CPU) :
    cpuStep s (iCj p) =
      { s with pc := s.pc + ((match p with | .mainnet => 0xa#11 | .minimal => 0x9#11) +++ 0#1).signExtend 64 } := by
  cases p <;> rfl
private theorem cpuStep_iRemu (s : CPU) :
    cpuStep s iRemu = cpuPut (cpuAdvance s 4) 13#5 (BitVec.ofNat 64 ((s.reg 13#5).toNat % (s.reg 14#5).toNat)) := rfl
private theorem cpuStep_iSd (s : CPU) :
    cpuStep s iSd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 17#5) (s.reg 13#5) } := rfl
private theorem cpuStep_iRet (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (v : Variant) : Prop :=
  let fk := v.fork.getD .capella
  e.textBytes = presetTextBytes v.preset ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced v.preset fk e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes v.preset) q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

/-! ## Address, Arithmetic, and Memory Helpers -/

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

private theorem code_readValue_2 {p : Preset} {fk : Fork} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p fk base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p fk off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]; rfl

private theorem code_readValue_4 {p : Preset} {fk : Fork} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p fk base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p fk off := by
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

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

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

private theorem exec_REMU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_R (.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0; apply hnz; apply BitVec.eq_of_toNat_eq; exact Int.ofNat.inj h0
  have hmod_lt : (s.reg rs1).toNat % (s.reg rs2).toNat < 2 ^ 64 := by
    have hpos : 0 < (s.reg rs2).toNat := by
      rcases Nat.eq_zero_or_pos (s.reg rs2).toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hnz
      · exact hp
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_of_lt (s.reg rs2).isLt)
  have htrunc : to_bits_truncate (l := 64)
      (Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htmod : Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tmod (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    rw [htmod]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) %
        ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) % (2 ^ 65 : Int) = _
      omega
    rw [hmod65, Int.toNat_natCast, Nat.mod_eq_of_lt hmod_lt]
  simp [executeSupported, executeScalar, execute_REM, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, htrunc, RETIRE_SUCCESS]

private theorem validators_count_offset_fits (p : Preset) (fk : Fork) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem next_idx_offset_fits (p : Preset) (fk : Fork) :
    nextWithdrawalValidatorIndexOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem fits_validators_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + validatorsCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := validators_count_offset_fits a.preset a.fork; omega

private theorem fits_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢; have := next_idx_offset_fits a.preset a.fork; omega

private theorem fits_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem fits_last_validator_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) :
    Fits (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) 8 := by
  unfold Fits at hfit ⊢
  simp only [withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem within_validators_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_validators_count a hfit
  have hadd := addr_add_nat (a.state + validatorsCountOffset a.preset) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + validatorsCountOffset a.preset + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := validators_count_offset_fits a.preset a.fork; omega

private theorem within_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) := by
  have hfit' := fits_next_idx a hfit
  have hadd := addr_add_nat (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := next_idx_offset_fits a.preset a.fork; omega

private theorem within_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  have hfit' := fits_count a m hfit
  have hadd := addr_add_nat (a.withdrawals + 16) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 16 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalsBytes at hfit ⊢; omega

private theorem within_last_validator_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
        BitVec.ofNat 64 j) := by
  have hfit' := fits_last_validator_index a m hfit hpos
  have hadd := addr_add_nat (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) j
    (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8 + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧
    BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  decide +revert

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m1 (addr (a + off + j)) = m2 (addr (a + off + j))) →
      readLE m1 (a + off) n = readLE m2 (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have h' := hsub (j + 1) (by omega)
        rwa [show a + (off + 1) + j = a + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show a + off + 1 = a + (off + 1) from by omega, hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem maxWithdrawals_pos (p : Preset) : 0 < maxWithdrawalsPerPayload p := by
  cases p <;> decide

/-! ## Opaque Generic Step Lemmas -/

private theorem step_lui {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p) (hft4 : off + 4 ≤ fetchTextBytes p)
    (imm : BitVec 20) (rd : Reg) (w32 : BitVec 32)
    (hw : lWord p fk off = w32) (hnrvc_h : isRVC (lHalf p fk off) = false)
    (hdec : (ext_decode w32).run m = .ok (iLui imm rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iLui imm rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iLui imm rd)) := by
  have hread4 : readValue s.mem s.pc 4 = w32 := by rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iLui imm rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd ((imm +++ 0#12).signExtend 64)) :=
    exec_UTYPE_LUI next imm rd
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iLui imm rd) rd ((imm +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w32 hread4 hnrvc (iLui imm rd) hdec hret, hb', hag'⟩

private theorem step_clui {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (imm : BitVec 6) (rd : Reg) (w16 : BitVec 16)
    (hw : lHalf p fk off = w16) (hrvc : isRVC w16 = true)
    (hdec : (ext_decode_compressed w16).run m = .ok (iClui imm rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iClui imm rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iClui imm rd)) := by
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hread2 : readValue s.mem s.pc 2 = w16 := by rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_U (.UTYPE (imm.signExtend 20, .Regidx rd, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iClui imm rd)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (((imm.signExtend 20) +++ 0#12).signExtend 64)) :=
    exec_UTYPE_LUI next (imm.signExtend 20) rd
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 (iClui imm rd) exp rd (((imm.signExtend 20) +++ 0#12).signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    w16 hread2 hrvc (iClui imm rd) hdec hret, hb', hag'⟩

private theorem step_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p) (hft4 : off + 4 ≤ fetchTextBytes p)
    (imm12 : BitVec 12) (rs1 rd : Reg) (w32 : BitVec 32)
    (hw : lWord p fk off = w32) (hnrvc_h : isRVC (lHalf p fk off) = false)
    (hdec : (ext_decode w32).run m = .ok (iAddi imm12 rs1 rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iAddi imm12 rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAddi imm12 rs1 rd)) := by
  have hread4 : readValue s.mem s.pc 4 = w32 := by rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iAddi imm12 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm12.signExtend 64)) :=
    exec_ITYPE next s (hagree.regs.next pc') imm12 rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 (iAddi imm12 rs1 rd) rd (s.reg rs1 + imm12.signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w32 hread4 hnrvc (iAddi imm12 rs1 rd) hdec hret, hb', hag'⟩

private theorem step_cadd {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (rsd rs2 : Reg) (w16 : BitVec 16)
    (hw : lHalf p fk off = w16) (hrvc : isRVC w16 = true)
    (hdec : (ext_decode_compressed w16).run m = .ok (iCadd rsd rs2) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iCadd rsd rs2)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCadd rsd rs2)) := by
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hread2 : readValue s.mem s.pc 2 = w16 := by rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCadd rsd rs2)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 (iCadd rsd rs2) exp rsd (s.reg rsd + s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    w16 hread2 hrvc (iCadd rsd rs2) hdec hret, hb', hag'⟩

private theorem step_ld_a7 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr) (addrNat : Nat)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p) (hft4 : off + 4 ≤ fetchTextBytes p)
    (rd : Reg) (w32 : BitVec 32)
    (hw : lWord p fk off = w32) (hnrvc_h : isRVC (lHalf p fk off) = false)
    (hdec : (ext_decode w32).run m = .ok (iLd rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha17 : s.reg 17#5 = addr addrNat)
    (hfit : Fits addrNat 8) (hal : addrNat % 8 = 0)
    (hwin : RAMWindow (addr addrNat) 8)
    (hspan : canReadSpan canRead (addr addrNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLd rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iLd rd)) := by
  have hread4 : readValue s.mem s.pc 4 = w32 := by rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr addrNat := by
    rw [h0, BitVec.add_zero, ha17]
  have hal_a : (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : addrNat < 2 ^ 64), hal]
  have hexec : (executeSupported (iLd rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg 17#5))) := by
    have he := execute_LOAD8_RAM next s 17#5 rd 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (ha_eq ▸ hwin) hal_a (ha_eq ▸ hspan)
    simpa [iLd, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iLd rd) rd (read64Mem s.mem (s.reg 17#5)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w32 hread4 hnrvc (iLd rd) hdec hret, hb', hag'⟩

private theorem step_cld_cnt {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p fk off = 0x6990#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha11 : s.reg 11#5 = addr a.withdrawals)
    (hfit : Fits (a.withdrawals + 16) 8) (hal : (a.withdrawals + 16) % 8 = 0)
    (hwin : RAMWindow (addr (a.withdrawals + 16)) 8)
    (hspan : canReadSpan canRead (addr (a.withdrawals + 16)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldCnt) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldCnt) := by
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hread2 : readValue s.mem s.pc 2 = 0x6990#16 := by rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal' => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal'; cases hal'
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal' => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal'; cases hal'
  let exp : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 11#5, .Regidx 12#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldCnt).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iCldCnt, exp]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := by decide
  have hadd : s.reg 11#5 + (16#12 : BitVec 12).signExtend 64 = addr (a.withdrawals + 16) := by
    rw [ha11, h16]; exact addr_add_nat a.withdrawals 16 (by unfold Fits at hfit; omega)
  have hal_a : (s.reg 11#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.withdrawals + 16 < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64))) := by
    have he := execute_LOAD8_RAM next s 11#5 12#5 16#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h16] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldCnt exp 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6990#16 hread2 (by decide) iCldCnt (dec_cld_cnt m hboard) hret, hb', hag'⟩

private theorem step_cld_val {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (mRef : Lantern.Reference.Memory) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p fk off = 0x7294#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha13 : s.reg 13#5 = addr (a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride))
    (hfit : Fits (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) 8)
    (hal : (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) % 8 = 0)
    (hwin : RAMWindow (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8)) 8)
    (hspan : canReadSpan canRead (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldVal) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldVal) := by
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hread2 : readValue s.mem s.pc 2 = 0x7294#16 := by rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal' => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal'; cases hal'
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal' => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal'; cases hal'
  let exp : instruction := .Make_instruction_L (.LOAD (32#12, .Regidx 13#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldVal).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iCldVal, exp]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := by decide
  have hadd : s.reg 13#5 + (32#12 : BitVec 12).signExtend 64 =
      addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) := by
    rw [ha13, h32]
    unfold Fits at hfit
    apply BitVec.eq_of_toNat_eq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride + 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8 < 2 ^ 64)]
    omega
  have hal_a : (s.reg 13#5 + (32#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8 < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 13#5 + 32#64))) := by
    have he := execute_LOAD8_RAM next s 13#5 13#5 32#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h32] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldVal exp 13#5 (read64Mem s.mem (s.reg 13#5 + 32#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x7294#16 hread2 (by decide) iCldVal (dec_cld_val m hboard) hret, hb', hag'⟩

private theorem step_cli {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (v : BitVec 6) (rd : Reg) (w16 : BitVec 16)
    (hw : lHalf p fk off = w16) (hrvc : isRVC w16 = true)
    (hdec : (ext_decode_compressed w16).run m = .ok (iCli v rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iCli v rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCli v rd)) := by
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hread2 : readValue s.mem s.pc 2 = w16 := by rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let imm12 : BitVec 12 := v.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, zreg, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCli v rd)).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, imm12, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = v.signExtend 64 := by
    dsimp only [imm12]; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (v.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 0#5 rd .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    simpa [exp, zreg, zero_extend, Sail.BitVec.zeroExtend, h0, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCli v rd) exp rd (v.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    w16 hread2 hrvc (iCli v rd) hdec hret, hb', hag'⟩

private theorem step_bne {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p) (hft4 : off + 4 ≤ fetchTextBytes p)
    (hw : lWord p fk off = 0x00f61b63#32) (hnrvc_h : isRVC (lHalf p fk off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBne) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBne) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00f61b63#32 := by rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm2 : ((0x16#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBne).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 12#5 ≠ s.reg 15#5) then setNextPC next (s.pc + (0x16#13 : BitVec 13).signExtend 64) else next) := by
    have he := run_BTYPE_BNE next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 12#5 15#5 0x16#13 himm2 hmod2
    by_cases hne : s.reg 12#5 ≠ s.reg 15#5
    · rw [ite_eq_left (by simp [hne])]; rw [ite_eq_left hne] at he; exact he
    · rw [ite_eq_right (by simp [hne])]; rw [ite_eq_right hne] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBne (decide (s.reg 12#5 ≠ s.reg 15#5))
      (s.pc + (0x16#13 : BitVec 13).signExtend 64) hexec
  have hcpu : { s with pc := if decide (s.reg 12#5 ≠ s.reg 15#5) = true then s.pc + (0x16#13 : BitVec 13).signExtend 64 else pc' } =
      cpuStep s iBne := by
    rw [cpuStep_iBne]; by_cases hne : s.reg 12#5 ≠ s.reg 15#5 <;> simp [hne, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00f61b63#32 hread4 hnrvc iBne (dec_bne m hboard) hret, hb', hag'⟩

private theorem step_caddi {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (imm6 : BitVec 6) (rd : Reg) (w16 : BitVec 16)
    (hw : lHalf p fk off = w16) (hrvc : isRVC w16 = true)
    (hdec : (ext_decode_compressed w16).run m = .ok (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins : instruction := .Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hread2 : readValue s.mem s.pc 2 = w16 := by rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let ins : instruction := .Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
  let imm12 : BitVec 12 := imm6.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, ins, exp, imm12, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = imm6.signExtend 64 := by
    dsimp only [imm12]; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 rd rd .ADDI
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (s.reg rd + imm6.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    w16 hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_mul {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p) (hft4 : off + 4 ≤ fetchTextBytes p)
    (hw : lWord p fk off = 0x02d606b3#32) (hnrvc_h : isRVC (lHalf p fk off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iMul) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iMul) := by
  have hread4 : readValue s.mem s.pc 4 = 0x02d606b3#32 := by rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let prod := BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)
  have hexec : (executeSupported iMul).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 prod) := by
    have he := exec_MUL_run next s (hagree.regs.next pc') 13#5 12#5 13#5
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
    simpa [iMul, mult_signed_low, prod] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iMul 13#5 prod hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x02d606b3#32 hread4 hnrvc iMul (dec_mul m hboard) hret, hb', hag'⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (fullOff p + 16)) :
    ∃ m', stepScalar.run m = .ok (some (iCj p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCj p)) := by
  let runCase (w16 : BitVec 16) (imm11 : BitVec 11)
      (hw16 : lHalf p fk (fullOff p + 16) = w16)
      (hwin2 : RAMWindow s.pc 2) (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
      (hmod2 : s.pc.toNat % 2 = 0)
      (hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
      (hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
      (hrvc : isRVC w16 = true)
      (hdec : (ext_decode_compressed w16).run m = .ok (iCj p) m)
      (hexp_imm : (executeSupported (iCj p)).run (setNextPC m (cpuAdvance s 2).pc) =
        .ok (.ExecuteAs (.Make_instruction_J (.JAL ((imm11 +++ 0#1).signExtend 21, zreg)))) (setNextPC m (cpuAdvance s 2).pc))
      (himm_eq : ((imm11 +++ 0#1).signExtend 21 : BitVec 21).signExtend 64 = (imm11 +++ 0#1).signExtend 64)
      (himm2 : (((imm11 +++ 0#1).signExtend 21 : BitVec 21).signExtend 64).toNat % 2 = 0)
      (hcpu : ({ s with pc := s.pc + (imm11 +++ 0#1).signExtend 64 } : CPU) = cpuStep s (iCj p)) :
      ∃ m', stepScalar.run m = .ok (some (iCj p)) m' ∧
        ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCj p)) := by
    have hread2 : readValue s.mem s.pc 2 = w16 := by
      rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans hw16
    let imm21 : BitVec 21 := (imm11 +++ 0#1).signExtend 21
    let exp : instruction := .Make_instruction_J (.JAL (imm21, zreg))
    let fall := (cpuAdvance s 2).pc
    let next := setNextPC m fall
    have hexec : (executeSupported exp).run next =
        .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.pc + (imm11 +++ 0#1).signExtend 64)) 0#5 fall) := by
      have he := run_JAL next s (hagree.regs.next fall)
        (hboard.of_system (SystemRegistersAgree.setNextPC m fall))
        0#5 imm21 fall (lookup_setNextPC m fall) himm2 hmod2
      dsimp only [exp, zreg]; rw [himm_eq] at he; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_jump_expanded m s hagree hboard 2 (iCj p) exp (s.pc + (imm11 +++ 0#1).signExtend 64) hexp_imm hexec
    rw [hcpu] at hag'
    exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
      w16 hread2 hrvc (iCj p) hdec hret, hb', hag'⟩
  cases p
  · exact runCase 0xa811#16 0xa#11 (lh_full16 .mainnet fk)
      (hpc ▸ hpl.1.offset (by decide))
      (fun hal => by
        have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
          hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
        rw [hna] at hal; cases hal)
      (hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide))
      (fun _ => hpc ▸ code_canReadSpan him hpl.1 (by decide))
      (fun hal => by
        have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
          hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
        rw [hna] at hal; cases hal)
      rfl (dec_cj_m m hboard)
      (by simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend])
      rfl rfl rfl
  · exact runCase 0xa809#16 0x9#11 (lh_full16 .minimal fk)
      (hpc ▸ hpl.1.offset (by decide))
      (fun _ => hpc ▸ hpl.1.offset (by decide))
      (hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide))
      (fun _ => hpc ▸ code_canReadSpan him hpl.1 (by decide))
      (fun _ => hpc ▸ code_canReadSpan him hpl.1 (by decide))
      rfl (dec_cj_n m hboard)
      (by simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend])
      rfl rfl rfl

private theorem step_remu {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (mergeOff p))
    (hnz : s.reg 14#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iRemu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRemu) := by
  have hread4 : readValue s.mem s.pc 4 = 0x02e6f6b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (lw_mg0 p fk)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]; cases p <;> cases fk <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let v : Addr := BitVec.ofNat 64 ((s.reg 13#5).toNat % (s.reg 14#5).toNat)
  have hexec : (executeSupported iRemu).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 v) :=
    exec_REMU next s (hagree.regs.next pc') 14#5 13#5 13#5 hnz
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iRemu 13#5 v hexec
  have hcpu : cpuPut (cpuAdvance s 4) 13#5 v = cpuStep s iRemu := rfl
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x02e6f6b3#32 hread4 hnrvc iRemu (dec_remu m hboard) hret, hb', hag'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p) (hft4 : off + 4 ≤ fetchTextBytes p)
    (hw : lWord p fk off = 0x00d8b023#32) (hnrvc_h : isRVC (lHalf p fk off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha17 : s.reg 17#5 = addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
    (hfit : Fits (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8)
    (hal : (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) % 8 = 0)
    (hwin : RAMWindow (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00d8b023#32 := by rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 hft4
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
    rw [h0, BitVec.add_zero, ha17]
  have hal_a : (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 13#5 17#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00d8b023#32 hread4 hnrvc iSd (dec_sd m hboard) hret, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (retOff p + 2))
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_ret2 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported iRet).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag'⟩

/-! ## Return Tail Execution (`c.li a0, 0` → `c.jr ra`) -/

private theorem ret_tail_exec {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (mMid : SailMachine) (sMid : CPU) (e : Env)
    (hb : ScalarBoard mMid) (hv : StateAgrees canRead mMid sMid)
    (hpl : CodePlaced p fk e.base sMid.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : sMid.pc = e.base + BitVec.ofNat 64 (retOff p))
    (hsp : sMid.reg 2#5 = e.cpu.reg 2#5)
    (h1 : sMid.reg 1#5 = e.cpu.reg 1#5)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hpr : ∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu evs,
      SailWalk canRead mMid sMid fSail fCpu evs ∧
      evs.length = 2 ∧
      fCpu.reg 10#5 = 0#64 ∧
      fCpu.mem = sMid.mem ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] := by
  have halign : retOff p % 4 = 0 → retOff p + 4 ≤ fetchTextBytes p := by
    cases p <;> intro h <;> simp [retOff, fetchTextBytes] at h ⊢
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_cli p fk mMid sMid e.base hb hv hpl him (retOff p)
    (by cases p <;> decide) halign 0#6 10#5 0x4501#16 (lh_ret0 p fk) (by decide) (dec_cli_0 mMid hb) hpc
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep sMid (iCli 0#6 10#5) := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (retOff p + 2) := by
    rw [hs1_def, cpuStep_iCli, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = sMid.mem := by rw [hs1_def, cpuStep_iCli, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced p fk e.base s1.mem := by rw [hs1_mem]; exact hpl
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_1]; exact hra_even
  obtain ⟨m2, hs1, _hb2, hv2⟩ := step_ret p fk m1 s1 e.base hb1 hv1 hs1_pl him hs1_pc hs1_ra_even
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iRet := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  let ev0 : Event := ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid (iCli 0#6 10#5), none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iRet, none⟩
  have hwalk : SailWalk canRead mMid sMid m2 s2 [ev0, ev1] :=
    .step rfl hs0 hs1_def hv1 (.last rfl hs1 hs2_def hv2)
  have hev0 : ev0 = ⟨sMid.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt, hsp]
  have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
  have h10_2 : s2.reg 10#5 = 0#64 := by
    rw [hs2_def, cpuStep_iRet]; change s1.reg 10#5 = 0#64
    rw [hs1_def, cpuStep_iCli]; exact cpuPut_reg_eq _ (by decide) _
  have hmem_2 : s2.mem = sMid.mem := by rw [hs2_def, cpuStep_iRet]; exact hs1_mem
  have hret_2 : Returned e ⟨m2, s2⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hs2_def, cpuStep_iRet]; change s1.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hs1_1]; exact mask1_eq_of_even _ hra_even
    · intro r hr
      have ⟨h0, _, hne10, _, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iRet]; change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs1_def, cpuStep_iCli, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]
      exact hpr r hr
  refine ⟨m2, s2, [ev0, ev1], hwalk, rfl, h10_2, hmem_2, hret_2, ?_, ?_, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hev0, BitVec.sub_self]; rfl
    · rw [hev1, BitVec.sub_self]; rfl
  · simp [dataBytes, hev0, hev1]
  · simp [dataBytes, hev0, hev1]
  · simp [calls, hev0, hev1]

/-! ## Shared Merge & Return Segment (7 steps at `mergeOff`) -/

private theorem merge_and_ret_exec (e : Env) (mRef : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hPl0 : CodePlaced a.preset a.fork e.base e.cpu.mem)
    (hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ p, spec.writable mRef a p → ¬Contract.image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hSal : a.state % 8 = 0) (hCntPos : 0 < validatorsCount mRef a)
    (hSlotWin : RAMWindow (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8)
    (m0 : SailMachine) (s0 : CPU) (newVal : Nat) (hNoOv : newVal < 2 ^ 64)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (mergeOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (h10_0 : s0.reg 10#5 = addr a.state)
    (h13_0 : s0.reg 13#5 = BitVec.ofNat 64 newVal)
    (h14_0 : s0.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a))
    (hpr0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu mEvs,
      SailWalk e.canRead m0 s0 fSail fCpu mEvs ∧
      mEvs.length = 7 ∧
      fCpu.reg 10#5 = 0#64 ∧
      fCpu.mem = store64Mem s0.mem (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (newVal % validatorsCount mRef a)) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (∀ ev ∈ mEvs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      dataBytes e false mEvs = [] ∧
      dataBytes e true mEvs =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e mEvs = [] := by
  have hpl0 : CodePlaced a.preset a.fork e.base s0.mem := by rw [hmem0]; exact hPl0
  have hvc_lt : validatorsCount mRef a < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt mRef _
  have h14_nz : s0.reg 14#5 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [h14_0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc_lt] at this; change validatorsCount mRef a = 0 at this; omega
  -- Step 0: remu a3, a3, a4 at mergeOff
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_remu a.preset a.fork m0 s0 e.base hb0 hv0 hpl0 hIm0 hpc0 h14_nz
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 iRemu := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iRemu, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced a.preset a.fork e.base s1.mem := by rw [hs1_mem]; exact hpl0
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra0]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp0]
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10_0]
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
    rw [hs1_def, cpuStep_iRemu, cpuPut_reg_eq _ (by decide), h13_0, h14_0,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc_lt]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iRemu, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hpr0 r hr
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (mergeOff a.preset + 4) := by
    rw [hs1_def, cpuStep_iRemu, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSlotFit := fits_next_idx a hSFit
  have hSlotAl : (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) % 8 = 0 := by
    cases a.preset <;> cases a.fork <;> simp [nextWithdrawalValidatorIndexOffset] <;> omega
  let evM0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iRemu, none⟩
  have hevM0 : evM0 = ⟨s0.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM0, dataAccessesAt, hsp0]
  cases hPre : a.preset
  · -- Mainnet merge: +4 lui 0x29c, +8 addi 0x270/0x280, +12 c.add a7 a0, +14 sd, +18 retOff (2 steps)
    have hs1_pcM : s1.pc = e.base + BitVec.ofNat 64 (mergeOff .mainnet + 4) := by rw [← hPre, hs1_pc]
    have hpl1M : CodePlaced .mainnet a.fork e.base s1.mem := hPre ▸ hs1_pl
    have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hPre ▸ hIm0
    obtain ⟨m2, hs1, hb2, hv2⟩ :=
      step_lui .mainnet a.fork m1 s1 e.base hb1 hv1 hpl1M hImM (mergeOff .mainnet + 4) (by decide) (by decide)
        0x0029c#20 17#5 0x0029c8b7#32 (lw_mgM4 a.fork) (by cases a.fork <;> decide) (dec_lui_29c m1 hb1) hs1_pcM
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iLui 0x0029c#20 17#5) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (mergeOff .mainnet + 8) := by
      rw [hs2_def, cpuStep_iLui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pcM, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iLui, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .mainnet a.fork e.base s2.mem := by rw [hs2_mem]; exact hPre ▸ hpl0
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
      rw [hs2_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_13]
    have hs2_17 : s2.reg 17#5 = 0x29c000#64 := by
      rw [hs2_def, cpuStep_iLui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iLui, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    let immAddi : BitVec 12 := match a.fork with | .gloas => 0x280#12 | _ => 0x270#12
    let wAddi : BitVec 32 := match a.fork with | .gloas => 0x28088893#32 | _ => 0x27088893#32
    have hdec_addi : (ext_decode wAddi).run m2 = .ok (iAddi immAddi 17#5 17#5) m2 := by
      dsimp only [wAddi, immAddi]; cases a.fork <;> first | exact dec_addi_270 m2 hb2 | exact dec_addi_280 m2 hb2
    obtain ⟨m3, hs2, hb3, hv3⟩ :=
      step_addi .mainnet a.fork m2 s2 e.base hb2 hv2 hs2_pl hImM (mergeOff .mainnet + 8) (by decide) (by decide)
        immAddi 17#5 17#5 wAddi (lw_mgM8 a.fork) (by cases a.fork <;> decide)
        hdec_addi hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 (iAddi immAddi 17#5 17#5) := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (mergeOff .mainnet + 12) := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .mainnet a.fork e.base s3.mem := by rw [hs3_mem]; exact hPre ▸ hpl0
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_13]
    have hs3_17 : s3.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs2_17, hPre]
      dsimp only [immAddi]; cases a.fork <;> decide
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    obtain ⟨m4, hs3, hb4, hv4⟩ :=
      step_cadd .mainnet a.fork m3 s3 e.base hb3 hv3 hs3_pl hImM (mergeOff .mainnet + 12) (by decide) (fun _ => by decide)
        17#5 10#5 0x98aa#16 (lh_mgMc a.fork) (by decide) (dec_cadd_a7_a0 m3 hb3) hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (mergeOff .mainnet + 14) := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .mainnet a.fork e.base s4.mem := by rw [hs4_mem]; exact hPre ▸ hpl0
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_13]
    have hs4_17 : s4.reg 17#5 = addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_10, BitVec.add_comm]
      exact addr_add_nat a.state _ (by unfold Fits at hSlotFit; omega)
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr
    obtain ⟨m5, hs4, hb5, hv5⟩ :=
      step_sd .mainnet a.fork m4 s4 e.base a hb4 hv4 hs4_pl hImM (mergeOff .mainnet + 14) (by decide) (by decide)
        (lw_mgMe a.fork) (by cases a.fork <;> decide) hs4_pc hs4_17 hSlotFit hSlotAl hSlotWin
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iSd := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (retOff .mainnet) := by
      rw [hs5_def, cpuStep_iSd]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = store64Mem s0.mem (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (newVal % validatorsCount mRef a)) := by
      rw [hs5_def, cpuStep_iSd]; simp only [hs4_17, hs4_13, hs4_mem]
    have hs5_pl : CodePlaced .mainnet a.fork e.base s5.mem := by
      refine ⟨(hPre ▸ hpl0).1, (hPre ▸ hpl0).2.1, fun i hi => ?_⟩
      rw [hs5_mem]
      have hImg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        unfold Contract.image; rw [hText, hPre]
        have hno := (hPre ▸ hpl0).1.noWrap
        have hfb : presetTextBytes .mainnet ≤ fetchTextBytes .mainnet := by decide
        have hi64 : i < 2 ^ 64 := by dsimp only [presetTextBytes] at hi; omega
        have hsum : e.base.toNat + i < 2 ^ 64 := by omega
        simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
        omega
      have hNotIn : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
          (e.base + BitVec.ofNat 64 i) := by
        intro hin; apply hApart _ _ hImg
        change Within a.state (beaconStateMinBytes a.preset a.fork) (e.base + BitVec.ofNat 64 i)
        unfold Within at hin ⊢; have := next_idx_offset_fits a.preset a.fork; omega
      rw [store64Mem_outside s0.mem _ _ hSlotFit _ hNotIn]
      exact (hPre ▸ hpl0).2.2 i hi
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuStep_iSd]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuStep_iSd]; exact hs4_2
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_def, cpuStep_iSd]; exact hs4_pr r hr
    obtain ⟨fSail, fCpu, retEvs, hRetWalk, hRetLen, hRet10, hRetMem, hRet, hRetSp, hRetRd, hRetWr, hRetCls⟩ :=
      ret_tail_exec .mainnet a.fork m5 s5 e hb5 hv5 hs5_pl hImM hs5_pc hs5_2 hs5_1 hra_even hs5_pr
    let evM1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLui 0x0029c#20 17#5), none⟩
    let evM2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iAddi immAddi 17#5 17#5), none⟩
    let evM3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iCadd 17#5 10#5), none⟩
    let evM4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iSd, none⟩
    have hevM1 : evM1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM1, dataAccessesAt, hs1_2]
    have hevM2 : evM2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM2, dataAccessesAt, hs2_2]
    have hevM3 : evM3 = ⟨s3.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM3, dataAccessesAt, hs3_2]
    have hevM4 : evM4 = ⟨s4.pc, e.cpu.reg 2#5,
        [⟨true, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [evM4, dataAccessesAt, hs4_17, hs4_2]
    obtain ⟨mEvs, hmEvs⟩ : ∃ mEvs, mEvs = [evM0, evM1, evM2, evM3, evM4] ++ retEvs := ⟨_, rfl⟩
    have hWalk : SailWalk e.canRead m0 s0 fSail fCpu mEvs := by
      rw [hmEvs]
      exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
        (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4 (.step rfl hs4 hs5_def hv5 hRetWalk))))
    refine ⟨fSail, fCpu, mEvs, hWalk, ?_, hRet10, ?_, hRet, ?_, ?_, ?_, ?_⟩
    · rw [hmEvs, List.length_append, hRetLen]; rfl
    · rw [hRetMem, hs5_mem, hPre]
    · intro ev hev
      rw [hmEvs] at hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hevM0, BitVec.sub_self]; rfl
      · rw [hevM1, BitVec.sub_self]; rfl
      · rw [hevM2, BitVec.sub_self]; rfl
      · rw [hevM3, BitVec.sub_self]; rfl
      · rw [hevM4, BitVec.sub_self]; rfl
      · exact hRetSp ev hev
    · rw [hmEvs, dataBytes_append, hRetRd, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, hevM3, hevM4]
    · rw [hmEvs, dataBytes_append, hRetWr, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, hevM3, hevM4, hPre]; rfl
    · rw [hmEvs, calls_append, hRetCls, List.append_nil]
      simp [calls, hevM0, hevM1, hevM2, hevM3, hevM4]
  · -- Minimal merge: +4 c.lui 3, +6 addi 0x870/0x880, +10 c.add a7 a0, +12 sd, +16 retOff (2 steps)
    have hs1_pcN : s1.pc = e.base + BitVec.ofNat 64 (mergeOff .minimal + 4) := by rw [← hPre, hs1_pc]
    have hpl1N : CodePlaced .minimal a.fork e.base s1.mem := hPre ▸ hs1_pl
    have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hPre ▸ hIm0
    obtain ⟨m2, hs1, hb2, hv2⟩ :=
      step_clui .minimal a.fork m1 s1 e.base hb1 hv1 hpl1N hImN (mergeOff .minimal + 4) (by decide) (fun _ => by decide)
        3#6 17#5 0x688d#16 (lh_mgN4 a.fork) (by decide) (dec_clui_3 m1 hb1) hs1_pcN
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iClui 3#6 17#5) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (mergeOff .minimal + 6) := by
      rw [hs2_def, cpuStep_iClui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pcN, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iClui, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .minimal a.fork e.base s2.mem := by rw [hs2_mem]; exact hPre ▸ hpl0
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
      rw [hs2_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_13]
    have hs2_17 : s2.reg 17#5 = 0x3000#64 := by
      rw [hs2_def, cpuStep_iClui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iClui, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    let immAddi : BitVec 12 := match a.fork with | .gloas => 0x880#12 | _ => 0x870#12
    let wAddi : BitVec 32 := match a.fork with | .gloas => 0x88088893#32 | _ => 0x87088893#32
    have hdec_addi : (ext_decode wAddi).run m2 = .ok (iAddi immAddi 17#5 17#5) m2 := by
      dsimp only [wAddi, immAddi]; cases a.fork <;> first | exact dec_addi_870 m2 hb2 | exact dec_addi_880 m2 hb2
    obtain ⟨m3, hs2, hb3, hv3⟩ :=
      step_addi .minimal a.fork m2 s2 e.base hb2 hv2 hs2_pl hImN (mergeOff .minimal + 6) (by decide) (by decide)
        immAddi 17#5 17#5 wAddi (lw_mgN6 a.fork) (by cases a.fork <;> decide)
        hdec_addi hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 (iAddi immAddi 17#5 17#5) := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (mergeOff .minimal + 10) := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .minimal a.fork e.base s3.mem := by rw [hs3_mem]; exact hPre ▸ hpl0
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_13]
    have hs3_17 : s3.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs2_17, hPre]
      dsimp only [immAddi]; cases a.fork <;> decide
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    obtain ⟨m4, hs3, hb4, hv4⟩ :=
      step_cadd .minimal a.fork m3 s3 e.base hb3 hv3 hs3_pl hImN (mergeOff .minimal + 10) (by decide) (fun _ => by decide)
        17#5 10#5 0x98aa#16 (lh_mgNa a.fork) (by decide) (dec_cadd_a7_a0 m3 hb3) hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (mergeOff .minimal + 12) := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .minimal a.fork e.base s4.mem := by rw [hs4_mem]; exact hPre ▸ hpl0
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (newVal % validatorsCount mRef a) := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_13]
    have hs4_17 : s4.reg 17#5 = addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_10, BitVec.add_comm]
      exact addr_add_nat a.state _ (by unfold Fits at hSlotFit; omega)
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr
    obtain ⟨m5, hs4, hb5, hv5⟩ :=
      step_sd .minimal a.fork m4 s4 e.base a hb4 hv4 hs4_pl hImN (mergeOff .minimal + 12) (by decide) (by decide)
        (lw_mgNc a.fork) (by cases a.fork <;> decide) hs4_pc hs4_17 hSlotFit hSlotAl hSlotWin
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iSd := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (retOff .minimal) := by
      rw [hs5_def, cpuStep_iSd]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = store64Mem s0.mem (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (newVal % validatorsCount mRef a)) := by
      rw [hs5_def, cpuStep_iSd]; simp only [hs4_17, hs4_13, hs4_mem]
    have hs5_pl : CodePlaced .minimal a.fork e.base s5.mem := by
      refine ⟨(hPre ▸ hpl0).1, (hPre ▸ hpl0).2.1, fun i hi => ?_⟩
      rw [hs5_mem]
      have hImg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        unfold Contract.image; rw [hText, hPre]
        have hno := (hPre ▸ hpl0).1.noWrap
        have hfb : presetTextBytes .minimal ≤ fetchTextBytes .minimal := by decide
        have hi64 : i < 2 ^ 64 := by dsimp only [presetTextBytes] at hi; omega
        have hsum : e.base.toNat + i < 2 ^ 64 := by omega
        simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
        omega
      have hNotIn : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
          (e.base + BitVec.ofNat 64 i) := by
        intro hin; apply hApart _ _ hImg
        change Within a.state (beaconStateMinBytes a.preset a.fork) (e.base + BitVec.ofNat 64 i)
        unfold Within at hin ⊢; have := next_idx_offset_fits a.preset a.fork; omega
      rw [store64Mem_outside s0.mem _ _ hSlotFit _ hNotIn]
      exact (hPre ▸ hpl0).2.2 i hi
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuStep_iSd]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuStep_iSd]; exact hs4_2
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_def, cpuStep_iSd]; exact hs4_pr r hr
    obtain ⟨fSail, fCpu, retEvs, hRetWalk, hRetLen, hRet10, hRetMem, hRet, hRetSp, hRetRd, hRetWr, hRetCls⟩ :=
      ret_tail_exec .minimal a.fork m5 s5 e hb5 hv5 hs5_pl hImN hs5_pc hs5_2 hs5_1 hra_even hs5_pr
    let evM1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iClui 3#6 17#5), none⟩
    let evM2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iAddi immAddi 17#5 17#5), none⟩
    let evM3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iCadd 17#5 10#5), none⟩
    let evM4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iSd, none⟩
    have hevM1 : evM1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM1, dataAccessesAt, hs1_2]
    have hevM2 : evM2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM2, dataAccessesAt, hs2_2]
    have hevM3 : evM3 = ⟨s3.pc, e.cpu.reg 2#5, [], none⟩ := by simp [evM3, dataAccessesAt, hs3_2]
    have hevM4 : evM4 = ⟨s4.pc, e.cpu.reg 2#5,
        [⟨true, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [evM4, dataAccessesAt, hs4_17, hs4_2]
    obtain ⟨mEvs, hmEvs⟩ : ∃ mEvs, mEvs = [evM0, evM1, evM2, evM3, evM4] ++ retEvs := ⟨_, rfl⟩
    have hWalk : SailWalk e.canRead m0 s0 fSail fCpu mEvs := by
      rw [hmEvs]
      exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
        (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4 (.step rfl hs4 hs5_def hv5 hRetWalk))))
    refine ⟨fSail, fCpu, mEvs, hWalk, ?_, hRet10, ?_, hRet, ?_, ?_, ?_, ?_⟩
    · rw [hmEvs, List.length_append, hRetLen]; rfl
    · rw [hRetMem, hs5_mem, hPre]
    · intro ev hev
      rw [hmEvs] at hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hevM0, BitVec.sub_self]; rfl
      · rw [hevM1, BitVec.sub_self]; rfl
      · rw [hevM2, BitVec.sub_self]; rfl
      · rw [hevM3, BitVec.sub_self]; rfl
      · rw [hevM4, BitVec.sub_self]; rfl
      · exact hRetSp ev hev
    · rw [hmEvs, dataBytes_append, hRetRd, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, hevM3, hevM4]
    · rw [hmEvs, dataBytes_append, hRetWr, List.append_nil]
      simp [dataBytes, hevM0, hevM1, hevM2, hevM3, hevM4, hPre]; rfl
    · rw [hmEvs, calls_append, hRetCls, List.append_nil]
      simp [calls, hevM0, hevM1, hevM2, hevM3, hevM4]

/-! ## Branch 1: Full Payload (`fullOff` → 7 steps → `mergeOff`, total tail 14 steps) -/

private theorem full_branch_exec (e : Env) (mRef : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hPl0 : CodePlaced a.preset a.fork e.base e.cpu.mem)
    (hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ p, spec.writable mRef a p → ¬Contract.image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hSal : a.state % 8 = 0) (hCntPos : 0 < validatorsCount mRef a)
    (hWFit : Fits a.withdrawals (withdrawalsBytes mRef a.withdrawals)) (hWal : a.withdrawals % 8 = 0)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hReadPerm : ∀ p, spec.readable mRef a p → e.canRead p 1 = true)
    (hSlotWin : RAMWindow (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8)
    (hFull : listCount mRef a.withdrawals = maxWithdrawalsPerPayload a.preset)
    (hNoOv : lastValidatorIndex mRef a + 1 < 2 ^ 64)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (fullOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem) (hCpuMem : e.cpu.mem = mRef)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (h10_0 : s0.reg 10#5 = addr a.state) (h11_0 : s0.reg 11#5 = addr a.withdrawals)
    (h12_0 : s0.reg 12#5 = BitVec.ofNat 64 (listCount mRef a.withdrawals))
    (h14_0 : s0.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a))
    (hpr0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu tEvs,
      SailWalk e.canRead m0 s0 fSail fCpu tEvs ∧
      tEvs.length = 14 ∧
      fCpu.reg 10#5 = 0#64 ∧
      fCpu.mem = store64Mem mRef (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 ((lastValidatorIndex mRef a + 1) % validatorsCount mRef a)) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (∀ ev ∈ tEvs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      dataBytes e false tEvs =
        ((List.range 8).map fun j =>
          addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      dataBytes e true tEvs =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e tEvs = [] := by
  have hpl0 : CodePlaced a.preset a.fork e.base s0.mem := by rw [hmem0]; exact hPl0
  have hPos : 0 < listCount mRef a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
  have hCntLt : listCount mRef a.withdrawals < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt mRef _
  -- Step 0: c.addi a2, -1
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_caddi a.preset a.fork m0 s0 e.base hb0 hv0 hpl0 hIm0
    (fullOff a.preset) (by cases a.preset <;> decide)
    (fun h => by cases a.preset <;> dsimp only [fullOff, fetchTextBytes] at h ⊢ <;> omega)
    0x3f#6 12#5 0x167d#16 (lh_full0 a.preset a.fork) (by decide) (dec_caddi_m1 m0 hb0) hpc0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 iCaddiM1 := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (fullOff a.preset + 2) := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iCaddiM1, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced a.preset a.fork e.base s1.mem := by rw [hs1_mem]; exact hpl0
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra0]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp0]
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10_0]
  have hs1_11 : s1.reg 11#5 = addr a.withdrawals := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h11_0]
  have hs1_12 : s1.reg 12#5 = BitVec.ofNat 64 (listCount mRef a.withdrawals - 1) := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_eq _ (by decide), h12_0,
      show (0x3f#6 : BitVec 6).signExtend 64 = BitVec.ofInt 64 (-1) from by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCntLt,
      show (BitVec.ofInt 64 (-1) : BitVec 64).toNat = 2 ^ 64 - 1 from by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : listCount mRef a.withdrawals - 1 < 2 ^ 64)]
    omega
  have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h14_0]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, hne12, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iCaddiM1, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]; exact hpr0 r hr
  -- Step 1: addi a3, zero, 48
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi a.preset a.fork m1 s1 e.base hb1 hv1 hs1_pl hIm0
    (fullOff a.preset + 2) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    48#12 0#5 13#5 0x03000693#32 (lw_full2 a.preset a.fork) (by cases a.preset <;> cases a.fork <;> decide)
    (dec_addi_48 m1 hb1) hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 48#12 0#5 13#5) := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (fullOff a.preset + 6) := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : CodePlaced a.preset a.fork e.base s2.mem := by rw [hs2_mem]; exact hpl0
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
  have hs2_10 : s2.reg 10#5 = addr a.state := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
  have hs2_11 : s2.reg 11#5 = addr a.withdrawals := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
  have hs2_12 : s2.reg 12#5 = BitVec.ofNat 64 (listCount mRef a.withdrawals - 1) := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
  have hs2_13 : s2.reg 13#5 = 48#64 := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide)]
    have h0 : s1.reg 0#5 = 0#64 := rfl
    rw [h0]; decide
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_14]
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs1_pr r hr
  -- Step 2: mul a3, a2, a3
  obtain ⟨m3, hs2, hb3, hv3⟩ := step_mul a.preset a.fork m2 s2 e.base hb2 hv2 hs2_pl hIm0
    (fullOff a.preset + 6) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (lw_full6 a.preset a.fork) (by cases a.preset <;> cases a.fork <;> decide) hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iMul := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (fullOff a.preset + 10) := by
    rw [hs3_def, cpuStep_iMul, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iMul, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_pl : CodePlaced a.preset a.fork e.base s3.mem := by rw [hs3_mem]; exact hpl0
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
  have hs3_10 : s3.reg 10#5 = addr a.state := by
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
  have hs3_11 : s3.reg 11#5 = addr a.withdrawals := by
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
  have hValFit := fits_last_validator_index a mRef hWFit hPos
  have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 ((listCount mRef a.withdrawals - 1) * withdrawalStride) := by
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_eq _ (by decide), hs2_12, hs2_13,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : listCount mRef a.withdrawals - 1 < 2 ^ 64),
      show (48#64 : BitVec 64).toNat = 48 from rfl]
    have hmul_lt : (listCount mRef a.withdrawals - 1) * 48 < 2 ^ 64 := by simp only [Fits, withdrawalStride] at hValFit; omega
    simp only [withdrawalStride, Nat.mod_eq_of_lt hmul_lt]
  have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_14]
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs3_def, cpuStep_iMul, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs2_pr r hr
  -- Step 3: c.add a3, a1
  obtain ⟨m4, hs3, hb4, hv4⟩ := step_cadd a.preset a.fork m3 s3 e.base hb3 hv3 hs3_pl hIm0
    (fullOff a.preset + 10) (by cases a.preset <;> decide)
    (fun h => by cases a.preset <;> dsimp only [fullOff, fetchTextBytes] at h ⊢ <;> omega)
    13#5 11#5 0x96ae#16 (lh_full10 a.preset a.fork) (by decide) (dec_cadd_a3_a1 m3 hb3) hs3_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iCadd 13#5 11#5) := ⟨_, rfl⟩
  rw [← hs4_def] at hv4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (fullOff a.preset + 12) := by
    rw [hs4_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_pl : CodePlaced a.preset a.fork e.base s4.mem := by rw [hs4_mem]; exact hpl0
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
  have hs4_10 : s4.reg 10#5 = addr a.state := by
    rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
  have hs4_13 : s4.reg 13#5 = addr (a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride) := by
    rw [hs4_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs3_13, hs3_11, BitVec.add_comm]
    exact addr_add_nat a.withdrawals ((listCount mRef a.withdrawals - 1) * withdrawalStride) (by simp only [Fits, withdrawalStride] at hValFit ⊢; omega)
  have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_14]
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs4_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs3_pr r hr
  -- Step 4: c.ld a3, 0x20(a3)
  have hValAl : (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) % 8 = 0 := by
    simp [withdrawalStride]; omega
  have hValCan : ∀ j < 8, e.canRead (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hReadPerm _ (Or.inr (within_last_validator_index a mRef hWFit hPos j hj))
  have hValWin : RAMWindow (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hValFit hValCan
  have hValSpan : canReadSpan e.canRead (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8)) 8 = true :=
    canReadSpan_of_all _ 8 hValCan
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_cld_val a.preset a.fork m4 s4 e.base mRef a hb4 hv4 hs4_pl hIm0
    (fullOff a.preset + 12) (by cases a.preset <;> decide)
    (fun h => by cases a.preset <;> dsimp only [fullOff, fetchTextBytes] at h ⊢ <;> omega)
    (lh_full12 a.preset a.fork) hs4_pc hs4_13 hValFit hValAl hValWin hValSpan
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iCldVal := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (fullOff a.preset + 14) := by
    rw [hs5_def, cpuStep_iCldVal, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = s0.mem := by rw [hs5_def, cpuStep_iCldVal, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_pl : CodePlaced a.preset a.fork e.base s5.mem := by rw [hs5_mem]; exact hpl0
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_def, cpuStep_iCldVal, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_def, cpuStep_iCldVal, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
  have hs5_10 : s5.reg 10#5 = addr a.state := by
    rw [hs5_def, cpuStep_iCldVal, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
  have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (lastValidatorIndex mRef a) := by
    rw [hs5_def, cpuStep_iCldVal, cpuPut_reg_eq _ (by decide), hs4_13, hs4_mem, hmem0, hCpuMem]
    have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
    rw [addr_add_nat _ 32 (by unfold Fits at hValFit; omega)]
    have hEq : a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride + 32 =
        a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8 := by omega
    rw [hEq]
    exact read64Mem_eq_ofNat_u64At mRef _ hValFit
  have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [hs5_def, cpuStep_iCldVal, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs5_def, cpuStep_iCldVal, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs4_pr r hr
  -- Step 5: c.addi a3, 1
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_caddi a.preset a.fork m5 s5 e.base hb5 hv5 hs5_pl hIm0
    (fullOff a.preset + 14) (by cases a.preset <;> decide)
    (fun h => by cases a.preset <;> dsimp only [fullOff, fetchTextBytes] at h ⊢ <;> omega)
    1#6 13#5 0x0685#16 (lh_full14 a.preset a.fork) (by decide) (dec_caddi_p1 m5 hb5) hs5_pc
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iCaddiP1 := ⟨_, rfl⟩
  rw [← hs6_def] at hv6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (fullOff a.preset + 16) := by
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_mem : s6.mem = s0.mem := by rw [hs6_def, cpuStep_iCaddiP1, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_pl : CodePlaced a.preset a.fork e.base s6.mem := by rw [hs6_mem]; exact hpl0
  have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
  have hs6_10 : s6.reg 10#5 = addr a.state := by
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
  have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (lastValidatorIndex mRef a + 1) := by
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_reg_eq _ (by decide), hs5_13,
      show (1#6 : BitVec 6).signExtend 64 = 1#64 from by decide]
    have hltL : lastValidatorIndex mRef a < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt mRef _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltL,
      show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOv]
  have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_14]
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs6_def, cpuStep_iCaddiP1, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs5_pr r hr
  -- Step 6: c.j -> mergeOff
  obtain ⟨m7, hs6, hb7, hv7⟩ := step_cj a.preset a.fork m6 s6 e.base hb6 hv6 hs6_pl hIm0 hs6_pc
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 (iCj a.preset) := ⟨_, rfl⟩
  rw [← hs7_def] at hv7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (mergeOff a.preset) := by
    rw [hs7_def, cpuStep_iCj, hs6_pc, BitVec.add_assoc]; dsimp only; congr 1; cases a.preset <;> decide
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def, cpuStep_iCj, hs6_mem, hmem0]
  have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_def, cpuStep_iCj]; exact hs6_1
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_def, cpuStep_iCj]; exact hs6_2
  have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7_def, cpuStep_iCj]; exact hs6_10
  have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (lastValidatorIndex mRef a + 1) := by rw [hs7_def, cpuStep_iCj]; exact hs6_13
  have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by rw [hs7_def, cpuStep_iCj]; exact hs6_14
  have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs7_def, cpuStep_iCj]; exact hs6_pr r hr
  obtain ⟨fSail, fCpu, mEvs, hMWalk, hMLen, hM10, hMMem, hMRet, hMSp, hMRd, hMWr, hMCls⟩ :=
    merge_and_ret_exec e mRef a hText hPl0 hIm0 hApart hSFit hSal hCntPos hSlotWin
      m7 s7 (lastValidatorIndex mRef a + 1) hNoOv hb7 hv7 hs7_pc hs7_mem hs7_2 hs7_1 hra_even
      hs7_10 hs7_13 hs7_14 hs7_pr
  let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iCaddiM1, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 48#12 0#5 13#5), none⟩
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iMul, none⟩
  let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iCadd 13#5 11#5), none⟩
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCldVal, none⟩
  let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iCaddiP1, none⟩
  let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (iCj a.preset), none⟩
  have hev0 : ev0 = ⟨s0.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt, hsp0]
  have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
  have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev2, dataAccessesAt, hs2_2]
  have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev3, dataAccessesAt, hs3_2]
  have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5,
      [⟨false, addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8), 8⟩], none⟩ := by
    have h32 : s4.reg 13#5 + 32#64 = addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride + 8) := by
      rw [hs4_13, addr_add_nat _ 32 (by simp only [Fits, withdrawalStride] at hValFit ⊢; omega)]
      exact congrArg addr (by simp only [withdrawalStride]; omega)
    simp [ev4, dataAccessesAt, h32, hs4_2]
  have hev5 : ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev5, dataAccessesAt, hs5_2]
  have hev6 : ev6 = ⟨s6.pc, e.cpu.reg 2#5, [], none⟩ := by
    cases a.preset <;> simp [ev6, dataAccessesAt, hs6_2]
  obtain ⟨tEvs, htEvs⟩ : ∃ tEvs, tEvs = [ev0, ev1, ev2, ev3, ev4, ev5, ev6] ++ mEvs := ⟨_, rfl⟩
  have hWalk : SailWalk e.canRead m0 s0 fSail fCpu tEvs := by
    rw [htEvs]
    exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
      (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
        (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 (.step rfl hs6 hs7_def hv7 hMWalk))))))
  refine ⟨fSail, fCpu, tEvs, hWalk, ?_, hM10, ?_, hMRet, ?_, ?_, ?_, ?_⟩
  · rw [htEvs, List.length_append, hMLen]; rfl
  · rw [hMMem, hs7_mem, hCpuMem]
  · intro ev hev
    rw [htEvs] at hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
    · rw [hev0, BitVec.sub_self]; rfl
    · rw [hev1, BitVec.sub_self]; rfl
    · rw [hev2, BitVec.sub_self]; rfl
    · rw [hev3, BitVec.sub_self]; rfl
    · rw [hev4, BitVec.sub_self]; rfl
    · rw [hev5, BitVec.sub_self]; rfl
    · rw [hev6, BitVec.sub_self]; rfl
    · exact hMSp ev hev
  · rw [htEvs, dataBytes_append, hMRd, List.append_nil]
    simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]; rfl
  · rw [htEvs, dataBytes_append, hMWr]
    have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5, ev6] = [] := by
      simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
    rw [hpfx, List.nil_append]
  · rw [htEvs, calls_append, hMCls, List.append_nil]
    simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]

/-! ## Branch 2: Partial / Sweep (`sweepOff` → 6 steps → `mergeOff`, total tail 13 steps) -/

private theorem sweep_branch_exec (e : Env) (mRef : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hPl0 : CodePlaced a.preset a.fork e.base e.cpu.mem)
    (hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ p, spec.writable mRef a p → ¬Contract.image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hSal : a.state % 8 = 0) (hCntPos : 0 < validatorsCount mRef a)
    (_hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hReadPerm : ∀ p, spec.readable mRef a p → e.canRead p 1 = true)
    (hSlotWin : RAMWindow (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8)
    (hNoOv : nextValidatorIndex mRef a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (sweepOff a.preset))
    (hmem0 : s0.mem = e.cpu.mem) (hCpuMem : e.cpu.mem = mRef)
    (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (h10_0 : s0.reg 10#5 = addr a.state)
    (h14_0 : s0.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a))
    (hpr0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu tEvs,
      SailWalk e.canRead m0 s0 fSail fCpu tEvs ∧
      tEvs.length = 13 ∧
      fCpu.reg 10#5 = 0#64 ∧
      fCpu.mem = store64Mem mRef (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 ((nextValidatorIndex mRef a + maxValidatorsPerWithdrawalsSweep a.preset) % validatorsCount mRef a)) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (∀ ev ∈ tEvs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      dataBytes e false tEvs =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      dataBytes e true tEvs =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e tEvs = [] := by
  have hpl0 : CodePlaced a.preset a.fork e.base s0.mem := by rw [hmem0]; exact hPl0
  have hSlotFit := fits_next_idx a hSFit
  have hSlotAl : (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) % 8 = 0 := by
    cases a.preset <;> cases a.fork <;> simp [nextWithdrawalValidatorIndexOffset] <;> omega
  have hSlotCan : ∀ j < 8, e.canRead (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hReadPerm _ (Or.inl (within_next_idx a hSFit j hj))
  have hSlotSpan : canReadSpan e.canRead (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8 = true :=
    canReadSpan_of_all _ 8 hSlotCan
  have hltN : nextValidatorIndex mRef a < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt mRef _
  cases hPre : a.preset
  · -- Mainnet sweep: 0x28 lui 0x29c, 0x2c addi 0x270/0x280, 0x30 c.add a7 a0, 0x32 ld a3, 0x36 c.lui a5 4, 0x38 c.add a3 a5 -> 0x3a
    have hpcM : s0.pc = e.base + BitVec.ofNat 64 0x28 := by rw [hpc0, hPre]; rfl
    have hplM : CodePlaced .mainnet a.fork e.base s0.mem := hPre ▸ hpl0
    have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hPre ▸ hIm0
    obtain ⟨m1, hs0, hb1, hv1⟩ := step_lui .mainnet a.fork m0 s0 e.base hb0 hv0 hplM hImM 0x28 (by decide) (by decide)
      0x0029c#20 17#5 0x0029c8b7#32 (lw_swM0 a.fork) (by cases a.fork <;> decide) (dec_lui_29c m0 hb0) hpcM
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 (iLui 0x0029c#20 17#5) := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2c := by
      rw [hs1_def, cpuStep_iLui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpcM, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iLui, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .mainnet a.fork e.base s1.mem := by rw [hs1_mem]; exact hplM
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra0]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp0]
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10_0]
    have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h14_0]
    have hs1_17 : s1.reg 17#5 = 0x29c000#64 := by rw [hs1_def, cpuStep_iLui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hpr0 r hr
    let immAddi : BitVec 12 := match a.fork with | .gloas => 0x280#12 | _ => 0x270#12
    let wAddi : BitVec 32 := match a.fork with | .gloas => 0x28088893#32 | _ => 0x27088893#32
    have hdec_addi : (ext_decode wAddi).run m1 = .ok (iAddi immAddi 17#5 17#5) m1 := by
      dsimp only [wAddi, immAddi]; cases a.fork <;> first | exact dec_addi_270 m1 hb1 | exact dec_addi_280 m1 hb1
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi .mainnet a.fork m1 s1 e.base hb1 hv1 hs1_pl hImM 0x2c (by decide) (by decide)
      immAddi 17#5 17#5 wAddi (lw_swM4 a.fork) (by cases a.fork <;> decide) hdec_addi hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi immAddi 17#5 17#5) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x30 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .mainnet a.fork e.base s2.mem := by rw [hs2_mem]; exact hplM
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_14]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17, hPre]; dsimp only [immAddi]; cases a.fork <;> decide
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_cadd .mainnet a.fork m2 s2 e.base hb2 hv2 hs2_pl hImM 0x30 (by decide) (fun _ => by decide)
      17#5 10#5 0x98aa#16 (lh_swM8 a.fork) (by decide) (dec_cadd_a7_a0 m2 hb2) hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x32 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .mainnet a.fork e.base s3.mem := by rw [hs3_mem]; exact hplM
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_14]
    have hs3_17 : s3.reg 17#5 = addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, BitVec.add_comm]
      exact addr_add_nat a.state _ (by unfold Fits at hSlotFit; omega)
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_ld_a7 .mainnet a.fork m3 s3 e.base
      (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) hb3 hv3 hs3_pl hImM
      0x32 (by decide) (by decide) 13#5 0x0008b683#32 (lw_swMa a.fork) (by cases a.fork <;> decide)
      (dec_ld_13 m3 hb3) hs3_pc hs3_17 hSlotFit hSlotAl hSlotWin hSlotSpan
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iLd 13#5) := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x36 := by
      rw [hs4_def, cpuStep_iLd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuStep_iLd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .mainnet a.fork e.base s4.mem := by rw [hs4_mem]; exact hplM
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (nextValidatorIndex mRef a) := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_mem, hmem0, hCpuMem]
      exact read64Mem_eq_ofNat_u64At mRef _ hSlotFit
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_14]
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs3_pr r hr
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_clui .mainnet a.fork m4 s4 e.base hb4 hv4 hs4_pl hImM
      0x36 (by decide) (fun _ => by decide) 4#6 15#5 0x6791#16 (lh_swMe a.fork) (by decide) (dec_clui_4 m4 hb4) hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 (iClui 4#6 15#5) := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x38 := by
      rw [hs5_def, cpuStep_iClui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_def, cpuStep_iClui, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .mainnet a.fork e.base s5.mem := by rw [hs5_mem]; exact hplM
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (nextValidatorIndex mRef a) := by
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
    have hs5_15 : s5.reg 15#5 = BitVec.ofNat 64 (maxValidatorsPerWithdrawalsSweep a.preset) := by
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_eq _ (by decide), hPre]; decide
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iClui, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs4_pr r hr
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_cadd .mainnet a.fork m5 s5 e.base hb5 hv5 hs5_pl hImM
      0x38 (by decide) (fun _ => by decide) 13#5 15#5 0x96be#16 (lh_swM10 a.fork) (by decide) (dec_cadd_a3_a5 m5 hb5) hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 (iCadd 13#5 15#5) := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (mergeOff a.preset) := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, hPre]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs5_mem, hmem0]
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
    have hs6_10 : s6.reg 10#5 = addr a.state := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (nextValidatorIndex mRef a + maxValidatorsPerWithdrawalsSweep a.preset) := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs5_13, hs5_15]
      have hsw_lt : maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64 := by cases a.preset <;> decide
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltN,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsw_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOv]
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_14]
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs5_pr r hr
    obtain ⟨fSail, fCpu, mEvs, hMWalk, hMLen, hM10, hMMem, hMRet, hMSp, hMRd, hMWr, hMCls⟩ :=
      merge_and_ret_exec e mRef a hText hPl0 hIm0 hApart hSFit hSal hCntPos hSlotWin
        m6 s6 (nextValidatorIndex mRef a + maxValidatorsPerWithdrawalsSweep a.preset) hNoOv hb6 hv6
        hs6_pc hs6_mem hs6_2 hs6_1 hra_even hs6_10 hs6_13 hs6_14 hs6_pr
    let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 (iLui 0x0029c#20 17#5), none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi immAddi 17#5 17#5), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCadd 17#5 10#5), none⟩
    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iLd 13#5), none⟩
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iClui 4#6 15#5), none⟩
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iCadd 13#5 15#5), none⟩
    have hev0 : ev0 = ⟨s0.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt, hsp0]
    have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
    have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev2, dataAccessesAt, hs2_2]
    have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [ev3, dataAccessesAt, hs3_17, hs3_2]
    have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev4, dataAccessesAt, hs4_2]
    have hev5 : ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev5, dataAccessesAt, hs5_2]
    obtain ⟨tEvs, htEvs⟩ : ∃ tEvs, tEvs = [ev0, ev1, ev2, ev3, ev4, ev5] ++ mEvs := ⟨_, rfl⟩
    have hWalk : SailWalk e.canRead m0 s0 fSail fCpu tEvs := by
      rw [htEvs]
      exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
        (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
          (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 hMWalk)))))
    refine ⟨fSail, fCpu, tEvs, hWalk, ?_, hM10, ?_, hMRet, ?_, ?_, ?_, ?_⟩
    · rw [htEvs, List.length_append, hMLen]; rfl
    · rw [hMMem, hs6_mem, hCpuMem, hPre]
    · intro ev hev
      rw [htEvs] at hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hev0, BitVec.sub_self]; rfl
      · rw [hev1, BitVec.sub_self]; rfl
      · rw [hev2, BitVec.sub_self]; rfl
      · rw [hev3, BitVec.sub_self]; rfl
      · rw [hev4, BitVec.sub_self]; rfl
      · rw [hev5, BitVec.sub_self]; rfl
      · exact hMSp ev hev
    · rw [htEvs, dataBytes_append, hMRd, List.append_nil]
      simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hPre]; rfl
    · rw [htEvs, dataBytes_append, hMWr]
      have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5] = [] := by
        simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5]
      rw [hpfx, List.nil_append, hPre]
    · rw [htEvs, calls_append, hMCls, List.append_nil]
      simp [calls, hev0, hev1, hev2, hev3, hev4, hev5]
  · -- Minimal sweep: 0x26 c.lui 3, 0x28 addi 0x870/0x880, 0x2c c.add a7 a0, 0x2e ld a3, 0x32 c.li a5 16, 0x34 c.add a3 a5 -> 0x36
    have hpcN : s0.pc = e.base + BitVec.ofNat 64 0x26 := by rw [hpc0, hPre]; rfl
    have hplN : CodePlaced .minimal a.fork e.base s0.mem := hPre ▸ hpl0
    have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hPre ▸ hIm0
    obtain ⟨m1, hs0, hb1, hv1⟩ := step_clui .minimal a.fork m0 s0 e.base hb0 hv0 hplN hImN
      0x26 (by decide) (fun _ => by decide) 3#6 17#5 0x688d#16 (lh_swN0 a.fork) (by decide) (dec_clui_3 m0 hb0) hpcN
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 (iClui 3#6 17#5) := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x28 := by
      rw [hs1_def, cpuStep_iClui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpcN, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iClui, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .minimal a.fork e.base s1.mem := by rw [hs1_mem]; exact hplN
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra0]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp0]
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10_0]
    have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h14_0]
    have hs1_17 : s1.reg 17#5 = 0x3000#64 := by rw [hs1_def, cpuStep_iClui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hpr0 r hr
    let immAddi : BitVec 12 := match a.fork with | .gloas => 0x880#12 | _ => 0x870#12
    let wAddi : BitVec 32 := match a.fork with | .gloas => 0x88088893#32 | _ => 0x87088893#32
    have hdec_addi : (ext_decode wAddi).run m1 = .ok (iAddi immAddi 17#5 17#5) m1 := by
      dsimp only [wAddi, immAddi]; cases a.fork <;> first | exact dec_addi_870 m1 hb1 | exact dec_addi_880 m1 hb1
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi .minimal a.fork m1 s1 e.base hb1 hv1 hs1_pl hImN 0x28 (by decide) (by decide)
      immAddi 17#5 17#5 wAddi (lw_swN2 a.fork) (by cases a.fork <;> decide) hdec_addi hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi immAddi 17#5 17#5) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x2c := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .minimal a.fork e.base s2.mem := by rw [hs2_mem]; exact hplN
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_14]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17, hPre]; dsimp only [immAddi]; cases a.fork <;> decide
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_cadd .minimal a.fork m2 s2 e.base hb2 hv2 hs2_pl hImN 0x2c (by decide) (fun _ => by decide)
      17#5 10#5 0x98aa#16 (lh_swN6 a.fork) (by decide) (dec_cadd_a7_a0 m2 hb2) hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x2e := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .minimal a.fork e.base s3.mem := by rw [hs3_mem]; exact hplN
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_14]
    have hs3_17 : s3.reg 17#5 = addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, BitVec.add_comm]
      exact addr_add_nat a.state _ (by unfold Fits at hSlotFit; omega)
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_ld_a7 .minimal a.fork m3 s3 e.base
      (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) hb3 hv3 hs3_pl hImN
      0x2e (by decide) (by decide) 13#5 0x0008b683#32 (lw_swN8 a.fork) (by cases a.fork <;> decide)
      (dec_ld_13 m3 hb3) hs3_pc hs3_17 hSlotFit hSlotAl hSlotWin hSlotSpan
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iLd 13#5) := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x32 := by
      rw [hs4_def, cpuStep_iLd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuStep_iLd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .minimal a.fork e.base s4.mem := by rw [hs4_mem]; exact hplN
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (nextValidatorIndex mRef a) := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_mem, hmem0, hCpuMem]
      exact read64Mem_eq_ofNat_u64At mRef _ hSlotFit
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_14]
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs3_pr r hr
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_cli .minimal a.fork m4 s4 e.base hb4 hv4 hs4_pl hImN
      0x32 (by decide) (fun _ => by decide) 16#6 15#5 0x47c1#16 (lh_swNc a.fork) (by decide) (dec_cli_16 m4 hb4) hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 (iCli 16#6 15#5) := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x34 := by
      rw [hs5_def, cpuStep_iCli, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_def, cpuStep_iCli, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .minimal a.fork e.base s5.mem := by rw [hs5_mem]; exact hplN
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (nextValidatorIndex mRef a) := by
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
    have hs5_15 : s5.reg 15#5 = BitVec.ofNat 64 (maxValidatorsPerWithdrawalsSweep a.preset) := by
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_eq _ (by decide), hPre]; decide
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iCli, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs4_pr r hr
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_cadd .minimal a.fork m5 s5 e.base hb5 hv5 hs5_pl hImN
      0x34 (by decide) (fun _ => by decide) 13#5 15#5 0x96be#16 (lh_swNe a.fork) (by decide) (dec_cadd_a3_a5 m5 hb5) hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 (iCadd 13#5 15#5) := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (mergeOff a.preset) := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, hPre]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs5_mem, hmem0]
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
    have hs6_10 : s6.reg 10#5 = addr a.state := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (nextValidatorIndex mRef a + maxValidatorsPerWithdrawalsSweep a.preset) := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs5_13, hs5_15]
      have hsw_lt : maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64 := by cases a.preset <;> decide
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltN,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsw_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOv]
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (validatorsCount mRef a) := by
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_14]
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs5_pr r hr
    obtain ⟨fSail, fCpu, mEvs, hMWalk, hMLen, hM10, hMMem, hMRet, hMSp, hMRd, hMWr, hMCls⟩ :=
      merge_and_ret_exec e mRef a hText hPl0 hIm0 hApart hSFit hSal hCntPos hSlotWin
        m6 s6 (nextValidatorIndex mRef a + maxValidatorsPerWithdrawalsSweep a.preset) hNoOv hb6 hv6
        hs6_pc hs6_mem hs6_2 hs6_1 hra_even hs6_10 hs6_13 hs6_14 hs6_pr
    let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 (iClui 3#6 17#5), none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi immAddi 17#5 17#5), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCadd 17#5 10#5), none⟩
    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iLd 13#5), none⟩
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iCli 16#6 15#5), none⟩
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iCadd 13#5 15#5), none⟩
    have hev0 : ev0 = ⟨s0.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt, hsp0]
    have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
    have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev2, dataAccessesAt, hs2_2]
    have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [ev3, dataAccessesAt, hs3_17, hs3_2]
    have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev4, dataAccessesAt, hs4_2]
    have hev5 : ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev5, dataAccessesAt, hs5_2]
    obtain ⟨tEvs, htEvs⟩ : ∃ tEvs, tEvs = [ev0, ev1, ev2, ev3, ev4, ev5] ++ mEvs := ⟨_, rfl⟩
    have hWalk : SailWalk e.canRead m0 s0 fSail fCpu tEvs := by
      rw [htEvs]
      exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
        (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
          (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 hMWalk)))))
    refine ⟨fSail, fCpu, tEvs, hWalk, ?_, hM10, ?_, hMRet, ?_, ?_, ?_, ?_⟩
    · rw [htEvs, List.length_append, hMLen]; rfl
    · rw [hMMem, hs6_mem, hCpuMem, hPre]
    · intro ev hev
      rw [htEvs] at hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hev0, BitVec.sub_self]; rfl
      · rw [hev1, BitVec.sub_self]; rfl
      · rw [hev2, BitVec.sub_self]; rfl
      · rw [hev3, BitVec.sub_self]; rfl
      · rw [hev4, BitVec.sub_self]; rfl
      · rw [hev5, BitVec.sub_self]; rfl
      · exact hMSp ev hev
    · rw [htEvs, dataBytes_append, hMRd, List.append_nil]
      simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hPre]; rfl
    · rw [htEvs, dataBytes_append, hMWr]
      have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5] = [] := by
        simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5]
      rw [hpfx, List.nil_append, hPre]
    · rw [htEvs, calls_append, hMCls, List.append_nil]
      simp [calls, hev0, hev1, hev2, hev3, hev4, hev5]

/-! ## Guarantees Summary & Full Evaluation (`head` 7 steps → `full`/`sweep`) -/

private theorem guarantees_of_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hCntPos : 0 < validatorsCount m a)
    (hWFit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hNoOvFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset → lastValidatorIndex m a + 1 < 2 ^ 64)
    (hNoOvSweep : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset →
      nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64)
    (fCpu : CPU) (allEvs : List Event)
    (hT10 : fCpu.reg 10#5 = 0#64)
    (hTMem : ∀ (newVal : Nat),
      newVal =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
          lastValidatorIndex m a + 1
        else
          nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
      fCpu.mem = store64Mem m (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (newVal % validatorsCount m a)))
    (hRds : (project e fCpu allEvs).reads =
        (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j)).filter (pubFilter e))
    (hWrs : (project e fCpu allEvs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e))
    (hCls : (project e fCpu allEvs).calls = [])
    (hStkLe : (project e fCpu allEvs).stack ≤ spec.stackBound .riscv64 m a)
    (hStp : (project e fCpu allEvs).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 21 else 20)) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu allEvs) := by
  have hSlotFit := fits_next_idx a hSFit
  refine
  { result := ?_
    writes := fun p hp => by
      change p ∈ (project e fCpu allEvs).writes at hp
      rw [hWrs] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (within_next_idx a hSFit j hj)
    reads := fun p hp => by
      change p ∈ (project e fCpu allEvs).reads at hp
      rw [hRds] at hp
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull), List.mem_filter, List.mem_append, List.mem_map,
          List.mem_range] at hp
        rcases hp.1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · exact Or.inl (Or.inl (within_validators_count a hSFit j hj))
        · exact Or.inl (Or.inr (within_count a m hWFit j hj))
        · have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
          exact Or.inl (Or.inr (within_last_validator_index a m hWFit hPos j hj))
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull), List.mem_filter, List.mem_append, List.mem_map,
          List.mem_range] at hp
        rcases hp.1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · exact Or.inl (Or.inl (within_validators_count a hSFit j hj))
        · exact Or.inl (Or.inr (within_count a m hWFit j hj))
        · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
    unchanged := fun p hnw _ _ => by
      change fCpu.mem p = m p
      have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 p := by
        intro hw; apply hnw
        show Within a.state (beaconStateMinBytes a.preset a.fork) p
        unfold Within at hw ⊢; have := next_idx_offset_fits a.preset a.fork; omega
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · rw [hTMem (lastValidatorIndex m a + 1) (by simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull)])]
        exact store64Mem_outside m _ _ hSlotFit p hnotW
      · rw [hTMem (nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset)
            (by simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull)])]
        exact store64Mem_outside m _ _ hSlotFit p hnotW
    rollback := fun hst _ => absurd (by simp [project, hT10] : (project e fCpu _).status = 0) hst
    noFailedEffects := fun _ => rfl
    calls := fun c hc => by rw [hCls] at hc; simp at hc
    stack := hStkLe
    steps := by
      change allEvs.length ≤ stepBound m a
      rw [show allEvs.length = (project e fCpu allEvs).steps from rfl, hStp]
      by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hFull)]; simp [stepBound]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hFull)]; simp [stepBound]
    effects := rfl }
  refine ⟨by simp [project, hT10]; rfl, ?_, ?_⟩
  · by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
    · have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
      have hNoOvPos := hNoOvFull hFull
      let newVal := lastValidatorIndex m a + 1
      refine ⟨newVal % validatorsCount m a,
        expectedNextWithdrawalValidatorIndex_full hCntPos hFull hNoOvPos,
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvPos, ?_⟩
      change u64At fCpu.mem (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) =
        newVal % validatorsCount m a
      rw [hTMem newVal (by dsimp only [newVal]; simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull)]),
        u64At_store64Mem m _ _ hSlotFit]
      have hlt : newVal % validatorsCount m a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvPos
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · have hNoOvSw := hNoOvSweep hFull
      let newVal := nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset
      refine ⟨newVal % validatorsCount m a,
        expectedNextWithdrawalValidatorIndex_sweep hCntPos hFull hNoOvSw,
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvSw, ?_⟩
      change u64At fCpu.mem (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) =
        newVal % validatorsCount m a
      rw [hTMem newVal (by dsimp only [newVal]; simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull)]),
        u64At_store64Mem m _ _ hSlotFit]
      have hlt : newVal % validatorsCount m a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvSw
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · intro i _ hnot
    change fCpu.mem (addr (a.state + i)) = m (addr (a.state + i))
    have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 (addr (a.state + i)) := by
      intro hw; unfold Within at hw
      have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw; omega
    by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
    · rw [hTMem (lastValidatorIndex m a + 1) (by simp only [ite_eq_left_of_eq_true _ _ (eq_true hFull)])]
      exact store64Mem_outside m _ _ hSlotFit _ hnotW
    · rw [hTMem (nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset)
          (by simp only [ite_eq_right_of_eq_false _ _ (eq_false hFull)])]
      exact store64Mem_outside m _ _ hSlotFit _ hnotW

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset a.fork) :
    ∃ fSail fCpu evs,
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e fCpu evs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).effects = [] ∧
      (project e fCpu evs).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 21 else 20) := by
  rcases hent with ⟨_hForkSup, hSal, hSFit, hCntPos, hWal, _hWmax, hWFit, _hApart, hNoOvFull, hNoOvSweep⟩
  rcases hvMatch with ⟨v, _hv, hpv, hfkv, hText, hEntOff, hViewProp, hBoardProp, hPlacedProp, hImgProp, _hExecRun⟩
  have hfkEq : v.fork.getD .capella = a.fork := by rw [hfkv]; rfl
  rw [hpv] at hText hPlacedProp hImgProp
  rw [hfkEq] at hPlacedProp
  have hBoard0 : ScalarBoard e.sail := (hBoardProp ▸ hadm.board).1
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hadm.board).2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hadm.view
  have hPl0 : CodePlaced a.preset a.fork e.base e.cpu.mem := hPlacedProp ▸ hadm.placed
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hadm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEntOff]
  have hMem0 : e.cpu.mem = m := funext hadm.memory
  have hA0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, UpdateNextWithdrawalValidatorIndex.argsList, addr] using
      hadm.argRegs 0 (by simp [argsList, UpdateNextWithdrawalValidatorIndex.argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.withdrawals := by
    simpa [argsList, UpdateNextWithdrawalValidatorIndex.argsList, addr] using
      hadm.argRegs 1 (by simp [argsList, UpdateNextWithdrawalValidatorIndex.argsList])
  have hRaEven : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hVcntFit := fits_validators_count a hSFit
  have hVcntAl : (a.state + validatorsCountOffset a.preset) % 8 = 0 := by
    cases a.preset <;> simp [validatorsCountOffset] <;> omega
  have hVcntCan : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_validators_count a hSFit j hj))
  have hVcntWin : RAMWindow (addr (a.state + validatorsCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hVcntFit hVcntCan
  have hVcntSpan : canReadSpan e.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 hVcntCan
  have hCntFit := fits_count a m hWFit
  have hCntAl : (a.withdrawals + 16) % 8 = 0 := by omega
  have hCntCan : ∀ j < 8, e.canRead (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (within_count a m hWFit j hj))
  have hCntWin : RAMWindow (addr (a.withdrawals + 16)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hCntFit hCntCan
  have hCntSpan : canReadSpan e.canRead (addr (a.withdrawals + 16)) 8 = true :=
    canReadSpan_of_all _ 8 hCntCan
  have hSlotFit := fits_next_idx a hSFit
  have hSlotCan : ∀ j < 8, e.canRead (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_next_idx a hSFit j hj))
  have hSlotWin : RAMWindow (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hSlotFit hSlotCan
  have hCntLt : listCount m a.withdrawals < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.u64At_lt m _
  cases hPre : a.preset
  · -- Mainnet head (7 steps: 0x00..0x12)
    have hPlM : CodePlaced .mainnet a.fork e.base e.cpu.mem := hPre ▸ hPl0
    have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hPre ▸ hIm0
    obtain ⟨m1, hs0, hb1, hv1⟩ := step_lui .mainnet a.fork e.sail e.cpu e.base hBoard0 hView0 hPlM hImM
      0x00 (by decide) (by decide) 0x80#20 17#5 0x000808b7#32 (lw_m00 a.fork) (by cases a.fork <;> decide) (dec_lui_80 e.sail hBoard0) hPc0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu (iLui 0x80#20 17#5) := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
      rw [hs1_def, cpuStep_iLui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuStep_iLui, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .mainnet a.fork e.base s1.mem := by rw [hs1_mem]; exact hPlM
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0]
    have hs1_11 : s1.reg 11#5 = addr a.withdrawals := by rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA1]
    have hs1_17 : s1.reg 17#5 = 0x80000#64 := by rw [hs1_def, cpuStep_iLui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iLui, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi .mainnet a.fork m1 s1 e.base hb1 hv1 hs1_pl hImM
      0x04 (by decide) (by decide) 0x130#12 17#5 17#5 0x13088893#32 (lw_m04 a.fork) (by cases a.fork <;> decide) (dec_addi_130 m1 hb1) hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x130#12 17#5 17#5) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .mainnet a.fork e.base s2.mem := by rw [hs2_mem]; exact hPlM
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.withdrawals := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17, hPre]; decide
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_cadd .mainnet a.fork m2 s2 e.base hb2 hv2 hs2_pl hImM
      0x08 (by decide) (fun _ => by decide) 17#5 10#5 0x98aa#16 (lh_m08 a.fork) (by decide) (dec_cadd_a7_a0 m2 hb2) hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .mainnet a.fork e.base s3.mem := by rw [hs3_mem]; exact hPlM
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.withdrawals := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, BitVec.add_comm]
      exact addr_add_nat a.state (validatorsCountOffset a.preset) (by unfold Fits at hVcntFit; omega)
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_ld_a7 .mainnet a.fork m3 s3 e.base
      (a.state + validatorsCountOffset a.preset) hb3 hv3 hs3_pl hImM 0x0a (by decide) (by decide)
      14#5 0x0008b703#32 (lw_m0a a.fork) (by cases a.fork <;> decide) (dec_ld_14 m3 hb3) hs3_pc
      hs3_17 hVcntFit hVcntAl hVcntWin hVcntSpan
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iLd 14#5) := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs4_def, cpuStep_iLd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuStep_iLd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .mainnet a.fork e.base s4.mem := by rw [hs4_mem]; exact hPlM
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_11 : s4.reg 11#5 = addr a.withdrawals := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_mem, hMem0]
      exact read64Mem_eq_ofNat_u64At m _ hVcntFit
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs3_pr r hr
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_cld_cnt .mainnet a.fork m4 s4 e.base a hb4 hv4 hs4_pl hImM
      0x0e (by decide) (fun _ => by decide) (lh_m0e a.fork) hs4_pc hs4_11 hCntFit hCntAl hCntWin hCntSpan
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iCldCnt := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .mainnet a.fork e.base s5.mem := by rw [hs5_mem]; exact hPlM
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_11 : s5.reg 11#5 = addr a.withdrawals := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
    have hs5_12 : s5.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals) := by
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_eq _ (by decide), hs4_11,
        addr_add_nat a.withdrawals 16 (by unfold Fits at hCntFit; omega), hs4_mem, hMem0]
      exact read64Mem_eq_ofNat_u64At m _ hCntFit
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne12, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]; exact hs4_pr r hr
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_cli .mainnet a.fork m5 s5 e.base hb5 hv5 hs5_pl hImM
      0x10 (by decide) (fun _ => by decide) 16#6 15#5 0x47c1#16 (lh_m10 a.fork) (by decide) (dec_cli_16 m5 hb5) hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 (iCli 16#6 15#5) := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x12 := by
      rw [hs6_def, cpuStep_iCli, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuStep_iCli, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .mainnet a.fork e.base s6.mem := by rw [hs6_mem]; exact hPlM
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_11 : s6.reg 11#5 = addr a.withdrawals := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_11]
    have hs6_12 : s6.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals) := by
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_14]
    have hs6_15 : s6.reg 15#5 = BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset) := by
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_eq _ (by decide), hPre]; decide
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs5_pr r hr
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_bne .mainnet a.fork m6 s6 e.base hb6 hv6 hs6_pl hImM
      0x12 (by decide) (by decide) (lw_m12 a.fork) (by cases a.fork <;> decide) hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 iBne := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iLui 0x80#20 17#5), none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 0x130#12 17#5 17#5), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCadd 17#5 10#5), none⟩
    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iLd 14#5), none⟩
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCldCnt, none⟩
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iCli 16#6 15#5), none⟩
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iBne, none⟩
    have hev0 : ev0 = ⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt]
    have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
    have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev2, dataAccessesAt, hs2_2]
    have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
      simp [ev3, dataAccessesAt, hs3_17, hs3_2]
    have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.withdrawals + 16), 8⟩], none⟩ := by
      simp [ev4, dataAccessesAt, hs4_11, hs4_2, addr_add_nat a.withdrawals 16 (by unfold Fits at hCntFit; omega)]
    have hev5 : ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev5, dataAccessesAt, hs5_2]
    have hev6 : ev6 = ⟨s6.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev6, dataAccessesAt, hs6_2]
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def, cpuStep_iBne]; exact hs6_mem
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_def, cpuStep_iBne]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_def, cpuStep_iBne]; exact hs6_2
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7_def, cpuStep_iBne]; exact hs6_10
    have hs7_11 : s7.reg 11#5 = addr a.withdrawals := by rw [hs7_def, cpuStep_iBne]; exact hs6_11
    have hs7_12 : s7.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals) := by rw [hs7_def, cpuStep_iBne]; exact hs6_12
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by rw [hs7_def, cpuStep_iBne]; exact hs6_14
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7_def, cpuStep_iBne]; exact hs6_pr r hr
    by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
    · have hEq : s6.reg 12#5 = s6.reg 15#5 := by rw [hs6_12, hs6_15, hFull]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (fullOff a.preset) := by
        rw [hs7_def, cpuStep_iBne]; simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte]
        dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc, hPre]; rfl
      obtain ⟨fSail, fCpu, tEvs, hTWalk, hTLen, hT10, hTMem, hTRet, hTSp, hTRd, hTWr, hTCls⟩ :=
        full_branch_exec e m a hText hPl0 hIm0 hadm.dataApart hSFit hSal hCntPos hWFit hWal
          hRamAll hadm.readPerm hSlotWin hFull (hNoOvFull hFull)
          m7 s7 hb7 hv7 hs7_pc hs7_mem hMem0 hs7_2 hs7_1 hRaEven
          hs7_10 hs7_11 hs7_12 hs7_14 hs7_pr
      obtain ⟨allEvs, hallEvs⟩ : ∃ allEvs, allEvs = [ev0, ev1, ev2, ev3, ev4, ev5, ev6] ++ tEvs := ⟨_, rfl⟩
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        rw [hallEvs]
        exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
          (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
            (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 (.step rfl hs6 hs7_def hv7 hTWalk))))))
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
             (List.range 8).map fun j =>
               addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
                 BitVec.ofNat 64 j
            else
             (List.range 8).map fun j =>
               addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
                 BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false allEvs = _
        rw [hallEvs, dataBytes_append, hTRd]
        have hpfx : dataBytes e false [ev0, ev1, ev2, ev3, ev4, ev5, ev6] =
            (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]; rfl
        rw [hpfx, ← List.filter_append, ite_eq_left_of_eq_true _ _ (eq_true hFull)]
      have hWrs : (project e fCpu allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true allEvs = _
        rw [hallEvs, dataBytes_append, hTWr]
        have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5, ev6] = [] := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
        rw [hpfx, List.nil_append, hPre]
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e allEvs = _; rw [hallEvs, calls_append, hTCls, List.append_nil]
        simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
      have hStkLe : (project e fCpu allEvs).stack ≤ spec.stackBound .riscv64 m a := by
        change stackUse e allEvs ≤ 0
        apply stackUse_le_of_all
        intro ev hev
        change (e.cpu.reg 2#5 - ev.sp).toNat ≤ 0
        rw [hallEvs] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · rw [hev0]; simp [BitVec.sub_self]
        · rw [hev1]; simp [BitVec.sub_self]
        · rw [hev2]; simp [BitVec.sub_self]
        · rw [hev3]; simp [BitVec.sub_self]
        · rw [hev4]; simp [BitVec.sub_self]
        · rw [hev5]; simp [BitVec.sub_self]
        · rw [hev6]; simp [BitVec.sub_self]
        · exact Nat.le_of_eq (hTSp ev hev)
      have hStp : (project e fCpu allEvs).steps =
          (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 21 else 20) := by
        change allEvs.length = _
        rw [hallEvs, List.length_append, hTLen, ite_eq_left_of_eq_true _ _ (eq_true hFull)]
        rfl
      have hTMem' : ∀ (newVal : Nat),
          newVal = (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
            lastValidatorIndex m a + 1 else nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
          fCpu.mem = store64Mem m (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
            (BitVec.ofNat 64 (newVal % validatorsCount m a)) := by
        intro newVal hn
        rw [ite_eq_left_of_eq_true _ _ (eq_true hFull)] at hn
        rw [hn]; exact hTMem
      have hGuar := guarantees_of_summary e m a hadm hSFit hCntPos hWFit
        hNoOvFull hNoOvSweep fCpu allEvs hT10 hTMem' hRds hWrs hCls hStkLe hStp
      refine ⟨fSail, fCpu, allEvs, hWalk, hGuar, hTRet, ?_, ?_, hCls, rfl, ?_⟩
      · rw [← hPre]; exact hRds
      · rw [← hPre]; exact hWrs
      · rw [← hPre]; exact hStp
    · have hNe : s6.reg 12#5 ≠ s6.reg 15#5 := by
        intro h
        have hc := congrArg BitVec.toNat h
        rw [hs6_12, hs6_15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCntLt,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases a.preset <;> decide : maxWithdrawalsPerPayload a.preset < 2 ^ 64)] at hc
        exact hFull hc
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (sweepOff a.preset) := by
        rw [hs7_def, cpuStep_iBne, ite_eq_left_of_eq_true _ _ (eq_true hNe), hs6_pc, BitVec.add_assoc, hPre]
        congr 1
      obtain ⟨fSail, fCpu, tEvs, hTWalk, hTLen, hT10, hTMem, hTRet, hTSp, hTRd, hTWr, hTCls⟩ :=
        sweep_branch_exec e m a hText hPl0 hIm0 hadm.dataApart hSFit hSal hCntPos
          hRamAll hadm.readPerm hSlotWin (hNoOvSweep hFull)
          m7 s7 hb7 hv7 hs7_pc hs7_mem hMem0 hs7_2 hs7_1 hRaEven
          hs7_10 hs7_14 hs7_pr
      obtain ⟨allEvs, hallEvs⟩ : ∃ allEvs, allEvs = [ev0, ev1, ev2, ev3, ev4, ev5, ev6] ++ tEvs := ⟨_, rfl⟩
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        rw [hallEvs]
        exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
          (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
            (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 (.step rfl hs6 hs7_def hv7 hTWalk))))))
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
             (List.range 8).map fun j =>
               addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
                 BitVec.ofNat 64 j
            else
             (List.range 8).map fun j =>
               addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
                 BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false allEvs = _
        rw [hallEvs, dataBytes_append, hTRd]
        have hpfx : dataBytes e false [ev0, ev1, ev2, ev3, ev4, ev5, ev6] =
            (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]; rfl
        rw [hpfx, ← List.filter_append, ite_eq_right_of_eq_false _ _ (eq_false hFull)]
      have hWrs : (project e fCpu allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true allEvs = _
        rw [hallEvs, dataBytes_append, hTWr]
        have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5, ev6] = [] := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
        rw [hpfx, List.nil_append, hPre]
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e allEvs = _; rw [hallEvs, calls_append, hTCls, List.append_nil]
        simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
      have hStkLe : (project e fCpu allEvs).stack ≤ spec.stackBound .riscv64 m a := by
        change stackUse e allEvs ≤ 0
        apply stackUse_le_of_all
        intro ev hev
        change (e.cpu.reg 2#5 - ev.sp).toNat ≤ 0
        rw [hallEvs] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · rw [hev0]; simp [BitVec.sub_self]
        · rw [hev1]; simp [BitVec.sub_self]
        · rw [hev2]; simp [BitVec.sub_self]
        · rw [hev3]; simp [BitVec.sub_self]
        · rw [hev4]; simp [BitVec.sub_self]
        · rw [hev5]; simp [BitVec.sub_self]
        · rw [hev6]; simp [BitVec.sub_self]
        · exact Nat.le_of_eq (hTSp ev hev)
      have hStp : (project e fCpu allEvs).steps =
          (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 21 else 20) := by
        change allEvs.length = _
        rw [hallEvs, List.length_append, hTLen, ite_eq_right_of_eq_false _ _ (eq_false hFull)]
        rfl
      have hTMem' : ∀ (newVal : Nat),
          newVal = (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
            lastValidatorIndex m a + 1 else nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
          fCpu.mem = store64Mem m (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
            (BitVec.ofNat 64 (newVal % validatorsCount m a)) := by
        intro newVal hn
        rw [ite_eq_right_of_eq_false _ _ (eq_false hFull)] at hn
        rw [hn]; exact hTMem
      have hGuar := guarantees_of_summary e m a hadm hSFit hCntPos hWFit
        hNoOvFull hNoOvSweep fCpu allEvs hT10 hTMem' hRds hWrs hCls hStkLe hStp
      refine ⟨fSail, fCpu, allEvs, hWalk, hGuar, hTRet, ?_, ?_, hCls, rfl, ?_⟩
      · rw [← hPre]; exact hRds
      · rw [← hPre]; exact hWrs
      · rw [← hPre]; exact hStp
  · -- Minimal head (7 steps: 0x00..0x10)
    have hPlN : CodePlaced .minimal a.fork e.base e.cpu.mem := hPre ▸ hPl0
    have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hPre ▸ hIm0
    obtain ⟨m1, hs0, hb1, hv1⟩ := step_clui .minimal a.fork e.sail e.cpu e.base hBoard0 hView0 hPlN hImN
      0x00 (by decide) (fun _ => by decide) 1#6 17#5 0x6885#16 (lh_n00 a.fork) (by decide) (dec_clui_1 e.sail hBoard0) hPc0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu (iClui 1#6 17#5) := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by
      rw [hs1_def, cpuStep_iClui, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuStep_iClui, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .minimal a.fork e.base s1.mem := by rw [hs1_mem]; exact hPlN
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_10 : s1.reg 10#5 = addr a.state := by rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0]
    have hs1_11 : s1.reg 11#5 = addr a.withdrawals := by rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA1]
    have hs1_17 : s1.reg 17#5 = 0x1000#64 := by rw [hs1_def, cpuStep_iClui, cpuPut_reg_eq _ (by decide)]; rfl
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iClui, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi .minimal a.fork m1 s1 e.base hb1 hv1 hs1_pl hImN
      0x02 (by decide) (by decide) 0x130#12 17#5 17#5 0x13088893#32 (lw_n02 a.fork) (by cases a.fork <;> decide) (dec_addi_130 m1 hb1) hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x130#12 17#5 17#5) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .minimal a.fork e.base s2.mem := by rw [hs2_mem]; exact hPlN
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.withdrawals := by rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_17 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17, hPre]; decide
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_cadd .minimal a.fork m2 s2 e.base hb2 hv2 hs2_pl hImN
      0x06 (by decide) (fun _ => by decide) 17#5 10#5 0x98aa#16 (lh_n06 a.fork) (by decide) (dec_cadd_a7_a0 m2 hb2) hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 (iCadd 17#5 10#5) := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .minimal a.fork e.base s3.mem := by rw [hs3_mem]; exact hPlN
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.withdrawals := by rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, BitVec.add_comm]
      exact addr_add_nat a.state (validatorsCountOffset a.preset) (by unfold Fits at hVcntFit; omega)
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_ld_a7 .minimal a.fork m3 s3 e.base
      (a.state + validatorsCountOffset a.preset) hb3 hv3 hs3_pl hImN 0x08 (by decide) (by decide)
      14#5 0x0008b703#32 (lw_n08 a.fork) (by cases a.fork <;> decide) (dec_ld_14 m3 hb3) hs3_pc
      hs3_17 hVcntFit hVcntAl hVcntWin hVcntSpan
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 (iLd 14#5) := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs4_def, cpuStep_iLd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuStep_iLd, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .minimal a.fork e.base s4.mem := by rw [hs4_mem]; exact hPlN
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_10 : s4.reg 10#5 = addr a.state := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_11 : s4.reg 11#5 = addr a.withdrawals := by rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_eq _ (by decide), hs3_17, hs3_mem, hMem0]
      exact read64Mem_eq_ofNat_u64At m _ hVcntFit
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iLd, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs3_pr r hr
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_cld_cnt .minimal a.fork m4 s4 e.base a hb4 hv4 hs4_pl hImN
      0x0c (by decide) (fun _ => by decide) (lh_n0c a.fork) hs4_pc hs4_11 hCntFit hCntAl hCntWin hCntSpan
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iCldCnt := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .minimal a.fork e.base s5.mem := by rw [hs5_mem]; exact hPlN
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_11 : s5.reg 11#5 = addr a.withdrawals := by rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
    have hs5_12 : s5.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals) := by
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_eq _ (by decide), hs4_11,
        addr_add_nat a.withdrawals 16 (by unfold Fits at hCntFit; omega), hs4_mem, hMem0]
      exact read64Mem_eq_ofNat_u64At m _ hCntFit
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne12, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iCldCnt, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]; exact hs4_pr r hr
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_cli .minimal a.fork m5 s5 e.base hb5 hv5 hs5_pl hImN
      0x0e (by decide) (fun _ => by decide) 4#6 15#5 0x4791#16 (lh_n0e a.fork) (by decide) (dec_cli_4 m5 hb5) hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 (iCli 4#6 15#5) := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs6_def, cpuStep_iCli, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuStep_iCli, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .minimal a.fork e.base s6.mem := by rw [hs6_mem]; exact hPlN
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_11 : s6.reg 11#5 = addr a.withdrawals := by rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_11]
    have hs6_12 : s6.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals) := by
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_14]
    have hs6_15 : s6.reg 15#5 = BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset) := by
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_eq _ (by decide), hPre]; decide
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iCli, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs5_pr r hr
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_bne .minimal a.fork m6 s6 e.base hb6 hv6 hs6_pl hImN
      0x10 (by decide) (by decide) (lw_n10 a.fork) (by cases a.fork <;> decide) hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 iBne := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iClui 1#6 17#5), none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 0x130#12 17#5 17#5), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iCadd 17#5 10#5), none⟩
    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iLd 14#5), none⟩
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCldCnt, none⟩
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iCli 4#6 15#5), none⟩
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iBne, none⟩
    have hev0 : ev0 = ⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt]
    have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
    have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev2, dataAccessesAt, hs2_2]
    have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
      simp [ev3, dataAccessesAt, hs3_17, hs3_2]
    have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.withdrawals + 16), 8⟩], none⟩ := by
      simp [ev4, dataAccessesAt, hs4_11, hs4_2, addr_add_nat a.withdrawals 16 (by unfold Fits at hCntFit; omega)]
    have hev5 : ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev5, dataAccessesAt, hs5_2]
    have hev6 : ev6 = ⟨s6.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev6, dataAccessesAt, hs6_2]
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def, cpuStep_iBne]; exact hs6_mem
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_def, cpuStep_iBne]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_def, cpuStep_iBne]; exact hs6_2
    have hs7_10 : s7.reg 10#5 = addr a.state := by rw [hs7_def, cpuStep_iBne]; exact hs6_10
    have hs7_11 : s7.reg 11#5 = addr a.withdrawals := by rw [hs7_def, cpuStep_iBne]; exact hs6_11
    have hs7_12 : s7.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals) := by rw [hs7_def, cpuStep_iBne]; exact hs6_12
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (validatorsCount m a) := by rw [hs7_def, cpuStep_iBne]; exact hs6_14
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7_def, cpuStep_iBne]; exact hs6_pr r hr
    by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
    · have hEq : s6.reg 12#5 = s6.reg 15#5 := by rw [hs6_12, hs6_15, hFull]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (fullOff a.preset) := by
        rw [hs7_def, cpuStep_iBne]; simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte]
        dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc, hPre]; rfl
      obtain ⟨fSail, fCpu, tEvs, hTWalk, hTLen, hT10, hTMem, hTRet, hTSp, hTRd, hTWr, hTCls⟩ :=
        full_branch_exec e m a hText hPl0 hIm0 hadm.dataApart hSFit hSal hCntPos hWFit hWal
          hRamAll hadm.readPerm hSlotWin hFull (hNoOvFull hFull)
          m7 s7 hb7 hv7 hs7_pc hs7_mem hMem0 hs7_2 hs7_1 hRaEven
          hs7_10 hs7_11 hs7_12 hs7_14 hs7_pr
      obtain ⟨allEvs, hallEvs⟩ : ∃ allEvs, allEvs = [ev0, ev1, ev2, ev3, ev4, ev5, ev6] ++ tEvs := ⟨_, rfl⟩
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        rw [hallEvs]
        exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
          (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
            (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 (.step rfl hs6 hs7_def hv7 hTWalk))))))
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
             (List.range 8).map fun j =>
               addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
                 BitVec.ofNat 64 j
            else
             (List.range 8).map fun j =>
               addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
                 BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false allEvs = _
        rw [hallEvs, dataBytes_append, hTRd]
        have hpfx : dataBytes e false [ev0, ev1, ev2, ev3, ev4, ev5, ev6] =
            (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]; rfl
        rw [hpfx, ← List.filter_append, ite_eq_left_of_eq_true _ _ (eq_true hFull)]
      have hWrs : (project e fCpu allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true allEvs = _
        rw [hallEvs, dataBytes_append, hTWr]
        have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5, ev6] = [] := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
        rw [hpfx, List.nil_append, hPre]
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e allEvs = _; rw [hallEvs, calls_append, hTCls, List.append_nil]
        simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
      have hStkLe : (project e fCpu allEvs).stack ≤ spec.stackBound .riscv64 m a := by
        change stackUse e allEvs ≤ 0
        apply stackUse_le_of_all
        intro ev hev
        change (e.cpu.reg 2#5 - ev.sp).toNat ≤ 0
        rw [hallEvs] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · rw [hev0]; simp [BitVec.sub_self]
        · rw [hev1]; simp [BitVec.sub_self]
        · rw [hev2]; simp [BitVec.sub_self]
        · rw [hev3]; simp [BitVec.sub_self]
        · rw [hev4]; simp [BitVec.sub_self]
        · rw [hev5]; simp [BitVec.sub_self]
        · rw [hev6]; simp [BitVec.sub_self]
        · exact Nat.le_of_eq (hTSp ev hev)
      have hStp : (project e fCpu allEvs).steps =
          (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 21 else 20) := by
        change allEvs.length = _
        rw [hallEvs, List.length_append, hTLen, ite_eq_left_of_eq_true _ _ (eq_true hFull)]
        rfl
      have hTMem' : ∀ (newVal : Nat),
          newVal = (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
            lastValidatorIndex m a + 1 else nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
          fCpu.mem = store64Mem m (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
            (BitVec.ofNat 64 (newVal % validatorsCount m a)) := by
        intro newVal hn
        rw [ite_eq_left_of_eq_true _ _ (eq_true hFull)] at hn
        rw [hn]; exact hTMem
      have hGuar := guarantees_of_summary e m a hadm hSFit hCntPos hWFit
        hNoOvFull hNoOvSweep fCpu allEvs hT10 hTMem' hRds hWrs hCls hStkLe hStp
      refine ⟨fSail, fCpu, allEvs, hWalk, hGuar, hTRet, ?_, ?_, hCls, rfl, ?_⟩
      · rw [← hPre]; exact hRds
      · rw [← hPre]; exact hWrs
      · rw [← hPre]; exact hStp
    · have hNe : s6.reg 12#5 ≠ s6.reg 15#5 := by
        intro h
        have hc := congrArg BitVec.toNat h
        rw [hs6_12, hs6_15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCntLt,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases a.preset <;> decide : maxWithdrawalsPerPayload a.preset < 2 ^ 64)] at hc
        exact hFull hc
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (sweepOff a.preset) := by
        rw [hs7_def, cpuStep_iBne, ite_eq_left_of_eq_true _ _ (eq_true hNe), hs6_pc, BitVec.add_assoc, hPre]
        congr 1
      obtain ⟨fSail, fCpu, tEvs, hTWalk, hTLen, hT10, hTMem, hTRet, hTSp, hTRd, hTWr, hTCls⟩ :=
        sweep_branch_exec e m a hText hPl0 hIm0 hadm.dataApart hSFit hSal hCntPos
          hRamAll hadm.readPerm hSlotWin (hNoOvSweep hFull)
          m7 s7 hb7 hv7 hs7_pc hs7_mem hMem0 hs7_2 hs7_1 hRaEven
          hs7_10 hs7_14 hs7_pr
      obtain ⟨allEvs, hallEvs⟩ : ∃ allEvs, allEvs = [ev0, ev1, ev2, ev3, ev4, ev5, ev6] ++ tEvs := ⟨_, rfl⟩
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        rw [hallEvs]
        exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
          (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
            (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6 (.step rfl hs6 hs7_def hv7 hTWalk))))))
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
             (List.range 8).map fun j =>
               addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
                 BitVec.ofNat 64 j
            else
             (List.range 8).map fun j =>
               addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
                 BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false allEvs = _
        rw [hallEvs, dataBytes_append, hTRd]
        have hpfx : dataBytes e false [ev0, ev1, ev2, ev3, ev4, ev5, ev6] =
            (((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]; rfl
        rw [hpfx, ← List.filter_append, ite_eq_right_of_eq_false _ _ (eq_false hFull)]
      have hWrs : (project e fCpu allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true allEvs = _
        rw [hallEvs, dataBytes_append, hTWr]
        have hpfx : dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5, ev6] = [] := by
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
        rw [hpfx, List.nil_append, hPre]
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e allEvs = _; rw [hallEvs, calls_append, hTCls, List.append_nil]
        simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
      have hStkLe : (project e fCpu allEvs).stack ≤ spec.stackBound .riscv64 m a := by
        change stackUse e allEvs ≤ 0
        apply stackUse_le_of_all
        intro ev hev
        change (e.cpu.reg 2#5 - ev.sp).toNat ≤ 0
        rw [hallEvs] at hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · rw [hev0]; simp [BitVec.sub_self]
        · rw [hev1]; simp [BitVec.sub_self]
        · rw [hev2]; simp [BitVec.sub_self]
        · rw [hev3]; simp [BitVec.sub_self]
        · rw [hev4]; simp [BitVec.sub_self]
        · rw [hev5]; simp [BitVec.sub_self]
        · rw [hev6]; simp [BitVec.sub_self]
        · exact Nat.le_of_eq (hTSp ev hev)
      have hStp : (project e fCpu allEvs).steps =
          (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 21 else 20) := by
        change allEvs.length = _
        rw [hallEvs, List.length_append, hTLen, ite_eq_right_of_eq_false _ _ (eq_false hFull)]
        rfl
      have hTMem' : ∀ (newVal : Nat),
          newVal = (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
            lastValidatorIndex m a + 1 else nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset) →
          fCpu.mem = store64Mem m (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
            (BitVec.ofNat 64 (newVal % validatorsCount m a)) := by
        intro newVal hn
        rw [ite_eq_right_of_eq_false _ _ (eq_false hFull)] at hn
        rw [hn]; exact hTMem
      have hGuar := guarantees_of_summary e m a hadm hSFit hCntPos hWFit
        hNoOvFull hNoOvSweep fCpu allEvs hT10 hTMem' hRds hWrs hCls hStkLe hStp
      refine ⟨fSail, fCpu, allEvs, hWalk, hGuar, hTRet, ?_, ?_, hCls, rfl, ?_⟩
      · rw [← hPre]; exact hRds
      · rw [← hPre]; exact hWrs
      · rw [← hPre]; exact hStp

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _hr, _hw, _hc, _he, _hs⟩ :=
    eval_fn e m a hent hfix hadm hvm
  have hexec_eq : e.execRun = SailWalk e.canRead := by
    rcases hvm with ⟨v, _hv, _hp, _hfk, him⟩
    exact him.2.2.2.2.2.2
  refine ⟨⟨⟨fSail, fCpu⟩, Contract.project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hexec_eq]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj'⟩
    rw [hexec_eq] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj', ← hcpu]
    refine ⟨hguar, ?_⟩
    rcases f' with ⟨fSail', fCpu'⟩; dsimp at hcpu; subst hcpu; exact hret

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hvm1⟩ ⟨⟨hfix2, hadm2⟩, hvm2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hexec1 : e₁.execRun = SailWalk e₁.canRead := by
    rcases hvm1 with ⟨v, _hv, _hp, _hfk, him⟩; exact him.2.2.2.2.2.2
  have hexec2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hvm2 with ⟨v, _hv, _hp, _hfk, him⟩; exact him.2.2.2.2.2.2
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨f1S, f1C, evs1, hwalk1, _hg1, _hr1, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f2S, f2C, evs2, hwalk2, _hg2, _hr2, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hcntEq : listCount m₁ a.withdrawals = listCount m₂ a.withdrawals := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_count a m₁ hent1.2.2.2.2.2.2.1 j hj
    have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
      addr_add_nat _ j (by have := fits_count a m₁ hent1.2.2.2.2.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inr hw) (by dsimp [spec]; exact not_false)
  have hpfEq : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [← hcpu1, ← hcpu2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrds1, hrds2, hcntEq, hpfEq]
  · rw [hwrs1, hwrs2, hpfEq]
  · rw [hcls1, hcls2]
  · rw [heff1, heff2]
  · rw [hstp1, hstp2, hcntEq]

/-! ### Non-Vacuity Witness -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80010000#64
private def wRa : Addr := 0x80002000#64

private def wArgs : Args where
  preset := .minimal
  fork := .capella
  state := 0x80020000
  withdrawals := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74 then
    linkedByte .minimal .capella (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + validatorsCountOffset .minimal then
    1#8
  else 0#8

private def wRegFn : Reg → Addr
  | 1#5 => wRa
  | 2#5 => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.withdrawals
  | _ => 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (a : Addr) (n : Nat) : Bool :=
  (n == 1) && (
    (0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001000 + 76) ∨
    (wArgs.state ≤ a.toNat ∧ a.toNat < wArgs.state + beaconStateMinBytes .minimal .capella) ∨
    (wArgs.withdrawals ≤ a.toNat ∧ a.toNat < wArgs.withdrawals + 24))

private def wCanWrite (a : Addr) (n : Nat) : Bool :=
  (n == 1) && (wArgs.state ≤ a.toNat ∧ a.toNat < wArgs.state + beaconStateMinBytes .minimal .capella)

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte .minimal .capella n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte .minimal .capella (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte .minimal .capella n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte .minimal .capella n)
      else (insertCode m base n).get? k) = _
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
  ((insertZeros (insertZeros (insertCode ∅ 0x80001000 74)
    wArgs.state (beaconStateMinBytes .minimal .capella)) wArgs.withdrawals 24).insert
    (0x80001000 + 74) 0#8).insert (0x80001000 + 75) 0#8 |>.insert
    (wArgs.state + validatorsCountOffset .minimal) 1#8

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change ((((insertZeros (insertZeros (insertCode ∅ 0x80001000 74)
    wArgs.state (beaconStateMinBytes .minimal .capella)) wArgs.withdrawals 24).insert
    (0x80001000 + 74) 0#8).insert (0x80001000 + 75) 0#8).insert
    (wArgs.state + validatorsCountOffset .minimal) 1#8)[p.toNat]? = some (wRefMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rcases hp with ⟨_, hC | hS | hW⟩
  · have hnv : (wArgs.state + validatorsCountOffset .minimal == p.toNat) = false :=
      beq_false_of_ne (by simp [wArgs, validatorsCountOffset]; omega)
    simp only [hnv, Bool.false_eq_true, ↓reduceIte]
    rw [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_insert]
    by_cases h75 : p.toNat = 0x80001000 + 75
    · have hb75 : (0x80001000 + 75 == p.toNat) = true := by simp [h75]
      simp only [hb75, ↓reduceIte]
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by omega
      have hNV : p.toNat ≠ wArgs.state + validatorsCountOffset .minimal := by
        simp [wArgs, validatorsCountOffset]; omega
      dsimp only [wRefMem]; simp [hNR, hNV]
    · have hb75 : (0x80001000 + 75 == p.toNat) = false := beq_false_of_ne (Ne.symm h75)
      simp only [hb75, Bool.false_eq_true, ↓reduceIte]
      by_cases h74 : p.toNat = 0x80001000 + 74
      · have hb74 : (0x80001000 + 74 == p.toNat) = true := by simp [h74]
        simp only [hb74, ↓reduceIte]
        have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by omega
        have hNV : p.toNat ≠ wArgs.state + validatorsCountOffset .minimal := by
          simp [wArgs, validatorsCountOffset]; omega
        dsimp only [wRefMem]; simp [hNR, hNV]
      · have hb74 : (0x80001000 + 74 == p.toNat) = false := beq_false_of_ne (Ne.symm h74)
        simp only [hb74, Bool.false_eq_true, ↓reduceIte]
        change (insertZeros (insertZeros (insertCode ∅ 0x80001000 74)
          wArgs.state (beaconStateMinBytes .minimal .capella)) wArgs.withdrawals 24).get? p.toNat = _
        rw [insertZeros_get, insertZeros_get, insertCode_get]
        have hRange : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74 := by omega
        have hNS : ¬(wArgs.state ≤ p.toNat ∧ p.toNat < wArgs.state + beaconStateMinBytes .minimal .capella) := by
          simp [wArgs]; omega
        have hNW : ¬(wArgs.withdrawals ≤ p.toNat ∧ p.toNat < wArgs.withdrawals + 24) := by
          simp [wArgs]; omega
        simp only [hNW, hNS, hRange, and_self, ↓reduceIte]
        dsimp only [wRefMem]; simp [hRange]
  · by_cases hHitV : p.toNat = wArgs.state + validatorsCountOffset .minimal
    · have hbv : (wArgs.state + validatorsCountOffset .minimal == p.toNat) = true := by simp [hHitV]
      simp only [hbv, ↓reduceIte]
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by
        simp [wArgs, validatorsCountOffset] at hHitV; omega
      dsimp only [wRefMem]; rw [ite_eq_right_of_eq_false _ _ (eq_false hNR), ite_eq_left_of_eq_true _ _ (eq_true hHitV)]
    · have hbv : (wArgs.state + validatorsCountOffset .minimal == p.toNat) = false := beq_false_of_ne (Ne.symm hHitV)
      simp only [hbv, Bool.false_eq_true, ↓reduceIte]
      rw [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_insert]
      have hb75 : (0x80001000 + 75 == p.toNat) = false :=
        beq_false_of_ne (by simp [wArgs] at hS; omega)
      have hb74 : (0x80001000 + 74 == p.toNat) = false :=
        beq_false_of_ne (by simp [wArgs] at hS; omega)
      simp only [hb75, hb74, Bool.false_eq_true, ↓reduceIte]
      change (insertZeros (insertZeros (insertCode ∅ 0x80001000 74)
        wArgs.state (beaconStateMinBytes .minimal .capella)) wArgs.withdrawals 24).get? p.toNat = _
      rw [insertZeros_get, insertZeros_get]
      have hNW : ¬(wArgs.withdrawals ≤ p.toNat ∧ p.toNat < wArgs.withdrawals + 24) := by
        simp [wArgs, beaconStateMinBytes, nextWithdrawalValidatorIndexOffset] at hS ⊢; omega
      simp only [hNW, hS.1, hS.2, and_self, ↓reduceIte]
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by
        simp [wArgs] at hS; omega
      dsimp only [wRefMem]; simp [hNR, hHitV]
  · have hnv : (wArgs.state + validatorsCountOffset .minimal == p.toNat) = false :=
      beq_false_of_ne (by simp [wArgs, validatorsCountOffset] at hW ⊢; omega)
    simp only [hnv, Bool.false_eq_true, ↓reduceIte]
    rw [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_insert]
    have hb75 : (0x80001000 + 75 == p.toNat) = false := beq_false_of_ne (by simp [wArgs] at hW; omega)
    have hb74 : (0x80001000 + 74 == p.toNat) = false := beq_false_of_ne (by simp [wArgs] at hW; omega)
    simp only [hb75, hb74, Bool.false_eq_true, ↓reduceIte]
    change (insertZeros (insertZeros (insertCode ∅ 0x80001000 74)
      wArgs.state (beaconStateMinBytes .minimal .capella)) wArgs.withdrawals 24).get? p.toNat = _
    rw [insertZeros_get]
    simp only [hW.1, hW.2, and_self, ↓reduceIte]
    have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74) := by
      simp [wArgs] at hW; omega
    have hNV : p.toNat ≠ wArgs.state + validatorsCountOffset .minimal := by
      simp [wArgs, validatorsCountOffset] at hW ⊢; omega
    dsimp only [wRefMem]; simp [hNR, hNV]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := 74
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := CodePlaced .minimal .capella wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat 76 q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

private theorem wValidatorsCount_eq_one : validatorsCount wRefMem wArgs = 1 := by
  have hbyte0 : byteAt wRefMem (wArgs.state + validatorsCountOffset .minimal) = (1 : UInt8) := by
    have had : (addr (wArgs.state + validatorsCountOffset .minimal)).toNat = wArgs.state + validatorsCountOffset .minimal := by
      simp [addr, Lantern.Reference.addr, wArgs, validatorsCountOffset, BitVec.toNat_ofNat]
    have hb : wRefMem (addr (wArgs.state + validatorsCountOffset .minimal)) = 1#8 := by
      dsimp only [wRefMem]; rw [had]
      have hNR : ¬(0x80001000 ≤ wArgs.state + validatorsCountOffset .minimal ∧
          wArgs.state + validatorsCountOffset .minimal < 0x80001000 + 74) := by
        simp [wArgs, validatorsCountOffset]
      simp [hNR]
    change (⟨wRefMem (addr (wArgs.state + validatorsCountOffset .minimal))⟩ : UInt8) = 1
    rw [hb]; rfl
  have hzero : ∀ j, 1 ≤ j → j < 8 → byteAt wRefMem (wArgs.state + validatorsCountOffset .minimal + j) = (0 : UInt8) := by
    intro j hj1 hj2
    have had : (addr (wArgs.state + validatorsCountOffset .minimal + j)).toNat =
        wArgs.state + validatorsCountOffset .minimal + j := by
      simp [addr, Lantern.Reference.addr, wArgs, validatorsCountOffset, BitVec.toNat_ofNat]; omega
    have hb : wRefMem (addr (wArgs.state + validatorsCountOffset .minimal + j)) = 0#8 := by
      dsimp only [wRefMem]; rw [had]
      have hNR : ¬(0x80001000 ≤ wArgs.state + validatorsCountOffset .minimal + j ∧
          wArgs.state + validatorsCountOffset .minimal + j < 0x80001000 + 74) := by
        simp [wArgs, validatorsCountOffset]; omega
      simp [hNR]; omega
    change (⟨wRefMem (addr (wArgs.state + validatorsCountOffset .minimal + j))⟩ : UInt8) = 0
    rw [hb]; rfl
  have hread : ∀ n ≤ 7, ∀ off, 1 ≤ off →
      (∀ j < n, byteAt wRefMem (wArgs.state + validatorsCountOffset .minimal + off + j) = (0 : UInt8)) →
      readLE wRefMem (wArgs.state + validatorsCountOffset .minimal + off) n = 0 := by
    intro n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro hn off hoff hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (by omega) (fun j hj => by
        have h' := hsub (j + 1) (by omega)
        rwa [show wArgs.state + validatorsCountOffset .minimal + (off + 1) + j =
          wArgs.state + validatorsCountOffset .minimal + off + (j + 1) from by omega])
      simp only [readLE, h0]
      rw [show wArgs.state + validatorsCountOffset .minimal + off + 1 =
        wArgs.state + validatorsCountOffset .minimal + (off + 1) from by omega, hrest]
      rfl
  change u64At wRefMem (wArgs.state + validatorsCountOffset .minimal) = 1
  dsimp only [u64At]
  unfold readLE
  rw [hbyte0, hread 7 (Nat.le_refl 7) 1 (by omega) (fun j hj => by
    simpa [Nat.add_assoc] using hzero (1 + j) (by omega) (by omega))]
  rfl

private theorem wZeroU64At (a0 : Nat) (ha0 : 0x80001000 + 74 ≤ a0 ∧ a0 + 8 ≤ wArgs.state + validatorsCountOffset .minimal ∨
    wArgs.state + validatorsCountOffset .minimal + 1 ≤ a0 ∧ a0 + 8 < 2 ^ 64) :
    u64At wRefMem a0 = 0 := by
  have hzero : ∀ j < 8, byteAt wRefMem (a0 + j) = (0 : UInt8) := by
    intro j hj
    have had : (addr (a0 + j)).toNat = a0 + j := by
      simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      rcases ha0 with h | h
      · have := h.2; simp [wArgs, validatorsCountOffset] at *; omega
      · have := h.2; simp [wArgs, validatorsCountOffset] at *; omega
    have hb : wRefMem (addr (a0 + j)) = 0#8 := by
      dsimp only [wRefMem]; rw [had]
      have hNR : ¬(0x80001000 ≤ a0 + j ∧ a0 + j < 0x80001000 + 74) := by
        rcases ha0 with h | h
        · omega
        · simp [wArgs, validatorsCountOffset] at h; omega
      have hNV : a0 + j ≠ wArgs.state + validatorsCountOffset .minimal := by
        rcases ha0 with h | h <;> omega
      simp [hNR, hNV]
    change (⟨wRefMem (addr (a0 + j))⟩ : UInt8) = 0
    rw [hb]; rfl
  have hread : ∀ n ≤ 8, ∀ off, (∀ j < n, byteAt wRefMem (a0 + off + j) = (0 : UInt8)) →
      readLE wRefMem (a0 + off) n = 0 := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have h' := hsub (j + 1) (by omega)
        rwa [show a0 + (off + 1) + j = a0 + off + (j + 1) from by omega])
      simp only [readLE, h0]
      rw [show a0 + off + 1 = a0 + (off + 1) from by omega, hrest]
      rfl
  exact hread 8 (Nat.le_refl 8) 0 (by simpa using hzero)

private theorem wListCount_zero : listCount wRefMem wArgs.withdrawals = 0 :=
  wZeroU64At (wArgs.withdrawals + 16) (Or.inr (by simp [wArgs, validatorsCountOffset]))

private theorem wNextValIdx_zero : nextValidatorIndex wRefMem wArgs = 0 :=
  wZeroU64At (wArgs.state + nextWithdrawalValidatorIndexOffset .minimal .capella)
    (Or.inr (by simp [wArgs, validatorsCountOffset, nextWithdrawalValidatorIndexOffset]))

private theorem wWithdrawalsBytes : withdrawalsBytes wRefMem wArgs.withdrawals = 24 := by
  simp [withdrawalsBytes, wListCount_zero]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rcases hq with ⟨_, hq | hq | hq⟩
    · exact ⟨by omega, by omega⟩
    · simp only [wArgs, beaconStateMinBytes, nextWithdrawalValidatorIndexOffset] at hq
      exact ⟨by omega, by omega⟩
    · simp only [wArgs] at hq
      exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal .capella wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi74 : i < 74 := hi
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 74 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat 76 q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact Or.inl ⟨hq.1, by omega⟩
  have hFixW : fixEnv wEnv := by
    refine ⟨⟨none, .minimal, some .capella, 2⟩, ?_, ?_⟩
    · simp [variants]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hVMW : VariantMatch wEnv wArgs.preset wArgs.fork := by
    refine ⟨⟨none, .minimal, some .capella, 2⟩, ?_, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [variants]
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨by simp [wArgs, isSupportedFork], by decide, ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Fits, wArgs, beaconStateMinBytes, nextWithdrawalValidatorIndexOffset]
    · rw [wValidatorsCount_eq_one]; omega
    · rw [wListCount_zero]; decide
    · rw [wWithdrawalsBytes]; simp [Fits, wArgs]
    · unfold Apart; rw [wWithdrawalsBytes]; simp [wArgs, beaconStateMinBytes, nextWithdrawalValidatorIndexOffset]
    · intro hfull; rw [wListCount_zero] at hfull; simp [wArgs, maxWithdrawalsPerPayload] at hfull
    · intro _; rw [wNextValIdx_zero]; simp [wArgs, maxValidatorsPerWithdrawalsSweep]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, UpdateNextWithdrawalValidatorIndex.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, UpdateNextWithdrawalValidatorIndex.argsList, wArgs]
  · intro x hx
    simp only [argsList, UpdateNextWithdrawalValidatorIndex.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.state (beaconStateMinBytes wArgs.preset wArgs.fork) p at hp
    unfold Within at hp
    simp only [wArgs, beaconStateMinBytes, nextWithdrawalValidatorIndexOffset] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    simp only [wEnv] at hImg
    rw [hwb] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    rcases hp with hp | hp
    · change Within wArgs.state (beaconStateMinBytes wArgs.preset wArgs.fork) p at hp
      unfold Within at hp; simp only [wArgs] at hp
      exact Or.inr (Or.inl hp)
    · change Within wArgs.withdrawals (withdrawalsBytes wRefMem wArgs.withdrawals) p at hp
      unfold Within at hp; rw [wWithdrawalsBytes] at hp; simp only [wArgs] at hp
      exact Or.inr (Or.inr hp)
  · intro p hp
    change Within wArgs.state (beaconStateMinBytes wArgs.preset wArgs.fork) p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Or.inr (Or.inl hp)
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_update_next_withdrawal_validator_index

end
