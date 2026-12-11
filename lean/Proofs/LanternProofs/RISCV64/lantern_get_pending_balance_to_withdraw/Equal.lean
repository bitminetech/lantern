import LanternReference.GetPendingBalanceToWithdraw
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_pending_balance_to_withdrawImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
# RISC-V Formal Verification of `lantern_get_pending_balance_to_withdraw`

Proves `equal`, `publicTrace`, and `nonVacuity` against
`Lantern.Reference.GetPendingBalanceToWithdraw.spec` (backed by
`EthLib.Consensus.getPendingBalanceToWithdraw`) across all supported presets
(`.mainnet`, `.minimal`) and forks (`.electra`, `.fulu`, `.gloas`), for both
Linux and macOS RISC-V (`RV64GC`, LP64D) targets over `LeanRV64D` (`stepScalar`).
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_pending_balance_to_withdraw
open Lantern.Reference
open Lantern.Reference.GetPendingBalanceToWithdraw
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetPendingBalanceToWithdraw.spec
abbrev argsList := Lantern.Reference.GetPendingBalanceToWithdraw.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  15 + 10 * partCount m a

/-! ## Image Selection, Relocations & Word/Halfword Verification -/

def forkPresetBytes : Preset → Fork → ByteArray
  | .mainnet, .gloas => bytes1
  | .mainnet, _ => bytes0
  | .minimal, .gloas => bytes3
  | .minimal, _ => bytes2

def variantBytes (v : Variant) : ByteArray :=
  match v.imageIdx with
  | 0 => bytes0
  | 1 => bytes1
  | 2 => bytes2
  | _ => bytes3

private theorem variantBytes_eq_forkPresetBytes {v : Variant} {p : Preset} {fk : Fork}
    (hv : v ∈ variants) (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantBytes v = forkPresetBytes p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hp <;> cases hfk <;> rfl

def presetTextBytes : Preset → Nat
  | .mainnet => 76
  | .minimal => 72

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  simp [fetchTextBytes]

private def loopOff : Preset → Nat
  | .mainnet => 0x22
  | .minimal => 0x1e

private def tailOkOff (p : Preset) : Nat := loopOff p + 0x1e
private def tailOvflOff (p : Preset) : Nat := loopOff p + 0x26

def linkedByte (p : Preset) (fk : Fork) (i : Nat) : BitVec 8 :=
  let raw : UInt8 := (forkPresetBytes p fk)[i]?.getD 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x22 then 0x99
      else if i = 0x23 then 0xcf
      else if i = 0x28 then 0x63
      else if i = 0x29 then 0x99
      else if i = 0x34 then 0x63
      else if i = 0x35 then 0x6a
      else if i = 0x3e then 0xd5
      else if i = 0x3f then 0xb7
      else raw
    | .minimal =>
      if i = 0x1e then 0x99
      else if i = 0x1f then 0xcf
      else if i = 0x24 then 0x63
      else if i = 0x25 then 0x99
      else if i = 0x30 then 0x63
      else if i = 0x31 then 0x6a
      else if i = 0x3a then 0xd5
      else if i = 0x3b then 0xb7
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (fk : Fork) (off : Nat) : BitVec 16 :=
  (linkedByte p fk (off + 1)).append (linkedByte p fk off)

private def lWord (p : Preset) (fk : Fork) (off : Nat) : BitVec 32 :=
  (((linkedByte p fk (off + 3)).append (linkedByte p fk (off + 2))).append
    (linkedByte p fk (off + 1))).append (linkedByte p fk off)

private theorem relocs_check :
    bytes0.size = 76 ∧ bytes1.size = 76 ∧ bytes2.size = 72 ∧ bytes3.size = 72 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

private def cntImm : Preset → Fork → BitVec 12
  | .mainnet, .gloas => 0x2e0#12
  | .mainnet, _ => 0x2d0#12
  | .minimal, .gloas => 0x8e0#12
  | .minimal, _ => 0x8d0#12

private def offImm : Preset → Fork → BitVec 12
  | .mainnet, .gloas => 0x2d8#12
  | .mainnet, _ => 0x2c8#12
  | .minimal, .gloas => 0x8d8#12
  | .minimal, _ => 0x8c8#12

private def cntWord : Preset → Fork → BitVec 32
  | .mainnet, .gloas => 0x2e088893#32
  | .mainnet, _ => 0x2d088893#32
  | .minimal, .gloas => 0x8e088893#32
  | .minimal, _ => 0x8d088893#32

private def offWord : Preset → Fork → BitVec 32
  | .mainnet, .gloas => 0x2d888893#32
  | .mainnet, _ => 0x2c888893#32
  | .minimal, .gloas => 0x8d888893#32
  | .minimal, _ => 0x8c888893#32

-- Prologue words/halves
private theorem lh_00 (p : Preset) (fk : Fork) : lHalf p fk 0x00 = 0x6194#16 := by
  cases p <;> cases fk <;> decide

private theorem mw_02 (fk : Fork) : lWord .mainnet fk 0x02 = 0x0029c8b7#32 := by cases fk <;> decide
private theorem mw_06 (fk : Fork) : lWord .mainnet fk 0x06 = cntWord .mainnet fk := by cases fk <;> decide
private theorem mh_0a (fk : Fork) : lHalf .mainnet fk 0x0a = 0x98aa#16 := by cases fk <;> decide
private theorem mw_0c (fk : Fork) : lWord .mainnet fk 0x0c = 0x0008b783#32 := by cases fk <;> decide
private theorem mw_10 (fk : Fork) : lWord .mainnet fk 0x10 = 0x0029c8b7#32 := by cases fk <;> decide
private theorem mw_14 (fk : Fork) : lWord .mainnet fk 0x14 = offWord .mainnet fk := by cases fk <;> decide
private theorem mh_18 (fk : Fork) : lHalf .mainnet fk 0x18 = 0x98aa#16 := by cases fk <;> decide
private theorem mw_1a (fk : Fork) : lWord .mainnet fk 0x1a = 0x0008b703#32 := by cases fk <;> decide
private theorem mh_1e (fk : Fork) : lHalf .mainnet fk 0x1e = 0x972a#16 := by cases fk <;> decide
private theorem mh_20 (fk : Fork) : lHalf .mainnet fk 0x20 = 0x4801#16 := by cases fk <;> decide

private theorem nh_02 (fk : Fork) : lHalf .minimal fk 0x02 = 0x688d#16 := by cases fk <;> decide
private theorem nw_04 (fk : Fork) : lWord .minimal fk 0x04 = cntWord .minimal fk := by cases fk <;> decide
private theorem nh_08 (fk : Fork) : lHalf .minimal fk 0x08 = 0x98aa#16 := by cases fk <;> decide
private theorem nw_0a (fk : Fork) : lWord .minimal fk 0x0a = 0x0008b783#32 := by cases fk <;> decide
private theorem nh_0e (fk : Fork) : lHalf .minimal fk 0x0e = 0x688d#16 := by cases fk <;> decide
private theorem nw_10 (fk : Fork) : lWord .minimal fk 0x10 = offWord .minimal fk := by cases fk <;> decide
private theorem nh_14 (fk : Fork) : lHalf .minimal fk 0x14 = 0x98aa#16 := by cases fk <;> decide
private theorem nw_16 (fk : Fork) : lWord .minimal fk 0x16 = 0x0008b703#32 := by cases fk <;> decide
private theorem nh_1a (fk : Fork) : lHalf .minimal fk 0x1a = 0x972a#16 := by cases fk <;> decide
private theorem nh_1c (fk : Fork) : lHalf .minimal fk 0x1c = 0x4801#16 := by cases fk <;> decide

-- Loop & tail words/halves at loopOff p + k
private theorem lh_lp00 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p) = 0xcf99#16 := by
  cases p <;> cases fk <;> decide
private theorem lw_lp02 (p : Preset) (fk : Fork) : lWord p fk (loopOff p + 0x02) = 0x00073283#32 := by
  cases p <;> cases fk <;> decide
private theorem lw_lp06 (p : Preset) (fk : Fork) : lWord p fk (loopOff p + 0x06) = 0x00d29963#32 := by
  cases p <;> cases fk <;> decide
private theorem lw_lp0a (p : Preset) (fk : Fork) : lWord p fk (loopOff p + 0x0a) = 0x00873283#32 := by
  cases p <;> cases fk <;> decide
private theorem lw_lp0e (p : Preset) (fk : Fork) : lWord p fk (loopOff p + 0x0e) = 0x00580333#32 := by
  cases p <;> cases fk <;> decide
private theorem lw_lp12 (p : Preset) (fk : Fork) : lWord p fk (loopOff p + 0x12) = 0x01036a63#32 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp16 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x16) = 0x881a#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp18 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x18) = 0x0761#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp1a (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x1a) = 0x17fd#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp1c (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x1c) = 0xb7d5#16 := by
  cases p <;> cases fk <;> decide
private theorem lw_lp1e (p : Preset) (fk : Fork) : lWord p fk (loopOff p + 0x1e) = 0x01063023#32 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp22 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x22) = 0x4501#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp24 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x24) = 0x8082#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp26 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x26) = 0x4511#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_lp28 (p : Preset) (fk : Fork) : lHalf p fk (loopOff p + 0x28) = 0x8082#16 := by
  cases p <;> cases fk <;> decide

/-! ## Decoded Instructions -/

private abbrev iCldValIdx : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev iLuiM      : instruction := .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI))
private abbrev iCluiN     : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iAddi17 (imm : BitVec 12) : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17    : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLdCnt     : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))
private abbrev iLdOff     : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev iCadd14    : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))
private abbrev iCli16     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 16#5))
private abbrev iCbeqzExit : instruction := .Make_instruction_C (.C_BEQZ (15#8, .Cregidx 7#3))
private abbrev iLdIdx     : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 14#5, .Regidx 5#5, false, 8))
private abbrev iBneNext   : instruction := .Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 5#5, .BNE))
private abbrev iLdAmt     : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 14#5, .Regidx 5#5, false, 8))
private abbrev iAddAcc    : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 16#5, .Regidx 6#5, .ADD))
private abbrev iBltuOvfl  : instruction := .Make_instruction_B (.BTYPE (20#13, .Regidx 16#5, .Regidx 6#5, .BLTU))
private abbrev iCmvAcc    : instruction := .Make_instruction_C (.C_MV (.Regidx 16#5, .Regidx 6#5))
private abbrev iCaddiPtr  : instruction := .Make_instruction_C (.C_ADDI (24#6, .Regidx 14#5))
private abbrev iCaddiDec  : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev iCjLoop    : instruction := .Make_instruction_C (.C_J (0x7f2#11))
private abbrev iSdOut     : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))
private abbrev iLi0       : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iLi4       : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iRet       : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_cldValIdx (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6194#16).run m = .ok iCldValIdx m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldValIdx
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
private theorem dec_cntWord (p : Preset) (fk : Fork) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (cntWord p fk)).run m = .ok (iAddi17 (cntImm p fk)) m := by
  cases p <;> cases fk <;>
    (unfold ext_decode encdec_backwards iAddi17 cntWord cntImm
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
       run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
     rfl)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_offWord (p : Preset) (fk : Fork) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (offWord p fk)).run m = .ok (iAddi17 (offImm p fk)) m := by
  cases p <;> cases fk <;>
    (unfold ext_decode encdec_backwards iAddi17 offWord offImm
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
       run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
     rfl)

private theorem dec_cadd17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd17 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd17
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldCnt (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b783#32).run m = .ok iLdCnt m := by
  unfold ext_decode encdec_backwards iLdCnt
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldOff (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok iLdOff m := by
  unfold ext_decode encdec_backwards iLdOff
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x972a#16).run m = .ok iCadd14 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4801#16).run m = .ok iCli16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cbeqzExit (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcf99#16).run m = .ok iCbeqzExit m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCbeqzExit
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldIdx (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00073283#32).run m = .ok iLdIdx m := by
  unfold ext_decode encdec_backwards iLdIdx
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bneNext (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d29963#32).run m = .ok iBneNext m := by
  unfold ext_decode encdec_backwards iBneNext
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldAmt (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00873283#32).run m = .ok iLdAmt m := by
  unfold ext_decode encdec_backwards iLdAmt
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addAcc (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00580333#32).run m = .ok iAddAcc m := by
  unfold ext_decode encdec_backwards iAddAcc
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltuOvfl (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01036a63#32).run m = .ok iBltuOvfl m := by
  unfold ext_decode encdec_backwards iBltuOvfl
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmvAcc (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x881a#16).run m = .ok iCmvAcc m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmvAcc
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddiPtr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0761#16).run m = .ok iCaddiPtr m := by
  have hne : (regidx.Regidx 14#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddiPtr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_caddiDec (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok iCaddiDec m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddiDec
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cjLoop (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7d5#16).run m = .ok iCjLoop m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCjLoop
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sdOut (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01063023#32).run m = .ok iSdOut m := by
  unfold ext_decode encdec_backwards iSdOut
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iLi0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok iLi4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

/-! ## Contract Machine Setup -/

def CodePlaced (p : Preset) (fk : Fork) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = linkedByte p fk i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, _)) =>
      [{ write := false, address := s.reg 11#5, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, _, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x29c000#64
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (15#8, .Cregidx 7#3)) =>
      { s with pc := if s.reg 15#5 = 0#64 then s.pc + 30#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BNE)) =>
      { s with pc := if s.reg rs1 ≠ s.reg rs2
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J imm11) =>
      { s with pc := s.pc + (imm11 +++ 0#1).signExtend 64 }
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_cldValIdx (s : CPU) :
    cpuStep s iCldValIdx = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5)) := rfl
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
private theorem cpuStep_ld (imm12 : BitVec 12) (rs1 rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64)) := rfl
private theorem cpuStep_cli (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_LI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64) := rfl
private theorem cpuStep_cbeqz (s : CPU) :
    cpuStep s iCbeqzExit =
      { s with pc := if s.reg 15#5 = 0#64 then s.pc + 30#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_bne (s : CPU) :
    cpuStep s iBneNext =
      { s with pc := if s.reg 5#5 ≠ s.reg 13#5
          then s.pc + 18#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_add (s : CPU) :
    cpuStep s iAddAcc = cpuPut (cpuAdvance s 4) 6#5 (s.reg 16#5 + s.reg 5#5) := rfl
private theorem cpuStep_bltu (s : CPU) :
    cpuStep s iBltuOvfl =
      { s with pc := if (s.reg 6#5).toNat < (s.reg 16#5).toNat
          then s.pc + 20#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cmv (s : CPU) :
    cpuStep s iCmvAcc = cpuPut (cpuAdvance s 2) 16#5 (s.reg 6#5) := rfl
private theorem cpuStep_caddi (imm6 : BitVec 6) (rd : Reg) (s : CPU) :
    cpuStep s (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64) := rfl
private theorem cpuStep_cj (s : CPU) :
    cpuStep s iCjLoop = { s with pc := s.pc + ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 64 } := rfl
private theorem cpuStep_sdOut (s : CPU) :
    cpuStep s iSdOut = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) } := rfl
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
  ∃ fk, v.fork = some fk ∧
  e.textBytes = fetchTextBytes v.preset ∧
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

/-! ## Address, Memory, Alignment, and Filter Helpers -/

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧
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

private theorem pc_step (base : Addr) (off k : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem pc_back_jump (base : Addr) (p : Preset) :
    (base + BitVec.ofNat 64 (loopOff p + 0x1c)) + ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 64 =
      base + BitVec.ofNat 64 (loopOff p) := by
  have himm : ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 64 = (0xffffffffffffffe4#64 : Addr) := by decide
  have hp : BitVec.ofNat 64 (loopOff p + 0x1c) + (0xffffffffffffffe4#64 : Addr) =
      BitVec.ofNat 64 (loopOff p) := by cases p <;> decide
  rw [himm, BitVec.add_assoc, hp]

private theorem codePlaced_store64 {p : Preset} {fk : Fork} {e : Env} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced p fk e.base m)
    (dst : Nat) (v : BitVec 64)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes p) q → ¬Within dst 8 q)
    (hfit : Fits dst 8) :
    CodePlaced p fk e.base (store64Mem m (addr dst) v) := by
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

private theorem pending_off_fits (p : Preset) (fk : Fork) :
    pendingPartialWithdrawalsOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem pending_cnt_fits (p : Preset) (fk : Fork) :
    pendingPartialWithdrawalsCountOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem mainnet_cnt_imm_val (fk : Fork) :
    (0x29c000#64 : Addr) + (cntImm .mainnet fk).signExtend 64 =
      BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset .mainnet fk) := by
  cases fk <;> decide

private theorem mainnet_off_imm_val (fk : Fork) :
    (0x29c000#64 : Addr) + (offImm .mainnet fk).signExtend 64 =
      BitVec.ofNat 64 (pendingPartialWithdrawalsOffset .mainnet fk) := by
  cases fk <;> decide

private theorem minimal_cnt_imm_val (fk : Fork) :
    (0x3000#64 : Addr) + (cntImm .minimal fk).signExtend 64 =
      BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset .minimal fk) := by
  cases fk <;> decide

private theorem minimal_off_imm_val (fk : Fork) :
    (0x3000#64 : Addr) + (offImm .minimal fk).signExtend 64 =
      BitVec.ofNat 64 (pendingPartialWithdrawalsOffset .minimal fk) := by
  cases fk <;> decide

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

private theorem fits_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset a.fork) :
    Fits (a.state + off) 8 := by
  unfold Fits at hfit ⊢; omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset a.fork) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub (base := a.state) (off := off) (j := j)
    (len := beaconStateMinBytes a.preset a.fork) hfit hoff hj

private theorem within_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx : Nat} (hidx : idx < partCount m a)
    (off : Nat) (hoff : off + 8 ≤ withdrawalMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
      (addr (withdrawalAddr m a idx + off) + BitVec.ofNat 64 j) := by
  have hmul : withdrawalMemBytes * idx + off + 8 ≤ withdrawalMemBytes * partCount m a := by
    have h1 : withdrawalMemBytes * (idx + 1) ≤ withdrawalMemBytes * partCount m a :=
      Nat.mul_le_mul_left withdrawalMemBytes hidx
    rw [Nat.mul_succ] at h1
    omega
  have ha1 : withdrawalAddr m a idx + off =
      (a.state + partOffset m a) + (withdrawalMemBytes * idx + off) := by
    unfold withdrawalAddr; exact Nat.add_assoc _ _ _
  rw [ha1]
  exact addr_within_sub hfit hmul hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  simpa using addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem within_vi (a : Args) (hfit : Fits a.validatorIndex 8) (j : Nat) (hj : j < 8) :
    Within a.validatorIndex 8 (addr a.validatorIndex + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  simpa using addr_within_sub (base := a.validatorIndex) (off := 0) (j := j) (len := 8) hfit (by omega) hj

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr a + BitVec.ofNat 64 j) = m₂ (addr a + BitVec.ofNat 64 j)) :
    u64At m₁ a = u64At m₂ a := by
  unfold u64At
  have hgen : ∀ n ≤ 8, ∀ off,
      (∀ j < n, m₁ (addr (a + off) + BitVec.ofNat 64 j) = m₂ (addr (a + off) + BitVec.ofNat 64 j)) →
      readLE m₁ (a + off) n = readLE m₂ (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; simp [readLE]
    | succ w ih =>
      intro hw off hsub
      have h0 : m₁ (addr (a + off)) = m₂ (addr (a + off)) := by
        simpa using hsub 0 (by omega)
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

private theorem rvc_pre {p : Preset} {fk : Fork} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p fk base s.mem)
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

private theorem base_pre {p : Preset} {fk : Fork} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p fk base s.mem)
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

private theorem step_cldValIdx {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hw : lHalf p fk 0 = 0x6194#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (eaNat : Nat) (hea : s.reg 11#5 = addr eaNat)
    (hfit : Fits eaNat 8) (hal : eaNat % 8 = 0)
    (hwin : RAMWindow (addr eaNat) 8) (hspan : canReadSpan canRead (addr eaNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldValIdx) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldValIdx) := by
  have hoff : 0 + 2 ≤ presetTextBytes p := by cases p <;> decide
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x6194#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldValIdx).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iCldValIdx, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : eaNat < 2 ^ 64), hal]
  have hea0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr eaNat := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hea]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 11#5))) := by
    have he := execute_LOAD8_RAM next s 11#5 13#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea0 ▸ hwin) hal_a (hea0 ▸ hspan)
    simpa [exp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldValIdx exp 13#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6194#16 hread2 (by decide) iCldValIdx (dec_cldValIdx m hboard) hret, hb', hag'⟩

private theorem step_i_ld_off {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p fk off = word) (hnrvc : isRVC (lHalf p fk off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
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

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem step_luiM {canRead : Addr → Nat → Bool}
    (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes .mainnet) (hev : off % 2 = 0)
    (hw : lWord .mainnet fk off = 0x0029c8b7#32) (hnrvc : isRVC (lHalf .mainnet fk off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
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
    (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes .minimal) (hev : off % 2 = 0)
    (hw : lHalf .minimal fk off = 0x688d#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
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
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p fk off = word) (hnrvc : isRVC (lHalf p fk off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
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
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p fk off = half) (hrvc : isRVC half = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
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
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p fk off = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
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
    simp [executeSupported, executeScalar, ins, exp, zreg, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) 0#5 rd .ADDI
    have hzero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have hz : zreg = .Regidx 0#5 := rfl
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, hz, hzero, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_cbeqz {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p fk off = 0xcf99#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCbeqzExit) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCbeqzExit) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xcf99#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_B (.BTYPE (30#13, zreg, .Regidx 15#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCbeqzExit).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iCbeqzExit, exp]
    simp [creg2reg_idx, sign_extend, Sail.BitVec.signExtend]
    rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 = 0#64) = true then setNextPC next (s.pc + 30#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
    have hr1 := hagree.regs.next pc'
    have he := run_BTYPE_BEQ next s hr1 hb1 15#5 0#5 30#13 (by decide) hm2
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have h30 : (30#13 : BitVec 13).signExtend 64 = 30#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]
    rw [h30] at he
    simpa [h0, decide_eq_true_eq] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 iCbeqzExit exp (decide (s.reg 15#5 = 0#64))
      (s.pc + 30#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 15#5 = 0#64) = true then s.pc + 30#64 else pc' } =
      cpuStep s iCbeqzExit := by
    rw [cpuStep_cbeqz]
    by_cases heq : s.reg 15#5 = 0#64 <;> simp [heq, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xcf99#16 hread2 (by decide) iCbeqzExit (dec_cbeqzExit m hboard) hret, hb', hag'⟩

private theorem step_bne {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p fk off = 0x00d29963#32) (hnrvc : isRVC (lHalf p fk off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBneNext) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBneNext) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00d29963#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm : (18#13 : BitVec 13).signExtend 64 = 18#64 := by decide
  have himm2 : ((18#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_BTYPE_BNE next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 5#5 13#5 18#13 himm2 hm2
  rw [himm] at hexec0
  have hexec : (executeSupported iBneNext).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 5#5 ≠ s.reg 13#5) = true then setNextPC next (s.pc + 18#64) else next) := by
    simpa [iBneNext, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBneNext (decide (s.reg 5#5 ≠ s.reg 13#5)) (s.pc + 18#64) hexec
  have hcpu : { s with pc := if decide (s.reg 5#5 ≠ s.reg 13#5) = true
        then s.pc + 18#64 else pc' } = cpuStep s iBneNext := by
    rw [cpuStep_bne]
    by_cases hne : s.reg 5#5 ≠ s.reg 13#5 <;> simp [hne, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00d29963#32 hread4 hnrvc' iBneNext (dec_bneNext m hboard) hret, hb', hag'⟩

private theorem step_i_add {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p fk off = 0x00580333#32) (hnrvc : isRVC (lHalf p fk off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iAddAcc) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddAcc) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00580333#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iAddAcc).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (s.reg 16#5 + s.reg 5#5)) := by
    simpa [iAddAcc] using exec_RTYPE next s (hagree.regs.next pc') 5#5 16#5 6#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddAcc 6#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00580333#32 hread4 hnrvc' iAddAcc (dec_addAcc m hboard) hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hoff20 : off + 20 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p fk off = 0x01036a63#32) (hnrvc : isRVC (lHalf p fk off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltuOvfl) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltuOvfl) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x01036a63#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (20#13 : BitVec 13).signExtend 64 = 20#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (20#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [himm, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hno := hpl.1.noWrap
    have hft2 : fetchTextBytes p = presetTextBytes p + 2 := rfl
    have hpt : presetTextBytes p ≤ 76 := by cases p <;> decide
    have hft : off + 20 < 2 ^ 64 := by omega
    have hsum : base.toNat + (off + 20) < 2 ^ 64 := by omega
    have hnat : (base + BitVec.ofNat 64 (off + 20)).toNat = base.toNat + (off + 20) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hft, Nat.mod_eq_of_lt hsum]
    have hev0 : (base + BitVec.ofNat 64 (off + 20))[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
      have h4 := hpl.2.1
      exact decide_eq_false (by omega)
    simp [Sail.BitVec.access, hev0]
  have hexec : (executeSupported iBltuOvfl).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 16#5).toNat) = true then
          setNextPC next (s.pc + 20#64)
        else next) := by
    have he := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 20#13 16#5 6#5 haligned
    rw [himm] at he
    by_cases hlt : (s.reg 6#5).toNat < (s.reg 16#5).toNat
    · simp only [hlt, decide_true, ↓reduceIte] at he ⊢; exact he
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at he ⊢; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltuOvfl (decide ((s.reg 6#5).toNat < (s.reg 16#5).toNat))
      (s.pc + 20#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 6#5).toNat < (s.reg 16#5).toNat) = true
        then s.pc + 20#64 else pc' } = cpuStep s iBltuOvfl := by
    rw [cpuStep_bltu]
    by_cases hlt : (s.reg 6#5).toNat < (s.reg 16#5).toNat <;> simp [hlt, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x01036a63#32 hread4 hnrvc' iBltuOvfl (dec_bltuOvfl m hboard) hret, hb', hag'⟩

private theorem step_cmv {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p fk off = 0x881a#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCmvAcc) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmvAcc) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x881a#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, zreg, .Regidx 16#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmvAcc).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 6#5)) := by
    have hadd : s.reg 0#5 + s.reg 6#5 = s.reg 6#5 := by
      have hz : s.reg 0#5 = 0#64 := by simp [CPU.reg]
      rw [hz, BitVec.zero_add]
    have h0 : zreg = .Regidx 0#5 := rfl
    simpa [exp, h0, hadd] using exec_RTYPE next s (hagree.regs.next pc') 6#5 0#5 16#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCmvAcc exp 16#5 (s.reg 6#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x881a#16 hread2 (by decide) iCmvAcc (dec_cmvAcc m hboard) hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p fk off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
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
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 ins exp rd (s.reg rd + imm6.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p fk off = 0xb7d5#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCjLoop) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCjLoop) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7d5#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCjLoop).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) ((0x7f2#11 : BitVec 11) +++ 0#1)
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by
    rw [himm]; exact append0_signExtend_even (0x7f2#11 : BitVec 11)
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCjLoop exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7d5#16 hread2 (by decide) iCjLoop (dec_cjLoop m hboard) hret, hb', hag'⟩

private theorem step_sdOut {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p fk off = 0x01063023#32) (hnrvc : isRVC (lHalf p fk off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_d : RAMWindow (s.reg 12#5) 8) (hal_d : (s.reg 12#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdOut) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdOut) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x01063023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have hwin' : RAMWindow (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hwin_d
  have hal' : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hal_d
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 16#5 12#5 0#12 hwin' hal'
  have hag'' : StateAgrees canRead m' (cpuStep s iSdOut) := by
    have himm : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    rw [himm, BitVec.add_zero] at hag'
    rw [cpuStep_sdOut]
    exact hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x01063023#32 hread4 hnrvc' iSdOut (dec_sdOut m hboard) hret, hb', hag''⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p fk off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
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

/-! ## Expected Trace Accesses & Step Counts -/

private def loopAccessesAcc (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let accIdx : DataAccess :=
      { write := false, address := addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), bytes := 8 }
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      let accAmt : DataAccess :=
        { write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 }
      if acc + entryAmount m a idx < 2 ^ 64 then
        [accIdx, accAmt] ++ loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem
      else
        [accIdx, accAmt]
    else
      [accIdx] ++ loopAccessesAcc m a acc (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [{ write := false, address := addr a.validatorIndex, bytes := 8 },
   { write := false, address := addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), bytes := 8 },
   { write := false, address := addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), bytes := 8 }] ++
    loopAccessesAcc m a 0 0 (partCount m a) ++
    match loopOutcome m a 0 0 (partCount m a) with
    | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
    | none => []

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | acc, idx, rem + 1 =>
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      if acc + entryAmount m a idx < 2 ^ 64 then
        10 + loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem
      else
        6
    else
      6 + loopSteps m a acc (idx + 1) rem

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      loopSteps m a acc idx rem ≤
        match loopOutcome m a acc idx rem with
        | some _ => 1 + 10 * rem
        | none => 10 * rem
  | 0, _, _ => by simp [loopSteps, loopOutcome]
  | rem + 1, acc, idx => by
    simp only [loopSteps, loopOutcome]
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte]
        have ih := loopSteps_le m a rem (acc + entryAmount m a idx) (idx + 1)
        cases hres : loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
        | some _ =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + (1 + 10 * rem) = 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
        | none =>
          rw [hres] at ih; dsimp only at ih ⊢
          have h10 : 10 + 10 * rem = 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 10) (Nat.le_of_eq h10)
      · simp only [hstep, ↓reduceIte]
        rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [hmatch, ↓reduceIte]
      have ih := loopSteps_le m a rem acc (idx + 1)
      cases hres : loopOutcome m a acc (idx + 1) rem with
      | some _ =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h6 : 6 + (1 + 10 * rem) ≤ 1 + 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 6) h6
      | none =>
        rw [hres] at ih; dsimp only at ih ⊢
        have h6 : 6 + 10 * rem ≤ 10 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 6) h6

private theorem loopAccessesAcc_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx accd, accd ∈ loopAccessesAcc m a acc idx rem → accd.write = false
  | 0, _, _, _, h => by simp [loopAccessesAcc] at h
  | rem + 1, acc, idx, accd, h => by
    simp only [loopAccessesAcc] at h
    by_cases hm : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | hrest
        · rfl
        · rfl
        · exact loopAccessesAcc_writes_empty m a rem _ _ accd hrest
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hrest
      · rfl
      · exact loopAccessesAcc_writes_empty m a rem acc (idx + 1) accd hrest

private theorem loopAccessesAcc_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx accd, idx + rem = partCount m a →
      Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) →
      accd ∈ loopAccessesAcc m a acc idx rem →
      ∀ p ∈ accd.addresses, Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) p
  | 0, _, _, _, _, _, h, _, _ => by simp [loopAccessesAcc] at h
  | rem + 1, acc, idx, accd, hsum, hfit, h, p, hp => by
    have hidx : idx < partCount m a := by omega
    simp only [loopAccessesAcc] at h
    by_cases hm : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hm, ↓reduceIte] at h
      by_cases hs : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hs, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx withdrawalValidatorIndexOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx withdrawalAmountOffset (by decide) j hj
        · exact loopAccessesAcc_reads_subset m a rem _ (idx + 1) accd (by omega) hfit hrest p hp
      · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx withdrawalValidatorIndexOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact within_withdrawal_field m a hfit hidx withdrawalAmountOffset (by decide) j hj
    · simp only [hm, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_withdrawal_field m a hfit hidx withdrawalValidatorIndexOffset (by decide) j hj
      · exact loopAccessesAcc_reads_subset m a rem acc (idx + 1) accd (by omega) hfit hrest p hp

/-! ## Tail & Loop Evaluation -/

private theorem tail_ok_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (resVal : Nat) (mT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard mT) (hagT : StateAgrees e.canRead mT sT)
    (hplT : CodePlaced a.preset a.fork e.base sT.mem) (hmemT : ∀ p, sT.mem p = m p)
    (hpcT : sT.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset))
    (hraT : sT.reg 1#5 = e.cpu.reg 1#5)
    (ha2T : sT.reg 12#5 = addr a.out)
    (ha6T : sT.reg 16#5 = BitVec.ofNat 64 resVal)
    (hpresT : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead mT sT mf sf evs ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = 0#64 ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 resVal) p) ∧
      evs.flatMap Event.accesses = [{ write := true, address := addr a.out, bytes := 8 }] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = 3 := by
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hal_out : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.1
  have hOutRd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hAdm.1.2.writePerm _ (within_out a hfit_out j hj)).1
  have hwin_out : RAMWindow (sT.reg 12#5) 8 := by
    rw [ha2T]; exact ramWindow_8_of_pointwise hRamAll _ hfit_out hOutRd
  have hal_a2 : (sT.reg 12#5).toNat % 8 = 0 := by
    rw [ha2T]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega : a.out < 2 ^ 64), hal_out]
  -- Step 1: sd a6, 0(a2) at tailOkOff
  have hPre1 : tailOkOff a.preset % 2 = 0 ∧ tailOkOff a.preset + 4 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW1 : lWord a.preset a.fork (tailOkOff a.preset) = 0x01063023#32 := by
    simpa [tailOkOff] using lw_lp1e a.preset a.fork
  have hNR1 : isRVC (lHalf a.preset a.fork (tailOkOff a.preset)) = false := by
    cases a.preset <;> cases a.fork <;> decide
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_sdOut a.preset a.fork mT sT e.base (tailOkOff a.preset) hPre1.2 hPre1.1 hW1 hNR1
      hbT hagT hplT hHim hpcT hwin_out hal_a2
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sT iSdOut := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = { cpuAdvance sT 4 with mem := store64Mem sT.mem (sT.reg 12#5) (sT.reg 16#5) } := by
    rw [hs1]; exact cpuStep_sdOut sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset + 4) := by
    rw [hs1_cpu]; dsimp only [cpuAdvance]; rw [hpcT]; exact pc_step e.base (tailOkOff a.preset) 4
  have hs1_mem : ∀ p, s1.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 resVal) p := by
    intro p
    have hm_eq : sT.mem = m := funext hmemT
    rw [hs1_cpu]; dsimp only [cpuAdvance]; rw [ha2T, ha6T, hm_eq]
  have hs1_pl : CodePlaced a.preset a.fork e.base s1.mem := by
    have hm_eq : sT.mem = m := funext hmemT
    have hmem_s1 : s1.mem = store64Mem sT.mem (addr a.out) (BitVec.ofNat 64 resVal) := by
      funext p; rw [hs1_mem p, ← hm_eq]
    rw [hmem_s1]
    exact codePlaced_store64 hplT a.out (BitVec.ofNat 64 resVal) hApart hfit_out
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_cpu]; exact hpresT r hr
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu]; exact hraT
  -- Step 2: c.li a0, 0 at tailOkOff + 4
  have hPre2 : (tailOkOff a.preset + 4) % 2 = 0 ∧ (tailOkOff a.preset + 4) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW2 : lHalf a.preset a.fork (tailOkOff a.preset + 4) = 0x4501#16 := by
    simpa [tailOkOff, Nat.add_assoc] using lh_lp22 a.preset a.fork
  have hDec2 : (ext_decode_compressed 0x4501#16).run m1 = .ok iLi0 m1 := dec_li0 m1 hb1
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_c_li a.preset a.fork m1 s1 e.base (tailOkOff a.preset + 4) hPre2.2 hPre2.1
      0x4501#16 hW2 (by decide) 0#6 10#5 hDec2 hb1 hag1 hs1_pl hHim hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLi0 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 10#5 0#64 := by
    rw [hs2]; exact cpuStep_cli 0#6 10#5 s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset + 6) := by
    rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base (tailOkOff a.preset + 4) 2
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
  have hs2_pl : CodePlaced a.preset a.fork e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance]
    exact hs1_pres r hr
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
  have hs2_a0 : s2.reg 10#5 = 0#64 := by rw [hs2_cpu, cpuPut_reg_eq _ (by decide)]
  -- Step 3: ret (c.jr ra) at tailOkOff + 6
  have hPre3 : (tailOkOff a.preset + 6) % 2 = 0 ∧ (tailOkOff a.preset + 6) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW3 : lHalf a.preset a.fork (tailOkOff a.preset + 6) = 0x8082#16 := by
    simpa [tailOkOff, Nat.add_assoc] using lh_lp24 a.preset a.fork
  have hra_even2 : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_ra]; exact hAdm.1.2.raEven
  obtain ⟨m3, hstep3, _, hag3⟩ :=
    step_ret a.preset a.fork m2 s2 e.base (tailOkOff a.preset + 6) hPre3.2 hPre3.1
      hW3 hb2 hag2 hs2_pl hHim hs2_pc hra_even2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iRet := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = { s2 with pc := s2.reg 1#5 &&& ~~~(1 : Addr) } := by
    rw [hs3]; exact cpuStep_ret s2
  have hs3_pc : s3.pc = e.cpu.reg 1#5 := by
    rw [hs3_cpu, hs2_ra]; exact mask1_eq_of_even _ hAdm.1.2.raEven
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_cpu]; exact hs2_pres r hr
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs3_pres 2 (by simp [lp64dPreservedRegs])
  have hs3_a0 : s3.reg 10#5 = 0#64 := by rw [hs3_cpu]; exact hs2_a0
  have hs3_mem : ∀ p, s3.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 resVal) p := by
    intro p; rw [hs3_cpu, hs2_mem]; exact hs1_mem p
  have hwalk : SailWalk e.canRead mT sT m3 s3 _ :=
    .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.last rfl hstep3 hs3 hag3))
  refine ⟨m3, s3, _, hwalk, hs3_pc, hs3_sp, hs3_pres, hs3_a0, hs3_mem, ?_, ?_, ?_, rfl⟩
  · simp [dataAccessesAt, ha2T]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hpresT 2 (by simp [lp64dPreservedRegs])
    · exact hs1_sp
    · exact hs2_sp
  · simp [Contract.calls]

private theorem tail_ovfl_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hAdm : machine.admissible e m a)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (mT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard mT) (hagT : StateAgrees e.canRead mT sT)
    (hplT : CodePlaced a.preset a.fork e.base sT.mem) (hmemT : ∀ p, sT.mem p = m p)
    (hpcT : sT.pc = e.base + BitVec.ofNat 64 (tailOvflOff a.preset))
    (hraT : sT.reg 1#5 = e.cpu.reg 1#5)
    (hpresT : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead mT sT mf sf evs ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = 4#64 ∧
      (∀ p, sf.mem p = m p) ∧
      evs.flatMap Event.accesses = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = 2 := by
  -- Step 1: c.li a0, 4 at tailOvflOff
  have hPre1 : tailOvflOff a.preset % 2 = 0 ∧ tailOvflOff a.preset + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW1 : lHalf a.preset a.fork (tailOvflOff a.preset) = 0x4511#16 := by
    simpa [tailOvflOff] using lh_lp26 a.preset a.fork
  have hDec1 : (ext_decode_compressed 0x4511#16).run mT = .ok iLi4 mT := dec_li4 mT hbT
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_c_li a.preset a.fork mT sT e.base (tailOvflOff a.preset) hPre1.2 hPre1.1
      0x4511#16 hW1 (by decide) 4#6 10#5 hDec1 hbT hagT hplT hHim hpcT
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sT iLi4 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance sT 2) 10#5 4#64 := by
    rw [hs1]; exact cpuStep_cli 4#6 10#5 sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOvflOff a.preset + 2) := by
    rw [hs1_cpu, cpuPut_pc, cpuAdvance, hpcT]; exact pc_step e.base (tailOvflOff a.preset) 2
  have hs1_mem : s1.mem = sT.mem := by rw [hs1_cpu, cpuPut_mem]; rfl
  have hs1_pl : CodePlaced a.preset a.fork e.base s1.mem := hs1_mem ▸ hplT
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance]
    exact hpresT r hr
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_pres 2 (by simp [lp64dPreservedRegs])
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hraT
  have hs1_a0 : s1.reg 10#5 = 4#64 := by rw [hs1_cpu, cpuPut_reg_eq _ (by decide)]
  -- Step 2: ret (c.jr ra) at tailOvflOff + 2
  have hPre2 : (tailOvflOff a.preset + 2) % 2 = 0 ∧ (tailOvflOff a.preset + 2) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW2 : lHalf a.preset a.fork (tailOvflOff a.preset + 2) = 0x8082#16 := by
    simpa [tailOvflOff, Nat.add_assoc] using lh_lp28 a.preset a.fork
  have hra_even1 : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact hAdm.1.2.raEven
  obtain ⟨m2, hstep2, _, hag2⟩ :=
    step_ret a.preset a.fork m1 s1 e.base (tailOvflOff a.preset + 2) hPre2.2 hPre2.1
      hW2 hb1 hag1 hs1_pl hHim hs1_pc hra_even1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iRet := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = { s1 with pc := s1.reg 1#5 &&& ~~~(1 : Addr) } := by
    rw [hs2]; exact cpuStep_ret s1
  have hs2_pc : s2.pc = e.cpu.reg 1#5 := by
    rw [hs2_cpu, hs1_ra]; exact mask1_eq_of_even _ hAdm.1.2.raEven
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_cpu]; exact hs1_pres r hr
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := hs2_pres 2 (by simp [lp64dPreservedRegs])
  have hs2_a0 : s2.reg 10#5 = 4#64 := by rw [hs2_cpu]; exact hs1_a0
  have hs2_mem : ∀ p, s2.mem p = m p := by
    intro p; rw [hs2_cpu, hs1_mem]; exact hmemT p
  have hwalk : SailWalk e.canRead mT sT m2 s2 _ :=
    .step rfl hstep1 hs1 hag1 (.last rfl hstep2 hs2 hag2)
  refine ⟨m2, s2, _, hwalk, hs2_pc, hs2_sp, hs2_pres, hs2_a0, hs2_mem, ?_, ?_, ?_, rfl⟩
  · simp [dataAccessesAt]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact hpresT 2 (by simp [lp64dPreservedRegs])
    · exact hs1_sp
  · simp [Contract.calls]

private theorem bitvec_sub1_toNat : ((0x3f#6 : BitVec 6).signExtend 64).toNat = 2 ^ 64 - 1 := by
  decide

private theorem bitvec_sub_one_eq (rem : Nat) (h : rem + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (rem + 1) + (0x3f#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 rem := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bitvec_sub1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
    show rem + 1 + (2 ^ 64 - 1) = 2 ^ 64 + rem from by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem loop_zero_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (acc idx : Nat) (mL : SailMachine) (sL : CPU)
    (hacc_lt : acc < 2 ^ 64)
    (hbL : ScalarBoard mL) (hagL : StateAgrees e.canRead mL sL)
    (hplL : CodePlaced a.preset a.fork e.base sL.mem) (hmemL : ∀ p, sL.mem p = m p)
    (hpcL : sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hraL : sL.reg 1#5 = e.cpu.reg 1#5)
    (ha2L : sL.reg 12#5 = addr a.out)
    (ha5L : sL.reg 15#5 = BitVec.ofNat 64 0)
    (ha6L : sL.reg 16#5 = BitVec.ofNat 64 acc)
    (hpresL : ∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead mL sL mf sf evs ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.flatMap Event.accesses =
        loopAccessesAcc m a acc idx 0 ++
          (match loopOutcome m a acc idx 0 with
           | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
           | none => []) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = loopSteps m a acc idx 0 +
        (match loopOutcome m a acc idx 0 with
         | some _ => 3
         | none => 2) ∧
      match loopOutcome m a acc idx 0 with
      | some total =>
        total < 2 ^ 64 ∧
        sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧
        (∀ p, sf.mem p = m p) := by
  have hPre0 : loopOff a.preset % 2 = 0 ∧ loopOff a.preset + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW0 : lHalf a.preset a.fork (loopOff a.preset) = 0xcf99#16 := lh_lp00 a.preset a.fork
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_cbeqz a.preset a.fork mL sL e.base (loopOff a.preset) hPre0.2 hPre0.1 hW0
      hbL hagL hplL hHim hpcL
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iCbeqzExit := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = { sL with pc := sL.pc + 30#64 } := by
    rw [hs1, cpuStep_cbeqz, ha5L]; simp
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOkOff a.preset) := by
    rw [hs1_cpu, hpcL, show (30#64 : Addr) = BitVec.ofNat 64 0x1e from rfl]
    exact pc_step e.base (loopOff a.preset) 0x1e
  obtain ⟨mf, sf, evsT, hwalkT, hsf_pc, hsf_sp, hsf_pres, hsf_a0, hsf_mem, haccT, hspT, hcallsT, hlenT⟩ :=
    tail_ok_eval e m a hEnt hAdm hRamAll hHim hApart acc m1 s1 hb1 hag1
      (by rw [hs1_cpu]; exact hplL) (by intro p; rw [hs1_cpu]; exact hmemL p)
      hs1_pc (by rw [hs1_cpu]; exact hraL) (by rw [hs1_cpu]; exact ha2L)
      (by rw [hs1_cpu]; exact ha6L) (by intro r hr; rw [hs1_cpu]; exact hpresL r hr)
  have hwalk : SailWalk e.canRead mL sL mf sf _ :=
    .step rfl hstep1 hs1 hag1 hwalkT
  refine ⟨mf, sf, _, hwalk, hsf_pc, hsf_sp, hsf_pres, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [loopOutcome, loopAccessesAcc, List.nil_append, List.flatMap_cons, dataAccessesAt, haccT]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | hrest
    · exact hpresL 2 (by simp [lp64dPreservedRegs])
    · exact hspT ev hrest
  · change Contract.calls e ([_] ++ evsT) = []
    rw [calls_append, hcallsT]; simp [Contract.calls]
  · simp only [loopOutcome, loopSteps, List.length_cons, hlenT]
  · simp only [loopOutcome]
    exact ⟨hacc_lt, hsf_a0, hsf_mem⟩

private theorem loop_match_ok_after6 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (rem acc idx : Nat) (hrem_lt : rem + 1 < 2 ^ 64)
    (m6 : SailMachine) (s6 : CPU)
    (hb6 : ScalarBoard m6) (hag6 : StateAgrees e.canRead m6 s6)
    (hs6_pl : CodePlaced a.preset a.fork e.base s6.mem) (hs6_mem : ∀ p, s6.mem p = m p)
    (hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x16))
    (hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5)
    (hs6_a2 : s6.reg 12#5 = addr a.out)
    (hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a))
    (hs6_a4 : s6.reg 14#5 = addr (withdrawalAddr m a idx))
    (hs6_a5 : s6.reg 15#5 = BitVec.ofNat 64 (rem + 1))
    (hs6_t1 : s6.reg 6#5 = BitVec.ofNat 64 (acc + entryAmount m a idx))
    (hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hih : ∀ m10 s10, ScalarBoard m10 → StateAgrees e.canRead m10 s10 →
      CodePlaced a.preset a.fork e.base s10.mem → (∀ p, s10.mem p = m p) →
      s10.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      s10.reg 1#5 = e.cpu.reg 1#5 → s10.reg 12#5 = addr a.out →
      s10.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) →
      s10.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) →
      s10.reg 15#5 = BitVec.ofNat 64 rem →
      s10.reg 16#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) →
      (∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead m10 s10 mf sf evs ∧
        sf.pc = e.cpu.reg 1#5 ∧ sf.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        evs.flatMap Event.accesses =
          loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem ++
            (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
             | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
             | none => []) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.calls e evs = [] ∧
        evs.length = loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem +
          (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
           | some _ => 3
           | none => 2) ∧
        match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
        | some total =>
          total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
          (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
        | none =>
          sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p)) :
    ∃ mf sf evs6,
      SailWalk e.canRead m6 s6 mf sf evs6 ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs6.flatMap Event.accesses =
        loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem ++
          (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
           | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
           | none => []) ∧
      (∀ ev ∈ evs6, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs6 = [] ∧
      evs6.length = 4 + loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem +
        (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
         | some _ => 3
         | none => 2) ∧
      match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
      | some total =>
        total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p) := by
  have hPre6 : (loopOff a.preset + 0x16) % 2 = 0 ∧
      (loopOff a.preset + 0x16) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW6 : lHalf a.preset a.fork (loopOff a.preset + 0x16) = 0x881a#16 := lh_lp16 a.preset a.fork
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_cmv a.preset a.fork m6 s6 e.base (loopOff a.preset + 0x16) hPre6.2 hPre6.1 hW6
      hb6 hag6 hs6_pl hHim hs6_pc
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 iCmvAcc := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = cpuPut (cpuAdvance s6 2) 16#5 (s6.reg 6#5) := by
    rw [hs7]; exact cpuStep_cmv s6
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x18) := by
    rw [hs7_cpu, cpuPut_pc, cpuAdvance, hs6_pc]; exact pc_step e.base (loopOff a.preset + 0x16) 2
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu, cpuPut_mem]; rfl
  have hs7_pl : CodePlaced a.preset a.fork e.base s7.mem := hs7_mem ▸ hs6_pl
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]
    exact hs6_pres r hr
  have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_ra
  have hs7_a2 : s7.reg 12#5 = addr a.out := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a2
  have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a3
  have hs7_a4 : s7.reg 14#5 = addr (withdrawalAddr m a idx) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a4
  have hs7_a5 : s7.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a5
  have hs7_a6 : s7.reg 16#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) := by
    rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_t1]
  have hPre7 : (loopOff a.preset + 0x18) % 2 = 0 ∧
      (loopOff a.preset + 0x18) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW7 : lHalf a.preset a.fork (loopOff a.preset + 0x18) = 0x0761#16 := lh_lp18 a.preset a.fork
  obtain ⟨m8, hstep8, hb8, hag8⟩ :=
    step_c_addi a.preset a.fork m7 s7 e.base (loopOff a.preset + 0x18) hPre7.2 hPre7.1
      0x0761#16 hW7 (by decide) 24#6 14#5 (dec_caddiPtr m7 hb7) hb7 hag7 hs7_pl hHim hs7_pc
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCaddiPtr := ⟨_, rfl⟩
  rw [← hs8] at hag8
  have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 14#5 (s7.reg 14#5 + (24#6 : BitVec 6).signExtend 64) := by
    rw [hs8]; exact cpuStep_caddi 24#6 14#5 s7
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1a) := by
    rw [hs8_cpu, cpuPut_pc, cpuAdvance, hs7_pc]; exact pc_step e.base (loopOff a.preset + 0x18) 2
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu, cpuPut_mem]; rfl
  have hs8_pl : CodePlaced a.preset a.fork e.base s8.mem := hs8_mem ▸ hs7_pl
  have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]
    exact hs7_pres r hr
  have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_ra
  have hs8_a2 : s8.reg 12#5 = addr a.out := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a2
  have hs8_a3 : s8.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a3
  have hs8_a4 : s8.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by
    have hwm : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
      unfold withdrawalAddr withdrawalMemBytes; omega
    rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hs7_a4,
      show (24#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 withdrawalMemBytes from rfl]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, hwm]
  have hs8_a5 : s8.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a5
  have hs8_a6 : s8.reg 16#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a6
  have hPre8 : (loopOff a.preset + 0x1a) % 2 = 0 ∧
      (loopOff a.preset + 0x1a) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW8 : lHalf a.preset a.fork (loopOff a.preset + 0x1a) = 0x17fd#16 := lh_lp1a a.preset a.fork
  obtain ⟨m9, hstep9, hb9, hag9⟩ :=
    step_c_addi a.preset a.fork m8 s8 e.base (loopOff a.preset + 0x1a) hPre8.2 hPre8.1
      0x17fd#16 hW8 (by decide) 0x3f#6 15#5 (dec_caddiDec m8 hb8) hb8 hag8 hs8_pl hHim hs8_pc
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iCaddiDec := ⟨_, rfl⟩
  rw [← hs9] at hag9
  have hs9_cpu : s9 = cpuPut (cpuAdvance s8 2) 15#5 (s8.reg 15#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
    rw [hs9]; exact cpuStep_caddi 0x3f#6 15#5 s8
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1c) := by
    rw [hs9_cpu, cpuPut_pc, cpuAdvance, hs8_pc]; exact pc_step e.base (loopOff a.preset + 0x1a) 2
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu, cpuPut_mem]; rfl
  have hs9_pl : CodePlaced a.preset a.fork e.base s9.mem := hs9_mem ▸ hs8_pl
  have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance]
    exact hs8_pres r hr
  have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_ra
  have hs9_a2 : s9.reg 12#5 = addr a.out := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a2
  have hs9_a3 : s9.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a3
  have hs9_a4 : s9.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a4
  have hs9_a5 : s9.reg 15#5 = BitVec.ofNat 64 rem := by
    rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_a5]
    exact bitvec_sub_one_eq rem hrem_lt
  have hs9_a6 : s9.reg 16#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a6
  have hPre9 : (loopOff a.preset + 0x1c) % 2 = 0 ∧
      (loopOff a.preset + 0x1c) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW9 : lHalf a.preset a.fork (loopOff a.preset + 0x1c) = 0xb7d5#16 := lh_lp1c a.preset a.fork
  obtain ⟨m10, hstep10, hb10, hag10⟩ :=
    step_cj a.preset a.fork m9 s9 e.base (loopOff a.preset + 0x1c) hPre9.2 hPre9.1 hW9
      hb9 hag9 hs9_pl hHim hs9_pc
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCjLoop := ⟨_, rfl⟩
  rw [← hs10] at hag10
  have hs10_cpu : s10 = { s9 with pc := s9.pc + ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 64 } := by
    rw [hs10]; exact cpuStep_cj s9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs10_cpu, hs9_pc]; exact pc_back_jump e.base a.preset
  have hs10_mem : ∀ p, s10.mem p = m p := fun p => by
    rw [hs10_cpu, hs9_mem, hs8_mem, hs7_mem]; exact hs6_mem p
  have hs10_regs : s10.regs = s9.regs := by rw [hs10_cpu]
  have hs10_mem_eq : s10.mem = s9.mem := by rw [hs10_cpu]
  have hs10_pl : CodePlaced a.preset a.fork e.base s10.mem := hs10_mem_eq ▸ hs9_pl
  have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by simp only [CPU.reg, hs10_regs]; exact hs9_ra
  have hs10_a2 : s10.reg 12#5 = addr a.out := by simp only [CPU.reg, hs10_regs]; exact hs9_a2
  have hs10_a3 : s10.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by simp only [CPU.reg, hs10_regs]; exact hs9_a3
  have hs10_a4 : s10.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by simp only [CPU.reg, hs10_regs]; exact hs9_a4
  have hs10_a5 : s10.reg 15#5 = BitVec.ofNat 64 rem := by simp only [CPU.reg, hs10_regs]; exact hs9_a5
  have hs10_a6 : s10.reg 16#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) := by simp only [CPU.reg, hs10_regs]; exact hs9_a6
  have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; simp only [CPU.reg, hs10_regs]; exact hs9_pres r hr
  obtain ⟨mf, sf, evsR, hwR, hsf_pc, hsf_sp, hsf_pres, haccR, hspR, hcallsR, hlenR, houtR⟩ :=
    hih m10 s10 hb10 hag10 hs10_pl hs10_mem hs10_pc
      hs10_ra hs10_a2 hs10_a3 hs10_a4 hs10_a5 hs10_a6 hs10_pres
  have hwalk6 : SailWalk e.canRead m6 s6 mf sf _ :=
    .step rfl hstep7 hs7 hag7
    (.step rfl hstep8 hs8 hag8
    (.step rfl hstep9 hs9 hag9
    (.step rfl hstep10 hs10 hag10 hwR)))
  refine ⟨mf, sf, _, hwalk6, hsf_pc, hsf_sp, hsf_pres, ?_, ?_, ?_, ?_, houtR⟩
  · simp only [List.flatMap_cons, dataAccessesAt, List.nil_append, haccR]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hrest
    · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
    · exact hspR ev hrest
  · change Contract.calls e ([_, _, _, _] ++ evsR) = []
    rw [calls_append, hcallsR]; simp [Contract.calls]
  · simp only [List.length_cons, hlenR]; omega

private theorem loop_match_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (_hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (rem acc idx : Nat) (hi : idx < partCount m a) (hrem_lt : rem + 1 < 2 ^ 64)
    (hacc_lt : acc < 2 ^ 64)
    (hfit_part : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    (m3 : SailMachine) (s3 : CPU)
    (hb3 : ScalarBoard m3) (hag3 : StateAgrees e.canRead m3 s3)
    (hs3_pl : CodePlaced a.preset a.fork e.base s3.mem) (hs3_mem : ∀ p, s3.mem p = m p)
    (hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x0a))
    (hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5)
    (hs3_a2 : s3.reg 12#5 = addr a.out)
    (hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a))
    (hs3_a4 : s3.reg 14#5 = addr (withdrawalAddr m a idx))
    (hs3_a5 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1))
    (hs3_a6 : s3.reg 16#5 = BitVec.ofNat 64 acc)
    (hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hih : acc + entryAmount m a idx < 2 ^ 64 → ∀ m10 s10, ScalarBoard m10 → StateAgrees e.canRead m10 s10 →
      CodePlaced a.preset a.fork e.base s10.mem → (∀ p, s10.mem p = m p) →
      s10.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      s10.reg 1#5 = e.cpu.reg 1#5 → s10.reg 12#5 = addr a.out →
      s10.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) →
      s10.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) →
      s10.reg 15#5 = BitVec.ofNat 64 rem →
      s10.reg 16#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) →
      (∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead m10 s10 mf sf evs ∧
        sf.pc = e.cpu.reg 1#5 ∧ sf.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        evs.flatMap Event.accesses =
          loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem ++
            (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
             | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
             | none => []) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.calls e evs = [] ∧
        evs.length = loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem +
          (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
           | some _ => 3
           | none => 2) ∧
        match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
        | some total =>
          total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
          (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
        | none =>
          sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p)) :
    ∃ mf sf evs3,
      SailWalk e.canRead m3 s3 mf sf evs3 ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs3.flatMap Event.accesses =
        (if acc + entryAmount m a idx < 2 ^ 64 then
           { write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 } ::
             (loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem ++
               (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
                | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
                | none => []))
         else [{ write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 }]) ∧
      (∀ ev ∈ evs3, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs3 = [] ∧
      evs3.length =
        (if acc + entryAmount m a idx < 2 ^ 64 then
           7 + loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem +
             (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
              | some _ => 3
              | none => 2)
         else 5) ∧
      ((acc + entryAmount m a idx < 2 ^ 64 →
          match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
          | some total =>
            total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
            (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
          | none => sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p)) ∧
       (¬(acc + entryAmount m a idx < 2 ^ 64) →
          sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p))) := by
  have hfit_amt : Fits (withdrawalAddr m a idx + withdrawalAmountOffset) 8 := by
    have : withdrawalMemBytes * (idx + 1) ≤ withdrawalMemBytes * partCount m a :=
      Nat.mul_le_mul_left withdrawalMemBytes hi
    rw [Nat.mul_succ] at this
    unfold Fits at hfit_part ⊢
    unfold withdrawalAddr withdrawalMemBytes withdrawalAmountOffset at *
    omega
  have hal_amt : (withdrawalAddr m a idx + withdrawalAmountOffset) % 8 = 0 := by
    have hsa := hEnt.2.1; have hpa := hEnt.2.2.2.1
    unfold withdrawalAddr withdrawalMemBytes withdrawalAmountOffset at *
    omega
  have hea_amt_nat : withdrawalAddr m a idx + withdrawalAmountOffset < 2 ^ 64 := by
    unfold Fits at hfit_amt; omega
  have hea_amt : s3.reg 14#5 + (8#12 : BitVec 12).signExtend 64 =
      addr (withdrawalAddr m a idx + withdrawalAmountOffset) := by
    rw [hs3_a4, show (8#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 withdrawalAmountOffset from rfl]
    exact addr_add_nat _ _ hea_amt_nat
  have hamt_rd : ∀ j < 8,
      e.canRead (addr (withdrawalAddr m a idx + withdrawalAmountOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _
      (Or.inr (Or.inl (within_withdrawal_field m a hfit_part hi withdrawalAmountOffset (by decide) j hj)))
  have hamt_win : RAMWindow (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_amt hamt_rd
  have hamt_span : canReadSpan e.canRead (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) 8 = true :=
    canReadSpan_of_all _ 8 hamt_rd
  have hPre3 : (loopOff a.preset + 0x0a) % 2 = 0 ∧
      (loopOff a.preset + 0x0a) + 4 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW3 : lWord a.preset a.fork (loopOff a.preset + 0x0a) = 0x00873283#32 := lw_lp0a a.preset a.fork
  have hNR3 : isRVC (lHalf a.preset a.fork (loopOff a.preset + 0x0a)) = false := by
    cases a.preset <;> cases a.fork <;> decide
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_i_ld_off a.preset a.fork m3 s3 e.base (loopOff a.preset + 0x0a) hPre3.2 hPre3.1
      0x00873283#32 hW3 hNR3 8#12 14#5 5#5 (dec_ldAmt m3 hb3) hb3 hag3 hs3_pl hHim hs3_pc
      (withdrawalAddr m a idx + withdrawalAmountOffset) hea_amt hfit_amt hal_amt hamt_win hamt_span
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iLdAmt := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 5#5
      (read64Mem s3.mem (s3.reg 14#5 + (8#12 : BitVec 12).signExtend 64)) := by
    rw [hs4]; exact cpuStep_ld 8#12 14#5 5#5 s3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x0e) := by
    rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base (loopOff a.preset + 0x0a) 4
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
  have hs4_pl : CodePlaced a.preset a.fork e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance]
    exact hs3_pres r hr
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a3
  have hs4_a4 : s4.reg 14#5 = addr (withdrawalAddr m a idx) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a4
  have hs4_a5 : s4.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a5
  have hs4_a6 : s4.reg 16#5 = BitVec.ofNat 64 acc := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a6
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (entryAmount m a idx) := by
    rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hea_amt]
    have hmem3 : s3.mem = m := funext hs3_mem
    rw [hmem3]
    exact read64Mem_eq_ofNat_u64At m _ hfit_amt
  have hPre4 : (loopOff a.preset + 0x0e) % 2 = 0 ∧
      (loopOff a.preset + 0x0e) + 4 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW4 : lWord a.preset a.fork (loopOff a.preset + 0x0e) = 0x00580333#32 := lw_lp0e a.preset a.fork
  have hNR4 : isRVC (lHalf a.preset a.fork (loopOff a.preset + 0x0e)) = false := by
    cases a.preset <;> cases a.fork <;> decide
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_i_add a.preset a.fork m4 s4 e.base (loopOff a.preset + 0x0e) hPre4.2 hPre4.1 hW4 hNR4
      hb4 hag4 hs4_pl hHim hs4_pc
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iAddAcc := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = cpuPut (cpuAdvance s4 4) 6#5 (s4.reg 16#5 + s4.reg 5#5) := by
    rw [hs5]; exact cpuStep_add s4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x12) := by
    rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base (loopOff a.preset + 0x0e) 4
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
  have hs5_pl : CodePlaced a.preset a.fork e.base s5.mem := hs5_mem ▸ hs4_pl
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance]
    exact hs4_pres r hr
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
  have hs5_a2 : s5.reg 12#5 = addr a.out := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a2
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a3
  have hs5_a4 : s5.reg 14#5 = addr (withdrawalAddr m a idx) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a4
  have hs5_a5 : s5.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a5
  have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 acc := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a6
  have hs5_t1 : s5.reg 6#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) := by
    rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_a6, hs4_t0, ← BitVec.ofNat_add]
  have hPre5 : (loopOff a.preset + 0x12) % 2 = 0 ∧
      (loopOff a.preset + 0x12) + 4 ≤ presetTextBytes a.preset ∧
      (loopOff a.preset + 0x12) + 20 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW5 : lWord a.preset a.fork (loopOff a.preset + 0x12) = 0x01036a63#32 := lw_lp12 a.preset a.fork
  have hNR5 : isRVC (lHalf a.preset a.fork (loopOff a.preset + 0x12)) = false := by
    cases a.preset <;> cases a.fork <;> decide
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_bltu a.preset a.fork m5 s5 e.base (loopOff a.preset + 0x12) hPre5.2.1 hPre5.2.2 hPre5.1
      hW5 hNR5 hb5 hag5 hs5_pl hHim hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iBltuOvfl := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hamt_lt : entryAmount m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
  by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
  · have hbltu_f : ¬((s5.reg 6#5).toNat < (s5.reg 16#5).toNat) := by
      rw [hs5_t1, hs5_a6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hstep, Nat.mod_eq_of_lt hacc_lt]
      omega
    have hs6_cpu : s6 = cpuAdvance s5 4 := by
      rw [hs6, cpuStep_bltu, ite_eq_right hbltu_f]; rfl
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x16) := by
      rw [hs6_cpu]; dsimp only [cpuAdvance]; rw [hs5_pc]; exact pc_step e.base (loopOff a.preset + 0x12) 4
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
    have hs6_pl : CodePlaced a.preset a.fork e.base s6.mem := hs6_mem ▸ hs5_pl
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_cpu]; exact hs5_pres r hr
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_cpu]; exact hs5_ra
    have hs6_a2 : s6.reg 12#5 = addr a.out := by rw [hs6_cpu]; exact hs5_a2
    have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by rw [hs6_cpu]; exact hs5_a3
    have hs6_a4 : s6.reg 14#5 = addr (withdrawalAddr m a idx) := by rw [hs6_cpu]; exact hs5_a4
    have hs6_a5 : s6.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs6_cpu]; exact hs5_a5
    have hs6_t1 : s6.reg 6#5 = BitVec.ofNat 64 (acc + entryAmount m a idx) := by rw [hs6_cpu]; exact hs5_t1
    have hs6_mem_eq : ∀ p, s6.mem p = m p := fun p => by rw [hs6_mem, hs5_mem, hs4_mem]; exact hs3_mem p
    obtain ⟨mf, sf, evs6, hw6, hsf_pc, hsf_sp, hsf_pres, hacc6, hsp6, hcalls6, hlen6, hout6⟩ :=
      loop_match_ok_after6 e m a hHim rem acc idx hrem_lt m6 s6 hb6 hag6 hs6_pl hs6_mem_eq
        hs6_pc hs6_ra hs6_a2 hs6_a3 hs6_a4 hs6_a5 hs6_t1 hs6_pres (hih hstep)
    have hwalk3 : SailWalk e.canRead m3 s3 mf sf _ :=
      .step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6 hw6))
    refine ⟨mf, sf, _, hwalk3, hsf_pc, hsf_sp, hsf_pres, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hstep, ↓reduceIte, List.flatMap_cons, dataAccessesAt, hea_amt,
        List.nil_append, List.cons_append, hacc6]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hrest
      · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp6 ev hrest
    · change Contract.calls e ([_, _, _] ++ evs6) = []
      rw [calls_append, hcalls6]; simp [Contract.calls]
    · simp only [hstep, ↓reduceIte, List.length_cons, hlen6]; omega
    · exact ⟨fun _ => hout6, fun h => absurd hstep h⟩
  · have hbltu_t : (s5.reg 6#5).toNat < (s5.reg 16#5).toNat := by
      have hsum_wrap : (acc + entryAmount m a idx) % 2 ^ 64 =
          acc + entryAmount m a idx - 2 ^ 64 := by omega
      rw [hs5_t1, hs5_a6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hsum_wrap,
        Nat.mod_eq_of_lt hacc_lt]
      omega
    have hs6_cpu : s6 = { s5 with pc := s5.pc + 20#64 } := by
      rw [hs6, cpuStep_bltu, ite_eq_left hbltu_t]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (tailOvflOff a.preset) := by
      rw [hs6_cpu, hs5_pc, show (20#64 : Addr) = BitVec.ofNat 64 0x14 from rfl,
        pc_step e.base (loopOff a.preset + 0x12) 0x14]
      rfl
    have hs6_mem : ∀ p, s6.mem p = m p := fun p => by
      rw [hs6_cpu, hs5_mem, hs4_mem]; exact hs3_mem p
    obtain ⟨mf, sf, evsT, hwT, hsf_pc, hsf_sp, hsf_pres, hsf_a0, hsf_mem, haccT, hspT, hcallsT, hlenT⟩ :=
      tail_ovfl_eval e m a hAdm hHim m6 s6 hb6 hag6
        (by rw [hs6_cpu]; exact hs5_pl) hs6_mem hs6_pc
        (by rw [hs6_cpu]; exact hs5_ra) (by intro r hr; rw [hs6_cpu]; exact hs5_pres r hr)
    have hwalk3 : SailWalk e.canRead m3 s3 mf sf _ :=
      .step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6 hwT))
    refine ⟨mf, sf, _, hwalk3, hsf_pc, hsf_sp, hsf_pres, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hstep, ↓reduceIte, List.flatMap_cons, dataAccessesAt, hea_amt,
        List.append_nil, haccT]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hrest
      · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
      · exact hspT ev hrest
    · change Contract.calls e ([_, _, _] ++ evsT) = []
      rw [calls_append, hcallsT]; simp [Contract.calls]
    · simp only [hstep, ↓reduceIte, List.length_cons, hlenT]
    · exact ⟨fun h => absurd h hstep, fun _ => ⟨hsf_a0, hsf_mem⟩⟩

private theorem loop_mismatch_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (rem acc idx : Nat) (hrem_lt : rem + 1 < 2 ^ 64)
    (m3 : SailMachine) (s3 : CPU)
    (hb3 : ScalarBoard m3) (hag3 : StateAgrees e.canRead m3 s3)
    (hs3_pl : CodePlaced a.preset a.fork e.base s3.mem) (hs3_mem : ∀ p, s3.mem p = m p)
    (hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x18))
    (hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5)
    (hs3_a2 : s3.reg 12#5 = addr a.out)
    (hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a))
    (hs3_a4 : s3.reg 14#5 = addr (withdrawalAddr m a idx))
    (hs3_a5 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1))
    (hs3_a6 : s3.reg 16#5 = BitVec.ofNat 64 acc)
    (hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hih : ∀ m6 s6, ScalarBoard m6 → StateAgrees e.canRead m6 s6 →
      CodePlaced a.preset a.fork e.base s6.mem → (∀ p, s6.mem p = m p) →
      s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      s6.reg 1#5 = e.cpu.reg 1#5 → s6.reg 12#5 = addr a.out →
      s6.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) →
      s6.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) →
      s6.reg 15#5 = BitVec.ofNat 64 rem →
      s6.reg 16#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead m6 s6 mf sf evs ∧
        sf.pc = e.cpu.reg 1#5 ∧ sf.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        evs.flatMap Event.accesses =
          loopAccessesAcc m a acc (idx + 1) rem ++
            (match loopOutcome m a acc (idx + 1) rem with
             | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
             | none => []) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.calls e evs = [] ∧
        evs.length = loopSteps m a acc (idx + 1) rem +
          (match loopOutcome m a acc (idx + 1) rem with
           | some _ => 3
           | none => 2) ∧
        match loopOutcome m a acc (idx + 1) rem with
        | some total =>
          total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
          (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
        | none =>
          sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p)) :
    ∃ mf sf evs3,
      SailWalk e.canRead m3 s3 mf sf evs3 ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs3.flatMap Event.accesses =
        loopAccessesAcc m a acc (idx + 1) rem ++
          (match loopOutcome m a acc (idx + 1) rem with
           | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
           | none => []) ∧
      (∀ ev ∈ evs3, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs3 = [] ∧
      evs3.length = 3 + loopSteps m a acc (idx + 1) rem +
        (match loopOutcome m a acc (idx + 1) rem with
         | some _ => 3
         | none => 2) ∧
      match loopOutcome m a acc (idx + 1) rem with
      | some total =>
        total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p) := by
  have hPre7 : (loopOff a.preset + 0x18) % 2 = 0 ∧
      (loopOff a.preset + 0x18) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW7 : lHalf a.preset a.fork (loopOff a.preset + 0x18) = 0x0761#16 := lh_lp18 a.preset a.fork
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_c_addi a.preset a.fork m3 s3 e.base (loopOff a.preset + 0x18) hPre7.2 hPre7.1
      0x0761#16 hW7 (by decide) 24#6 14#5 (dec_caddiPtr m3 hb3) hb3 hag3 hs3_pl hHim hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCaddiPtr := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_cpu : s4 = cpuPut (cpuAdvance s3 2) 14#5 (s3.reg 14#5 + (24#6 : BitVec 6).signExtend 64) := by
    rw [hs4]; exact cpuStep_caddi 24#6 14#5 s3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1a) := by
    rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base (loopOff a.preset + 0x18) 2
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
  have hs4_pl : CodePlaced a.preset a.fork e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]
    exact hs3_pres r hr
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a3
  have hs4_a4 : s4.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by
    have hwm : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
      unfold withdrawalAddr withdrawalMemBytes; omega
    rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_a4,
      show (24#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 withdrawalMemBytes from rfl]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, hwm]
  have hs4_a5 : s4.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a5
  have hs4_a6 : s4.reg 16#5 = BitVec.ofNat 64 acc := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a6
  have hPre8 : (loopOff a.preset + 0x1a) % 2 = 0 ∧
      (loopOff a.preset + 0x1a) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW8 : lHalf a.preset a.fork (loopOff a.preset + 0x1a) = 0x17fd#16 := lh_lp1a a.preset a.fork
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_c_addi a.preset a.fork m4 s4 e.base (loopOff a.preset + 0x1a) hPre8.2 hPre8.1
      0x17fd#16 hW8 (by decide) 0x3f#6 15#5 (dec_caddiDec m4 hb4) hb4 hag4 hs4_pl hHim hs4_pc
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iCaddiDec := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 15#5 (s4.reg 15#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
    rw [hs5]; exact cpuStep_caddi 0x3f#6 15#5 s4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x1c) := by
    rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base (loopOff a.preset + 0x1a) 2
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
  have hs5_pl : CodePlaced a.preset a.fork e.base s5.mem := hs5_mem ▸ hs4_pl
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance]
    exact hs4_pres r hr
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
  have hs5_a2 : s5.reg 12#5 = addr a.out := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a2
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a3
  have hs5_a4 : s5.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a4
  have hs5_a5 : s5.reg 15#5 = BitVec.ofNat 64 rem := by
    rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_a5]
    exact bitvec_sub_one_eq rem hrem_lt
  have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 acc := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a6
  have hPre9 : (loopOff a.preset + 0x1c) % 2 = 0 ∧
      (loopOff a.preset + 0x1c) + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW9 : lHalf a.preset a.fork (loopOff a.preset + 0x1c) = 0xb7d5#16 := lh_lp1c a.preset a.fork
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_cj a.preset a.fork m5 s5 e.base (loopOff a.preset + 0x1c) hPre9.2 hPre9.1 hW9
      hb5 hag5 hs5_pl hHim hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCjLoop := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_cpu : s6 = { s5 with pc := s5.pc + ((0x7f2#11 : BitVec 11) +++ 0#1).signExtend 64 } := by
    rw [hs6]; exact cpuStep_cj s5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs6_cpu, hs5_pc]; exact pc_back_jump e.base a.preset
  have hs6_mem : ∀ p, s6.mem p = m p := fun p => by
    rw [hs6_cpu, hs5_mem, hs4_mem]; exact hs3_mem p
  have hs6_regs : s6.regs = s5.regs := by rw [hs6_cpu]
  have hs6_mem_eq : s6.mem = s5.mem := by rw [hs6_cpu]
  have hs6_pl : CodePlaced a.preset a.fork e.base s6.mem := hs6_mem_eq ▸ hs5_pl
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by simp only [CPU.reg, hs6_regs]; exact hs5_ra
  have hs6_a2 : s6.reg 12#5 = addr a.out := by simp only [CPU.reg, hs6_regs]; exact hs5_a2
  have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by simp only [CPU.reg, hs6_regs]; exact hs5_a3
  have hs6_a4 : s6.reg 14#5 = addr (withdrawalAddr m a (idx + 1)) := by simp only [CPU.reg, hs6_regs]; exact hs5_a4
  have hs6_a5 : s6.reg 15#5 = BitVec.ofNat 64 rem := by simp only [CPU.reg, hs6_regs]; exact hs5_a5
  have hs6_a6 : s6.reg 16#5 = BitVec.ofNat 64 acc := by simp only [CPU.reg, hs6_regs]; exact hs5_a6
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; simp only [CPU.reg, hs6_regs]; exact hs5_pres r hr
  obtain ⟨mf, sf, evsR, hwR, hsf_pc, hsf_sp, hsf_pres, haccR, hspR, hcallsR, hlenR, houtR⟩ :=
    hih m6 s6 hb6 hag6 hs6_pl hs6_mem hs6_pc
      hs6_ra hs6_a2 hs6_a3 hs6_a4 hs6_a5 hs6_a6 hs6_pres
  have hwalk3 : SailWalk e.canRead m3 s3 mf sf _ :=
    .step rfl hstep4 hs4 hag4 (.step rfl hstep5 hs5 hag5 (.step rfl hstep6 hs6 hag6 hwR))
  refine ⟨mf, sf, _, hwalk3, hsf_pc, hsf_sp, hsf_pres, ?_, ?_, ?_, ?_, houtR⟩
  · simp only [List.flatMap_cons, dataAccessesAt, List.nil_append, haccR]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hrest
    · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
    · exact hspR ev hrest
  · change Contract.calls e ([_, _, _] ++ evsR) = []
    rw [calls_append, hcallsR]; simp [Contract.calls]
  · simp only [List.length_cons, hlenR]; omega

private theorem match_ite_option_congr {α : Type} {P : Prop} (d₁ d₂ : Decidable P) (x : Option α)
    (f : α → Prop) (g : Prop) :
    (match @ite _ P d₁ x none with | some v => f v | none => g) =
      (@ite _ P d₂ (match x with | some v => f v | none => g) g) := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP]
  · rw [ite_eq_right hP, ite_eq_right hP]

private theorem loop_succ_pos_wrap (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (rem1 rem acc idx : Nat) (hrem1 : rem1 = rem + 1) (hmatch : entryValidatorIndex m a idx = validatorIndexVal m a)
    (mL m1 m2 m3 mf : SailMachine) (sL s1 s2 s3 sf : CPU)
    (evs3 : List Event)
    (hstep1 : stepScalar.run mL = .ok (some iCbeqzExit) m1)
    (hs1 : s1 = cpuStep sL iCbeqzExit) (hag1 : StateAgrees e.canRead m1 s1)
    (hstep2 : stepScalar.run m1 = .ok (some iLdIdx) m2)
    (hs2 : s2 = cpuStep s1 iLdIdx) (hag2 : StateAgrees e.canRead m2 s2)
    (hstep3 : stepScalar.run m2 = .ok (some iBneNext) m3)
    (hs3 : s3 = cpuStep s2 iBneNext) (hag3 : StateAgrees e.canRead m3 s3)
    (hea_vi : s1.reg 14#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset))
    (hpresL : ∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hw3 : SailWalk e.canRead m3 s3 mf sf evs3)
    (hsf_pc : sf.pc = e.cpu.reg 1#5) (hsf_sp : sf.reg 2#5 = e.cpu.reg 2#5)
    (hsf_pres : ∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hacc3 : evs3.flatMap Event.accesses =
      (if acc + entryAmount m a idx < 2 ^ 64 then
         { write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 } ::
           (loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem ++
             (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
              | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
              | none => []))
       else [{ write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 }]))
    (hsp3 : ∀ ev ∈ evs3, ev.sp = e.cpu.reg 2#5)
    (hcalls3 : Contract.calls e evs3 = [])
    (hlen3 : evs3.length =
      (if acc + entryAmount m a idx < 2 ^ 64 then
         7 + loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem +
           (match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
            | some _ => 3
            | none => 2)
       else 5))
    (hout3 :
      (acc + entryAmount m a idx < 2 ^ 64 →
         match loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
         | some total =>
           total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
           (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
         | none => sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p)) ∧
      (¬(acc + entryAmount m a idx < 2 ^ 64) →
         sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p))) :
    ∃ mf' sf' evs,
      SailWalk e.canRead mL sL mf' sf' evs ∧
      sf'.pc = e.cpu.reg 1#5 ∧ sf'.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.flatMap Event.accesses =
        loopAccessesAcc m a acc idx rem1 ++
          (match loopOutcome m a acc idx rem1 with
           | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
           | none => []) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = loopSteps m a acc idx rem1 +
        (match loopOutcome m a acc idx rem1 with
         | some _ => 3
         | none => 2) ∧
      match loopOutcome m a acc idx rem1 with
      | some total =>
        total < 2 ^ 64 ∧ sf'.reg 10#5 = 0#64 ∧
        (∀ p, sf'.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf'.reg 10#5 = 4#64 ∧ (∀ p, sf'.mem p = m p) := by
  let evs : List Event :=
    [⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iCbeqzExit, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLdIdx, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBneNext, none⟩] ++ evs3
  have hwalk : SailWalk e.canRead mL sL mf sf evs :=
    .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 hw3))
  have hlo_step : loopOutcome m a acc idx rem1 =
      if acc + entryAmount m a idx < 2 ^ 64
      then loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem
      else none := by
    rw [hrem1]; simp only [loopOutcome, hmatch, ↓reduceIte]
  have hla_step : loopAccessesAcc m a acc idx rem1 =
      if acc + entryAmount m a idx < 2 ^ 64
      then [{ write := false, address := addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), bytes := 8 },
            { write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 }] ++
           loopAccessesAcc m a (acc + entryAmount m a idx) (idx + 1) rem
      else [{ write := false, address := addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), bytes := 8 },
            { write := false, address := addr (withdrawalAddr m a idx + withdrawalAmountOffset), bytes := 8 }] := by
    rw [hrem1]; simp only [loopAccessesAcc, hmatch, ↓reduceIte]
  have hls_step : loopSteps m a acc idx rem1 =
      if acc + entryAmount m a idx < 2 ^ 64
      then 10 + loopSteps m a (acc + entryAmount m a idx) (idx + 1) rem
      else 6 := by
    rw [hrem1]; simp only [loopSteps, hmatch, ↓reduceIte]
  have h_acc : evs.flatMap Event.accesses =
      loopAccessesAcc m a acc idx rem1 ++
        (match loopOutcome m a acc idx rem1 with
         | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
         | none => []) := by
    simp only [evs, List.flatMap_cons, dataAccessesAt, hea_vi, List.nil_append, List.cons_append, hacc3]
    by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
    · simp only [hlo_step, hla_step, hstep, ↓reduceIte, List.cons_append, List.nil_append]
    · simp only [hlo_step, hla_step, hstep, ↓reduceIte, List.append_nil]
  have h_sp : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    simp only [evs, List.cons_append, List.nil_append, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hrest
    · exact hpresL 2 (by simp [lp64dPreservedRegs])
    · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
    · exact hsp3 ev hrest
  have h_calls : Contract.calls e evs = [] := by
    dsimp only [evs]; rw [calls_append, hcalls3]; rfl
  have h_len : evs.length = loopSteps m a acc idx rem1 +
      (match loopOutcome m a acc idx rem1 with | some _ => 3 | none => 2) := by
    simp only [evs, List.cons_append, List.nil_append, List.length_cons, hlen3]
    have hadd37 : ∀ x y : Nat, (7 + x + y) + 1 + 1 + 1 = 10 + x + y := fun x y => by omega
    by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
    · simp only [hlo_step, hls_step, hstep, ↓reduceIte]; exact hadd37 _ _
    · simp only [hlo_step, hls_step, hstep, ↓reduceIte]
  have h_out : match loopOutcome m a acc idx rem1 with
      | some total => total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
          (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none => sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p) := by
    by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
    · have hlo1 : loopOutcome m a acc idx rem1 =
          loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem := by
        simp only [hlo_step, hstep, ↓reduceIte]
      rw [hlo1]
      exact hout3.1 hstep
    · have hlo1 : loopOutcome m a acc idx rem1 = none := by
        simp only [hlo_step, hstep, ↓reduceIte]
      rw [hlo1]
      exact hout3.2 hstep
  exact ⟨mf, sf, evs, hwalk, hsf_pc, hsf_sp, hsf_pres, h_acc, h_sp, h_calls, h_len, h_out⟩

private theorem loop_succ_neg_wrap (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (rem acc idx : Nat) (hmatch : entryValidatorIndex m a idx ≠ validatorIndexVal m a)
    (mL m1 m2 m3 mf : SailMachine) (sL s1 s2 s3 sf : CPU)
    (evs3 : List Event)
    (hstep1 : stepScalar.run mL = .ok (some iCbeqzExit) m1)
    (hs1 : s1 = cpuStep sL iCbeqzExit) (hag1 : StateAgrees e.canRead m1 s1)
    (hstep2 : stepScalar.run m1 = .ok (some iLdIdx) m2)
    (hs2 : s2 = cpuStep s1 iLdIdx) (hag2 : StateAgrees e.canRead m2 s2)
    (hstep3 : stepScalar.run m2 = .ok (some iBneNext) m3)
    (hs3 : s3 = cpuStep s2 iBneNext) (hag3 : StateAgrees e.canRead m3 s3)
    (hea_vi : s1.reg 14#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset))
    (hpresL : ∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hw3 : SailWalk e.canRead m3 s3 mf sf evs3)
    (hsf_pc : sf.pc = e.cpu.reg 1#5) (hsf_sp : sf.reg 2#5 = e.cpu.reg 2#5)
    (hsf_pres : ∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hacc3 : evs3.flatMap Event.accesses =
      loopAccessesAcc m a acc (idx + 1) rem ++
        (match loopOutcome m a acc (idx + 1) rem with
         | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
         | none => []))
    (hsp3 : ∀ ev ∈ evs3, ev.sp = e.cpu.reg 2#5)
    (hcalls3 : Contract.calls e evs3 = [])
    (hlen3 : evs3.length = 3 + loopSteps m a acc (idx + 1) rem +
      (match loopOutcome m a acc (idx + 1) rem with
       | some _ => 3
       | none => 2))
    (hout3 : match loopOutcome m a acc (idx + 1) rem with
      | some total =>
        total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p)) :
    ∃ mf' sf' evs,
      SailWalk e.canRead mL sL mf' sf' evs ∧
      sf'.pc = e.cpu.reg 1#5 ∧ sf'.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.flatMap Event.accesses =
        loopAccessesAcc m a acc idx (rem + 1) ++
          (match loopOutcome m a acc idx (rem + 1) with
           | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
           | none => []) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = loopSteps m a acc idx (rem + 1) +
        (match loopOutcome m a acc idx (rem + 1) with
         | some _ => 3
         | none => 2) ∧
      match loopOutcome m a acc idx (rem + 1) with
      | some total =>
        total < 2 ^ 64 ∧ sf'.reg 10#5 = 0#64 ∧
        (∀ p, sf'.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf'.reg 10#5 = 4#64 ∧ (∀ p, sf'.mem p = m p) := by
  have hwalk : SailWalk e.canRead mL sL mf sf _ :=
    .step rfl hstep1 hs1 hag1 (.step rfl hstep2 hs2 hag2 (.step rfl hstep3 hs3 hag3 hw3))
  refine ⟨mf, sf, _, hwalk, hsf_pc, hsf_sp, hsf_pres, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [loopOutcome, loopAccessesAcc, hmatch, ↓reduceIte,
      List.flatMap_cons, dataAccessesAt, hea_vi, List.nil_append, List.cons_append, hacc3]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hrest
    · exact hpresL 2 (by simp [lp64dPreservedRegs])
    · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
    · exact hsp3 ev hrest
  · change Contract.calls e ([_, _, _] ++ evs3) = []
    rw [calls_append, hcalls3]; rfl
  · simp only [loopOutcome, loopSteps, hmatch, ↓reduceIte, List.length_cons, hlen3]
    omega
  · simp only [loopOutcome, hmatch, ↓reduceIte]; exact hout3

private theorem loop_succ_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q)
    (rem : Nat)
    (ih : ∀ acc idx mL sL, idx + rem = partCount m a → acc < 2 ^ 64 →
      ScalarBoard mL → StateAgrees e.canRead mL sL →
      CodePlaced a.preset a.fork e.base sL.mem → (∀ p, sL.mem p = m p) →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 1#5 = e.cpu.reg 1#5 → sL.reg 12#5 = addr a.out →
      sL.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) →
      sL.reg 14#5 = addr (withdrawalAddr m a idx) →
      sL.reg 15#5 = BitVec.ofNat 64 rem →
      sL.reg 16#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead mL sL mf sf evs ∧
        sf.pc = e.cpu.reg 1#5 ∧ sf.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        evs.flatMap Event.accesses =
          loopAccessesAcc m a acc idx rem ++
            (match loopOutcome m a acc idx rem with
             | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
             | none => []) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.calls e evs = [] ∧
        evs.length = loopSteps m a acc idx rem +
          (match loopOutcome m a acc idx rem with
           | some _ => 3
           | none => 2) ∧
        match loopOutcome m a acc idx rem with
        | some total =>
          total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
          (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
        | none =>
          sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p))
    (acc idx : Nat) (mL : SailMachine) (sL : CPU)
    (hsum : idx + (rem + 1) = partCount m a) (hacc_lt : acc < 2 ^ 64)
    (hbL : ScalarBoard mL) (hagL : StateAgrees e.canRead mL sL)
    (hplL : CodePlaced a.preset a.fork e.base sL.mem) (hmemL : ∀ p, sL.mem p = m p)
    (hpcL : sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hraL : sL.reg 1#5 = e.cpu.reg 1#5) (ha2L : sL.reg 12#5 = addr a.out)
    (ha3L : sL.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a))
    (ha4L : sL.reg 14#5 = addr (withdrawalAddr m a idx))
    (ha5L : sL.reg 15#5 = BitVec.ofNat 64 (rem + 1))
    (ha6L : sL.reg 16#5 = BitVec.ofNat 64 acc)
    (hpresL : ∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead mL sL mf sf evs ∧
      sf.pc = e.cpu.reg 1#5 ∧ sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.flatMap Event.accesses =
        loopAccessesAcc m a acc idx (rem + 1) ++
          (match loopOutcome m a acc idx (rem + 1) with
           | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
           | none => []) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.calls e evs = [] ∧
      evs.length = loopSteps m a acc idx (rem + 1) +
        (match loopOutcome m a acc idx (rem + 1) with
         | some _ => 3
         | none => 2) ∧
      match loopOutcome m a acc idx (rem + 1) with
      | some total =>
        total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p) := by
  have hi : idx < partCount m a := by omega
  have hfit_part : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a) := hEnt.2.2.2.2.2.1
  have hcnt_lt : partCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hrem_lt : rem + 1 < 2 ^ 64 := by omega
  have hPre0 : loopOff a.preset % 2 = 0 ∧ loopOff a.preset + 2 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW0 : lHalf a.preset a.fork (loopOff a.preset) = 0xcf99#16 := lh_lp00 a.preset a.fork
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_cbeqz a.preset a.fork mL sL e.base (loopOff a.preset) hPre0.2 hPre0.1 hW0
      hbL hagL hplL hHim hpcL
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep sL iCbeqzExit := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hnz : sL.reg 15#5 ≠ 0#64 := by
    intro h; rw [ha5L] at h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    change rem + 1 = 0 at ht; omega
  have hs1_cpu : s1 = cpuAdvance sL 2 := by
    rw [hs1, cpuStep_cbeqz, ite_eq_right hnz]; rfl
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 2) := by
    rw [hs1_cpu]; dsimp only [cpuAdvance]; rw [hpcL]; exact pc_step e.base (loopOff a.preset) 2
  have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset a.fork e.base s1.mem := hs1_mem ▸ hplL
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_cpu]; exact hpresL r hr
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_cpu]; exact hraL
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [hs1_cpu]; exact ha2L
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by rw [hs1_cpu]; exact ha3L
  have hs1_a4 : s1.reg 14#5 = addr (withdrawalAddr m a idx) := by rw [hs1_cpu]; exact ha4L
  have hs1_a5 : s1.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs1_cpu]; exact ha5L
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 acc := by rw [hs1_cpu]; exact ha6L
  have hfit_vi : Fits (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) 8 := by
    have : withdrawalMemBytes * (idx + 1) ≤ withdrawalMemBytes * partCount m a :=
      Nat.mul_le_mul_left withdrawalMemBytes hi
    rw [Nat.mul_succ] at this
    unfold Fits at hfit_part ⊢
    unfold withdrawalAddr withdrawalMemBytes withdrawalValidatorIndexOffset at *
    omega
  have hal_vi : (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) % 8 = 0 := by
    have hsa := hEnt.2.1; have hpa := hEnt.2.2.2.1
    unfold withdrawalAddr withdrawalMemBytes withdrawalValidatorIndexOffset at *
    omega
  have hea_vi_nat : withdrawalAddr m a idx + withdrawalValidatorIndexOffset < 2 ^ 64 := by
    unfold Fits at hfit_vi; omega
  have hea_vi : s1.reg 14#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) := by
    rw [hs1_a4, show (0#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 withdrawalValidatorIndexOffset from rfl]
    exact addr_add_nat _ _ hea_vi_nat
  have hvi_rd : ∀ j < 8,
      e.canRead (addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _
      (Or.inr (Or.inl (within_withdrawal_field m a hfit_part hi withdrawalValidatorIndexOffset (by decide) j hj)))
  have hvi_win : RAMWindow (addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_vi hvi_rd
  have hvi_span : canReadSpan e.canRead (addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset)) 8 = true :=
    canReadSpan_of_all _ 8 hvi_rd
  have hPre1 : (loopOff a.preset + 2) % 2 = 0 ∧ (loopOff a.preset + 2) + 4 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW1 : lWord a.preset a.fork (loopOff a.preset + 2) = 0x00073283#32 := lw_lp02 a.preset a.fork
  have hNR1 : isRVC (lHalf a.preset a.fork (loopOff a.preset + 2)) = false := by
    cases a.preset <;> cases a.fork <;> decide
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_i_ld_off a.preset a.fork m1 s1 e.base (loopOff a.preset + 2) hPre1.2 hPre1.1
      0x00073283#32 hW1 hNR1 0#12 14#5 5#5 (dec_ldIdx m1 hb1) hb1 hag1 hs1_pl hHim hs1_pc
      (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) hea_vi hfit_vi hal_vi hvi_win hvi_span
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLdIdx := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 5#5
      (read64Mem s1.mem (s1.reg 14#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [hs2]; exact cpuStep_ld 0#12 14#5 5#5 s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 6) := by
    rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base (loopOff a.preset + 2) 4
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
  have hs2_pl : CodePlaced a.preset a.fork e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance]
    exact hs1_pres r hr
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
  have hs2_a2 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a2
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a3
  have hs2_a4 : s2.reg 14#5 = addr (withdrawalAddr m a idx) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a4
  have hs2_a5 : s2.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a5
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 acc := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a6
  have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 (entryValidatorIndex m a idx) := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hea_vi]
    have hmem1 : s1.mem = m := funext (fun p => by rw [hs1_mem]; exact hmemL p)
    rw [hmem1]
    exact read64Mem_eq_ofNat_u64At m _ hfit_vi
  have hPre2 : (loopOff a.preset + 6) % 2 = 0 ∧ (loopOff a.preset + 6) + 4 ≤ presetTextBytes a.preset := by
    cases a.preset <;> decide
  have hW2 : lWord a.preset a.fork (loopOff a.preset + 6) = 0x00d29963#32 := lw_lp06 a.preset a.fork
  have hNR2 : isRVC (lHalf a.preset a.fork (loopOff a.preset + 6)) = false := by
    cases a.preset <;> cases a.fork <;> decide
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_bne a.preset a.fork m2 s2 e.base (loopOff a.preset + 6) hPre2.2 hPre2.1 hW2 hNR2
      hb2 hag2 hs2_pl hHim hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 iBneNext := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hvi_lt : validatorIndexVal m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hevi_lt : entryValidatorIndex m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hcmp_iff : s2.reg 5#5 = s2.reg 13#5 ↔ entryValidatorIndex m a idx = validatorIndexVal m a := by
    rw [hs2_t0, hs2_a3]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevi_lt, Nat.mod_eq_of_lt hvi_lt] at ht
      exact ht
    · intro h; rw [h]
  by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
  · have hne_f : ¬(s2.reg 5#5 ≠ s2.reg 13#5) := fun h => h (hcmp_iff.mpr hmatch)
    have hs3_cpu : s3 = cpuAdvance s2 4 := by
      rw [hs3, cpuStep_bne, ite_eq_right hne_f]; rfl
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x0a) := by
      rw [hs3_cpu]; dsimp only [cpuAdvance]; rw [hs2_pc]; exact pc_step e.base (loopOff a.preset + 6) 4
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
    have hs3_pl : CodePlaced a.preset a.fork e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_cpu]; exact hs2_pres r hr
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_cpu]; exact hs2_ra
    have hs3_a2 : s3.reg 12#5 = addr a.out := by rw [hs3_cpu]; exact hs2_a2
    have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by rw [hs3_cpu]; exact hs2_a3
    have hs3_a4 : s3.reg 14#5 = addr (withdrawalAddr m a idx) := by rw [hs3_cpu]; exact hs2_a4
    have hs3_a5 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs3_cpu]; exact hs2_a5
    have hs3_a6 : s3.reg 16#5 = BitVec.ofNat 64 acc := by rw [hs3_cpu]; exact hs2_a6
    have hs3_mem_eq : ∀ p, s3.mem p = m p := fun p => by rw [hs3_mem, hs2_mem, hs1_mem]; exact hmemL p
    obtain ⟨mf, sf, evs3, hw3, hsf_pc, hsf_sp, hsf_pres, hacc3, hsp3, hcalls3, hlen3, hout3⟩ :=
      loop_match_eval e m a hEnt hAdm hRamAll hHim hApart rem acc idx hi hrem_lt hacc_lt hfit_part
        m3 s3 hb3 hag3 hs3_pl hs3_mem_eq hs3_pc hs3_ra hs3_a2 hs3_a3 hs3_a4 hs3_a5 hs3_a6 hs3_pres
        (fun hstep m10 s10 hb10 hag10 hpl10 hmem10 hpc10 hra10 ha210 ha310 ha410 ha510 ha610 hpres10 =>
          ih (acc + entryAmount m a idx) (idx + 1) m10 s10 (by omega) hstep hb10 hag10
            hpl10 hmem10 hpc10 hra10 ha210 ha310 ha410 ha510 ha610 hpres10)
    exact loop_succ_pos_wrap e m a (rem + 1) rem acc idx rfl hmatch mL m1 m2 m3 mf sL s1 s2 s3 sf evs3
      hstep1 hs1 hag1 hstep2 hs2 hag2 hstep3 hs3 hag3 hea_vi hpresL hs1_pres hs2_pres
      hw3 hsf_pc hsf_sp hsf_pres hacc3 hsp3 hcalls3 hlen3 hout3
  · have hne_t : s2.reg 5#5 ≠ s2.reg 13#5 := fun h => hmatch (hcmp_iff.mp h)
    have hs3_cpu : s3 = { s2 with pc := s2.pc + 18#64 } := by
      rw [hs3, cpuStep_bne, ite_eq_left hne_t]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 0x18) := by
      rw [hs3_cpu, hs2_pc, show (18#64 : Addr) = BitVec.ofNat 64 0x12 from rfl,
        pc_step e.base (loopOff a.preset + 6) 0x12]
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]
    have hs3_pl : CodePlaced a.preset a.fork e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_cpu]; exact hs2_pres r hr
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_cpu]; exact hs2_ra
    have hs3_a2 : s3.reg 12#5 = addr a.out := by rw [hs3_cpu]; exact hs2_a2
    have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by rw [hs3_cpu]; exact hs2_a3
    have hs3_a4 : s3.reg 14#5 = addr (withdrawalAddr m a idx) := by rw [hs3_cpu]; exact hs2_a4
    have hs3_a5 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs3_cpu]; exact hs2_a5
    have hs3_a6 : s3.reg 16#5 = BitVec.ofNat 64 acc := by rw [hs3_cpu]; exact hs2_a6
    have hs3_mem_eq : ∀ p, s3.mem p = m p := fun p => by rw [hs3_mem, hs2_mem, hs1_mem]; exact hmemL p
    obtain ⟨mf, sf, evs3, hw3, hsf_pc, hsf_sp, hsf_pres, hacc3, hsp3, hcalls3, hlen3, hout3⟩ :=
      loop_mismatch_eval e m a hHim rem acc idx hrem_lt m3 s3 hb3 hag3 hs3_pl hs3_mem_eq
        hs3_pc hs3_ra hs3_a2 hs3_a3 hs3_a4 hs3_a5 hs3_a6 hs3_pres
        (fun m6 s6 hb6 hag6 hpl6 hmem6 hpc6 hra6 ha26 ha36 ha46 ha56 ha66 hpres6 =>
          ih acc (idx + 1) m6 s6 (by omega) hacc_lt hb6 hag6
            hpl6 hmem6 hpc6 hra6 ha26 ha36 ha46 ha56 ha66 hpres6)
    exact loop_succ_neg_wrap e m a rem acc idx hmatch mL m1 m2 m3 mf sL s1 s2 s3 sf evs3
      hstep1 hs1 hag1 hstep2 hs2 hag2 hstep3 hs3 hag3 hea_vi hpresL hs1_pres hs2_pres
      hw3 hsf_pc hsf_sp hsf_pres hacc3 hsp3 hcalls3 hlen3 hout3


private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q) :
    ∀ rem acc idx mL sL, idx + rem = partCount m a → acc < 2 ^ 64 →
      ScalarBoard mL → StateAgrees e.canRead mL sL →
      CodePlaced a.preset a.fork e.base sL.mem → (∀ p, sL.mem p = m p) →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 1#5 = e.cpu.reg 1#5 → sL.reg 12#5 = addr a.out →
      sL.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) →
      sL.reg 14#5 = addr (withdrawalAddr m a idx) →
      sL.reg 15#5 = BitVec.ofNat 64 rem →
      sL.reg 16#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead mL sL mf sf evs ∧
        sf.pc = e.cpu.reg 1#5 ∧ sf.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        evs.flatMap Event.accesses =
          loopAccessesAcc m a acc idx rem ++
            (match loopOutcome m a acc idx rem with
             | some _ => [{ write := true, address := addr a.out, bytes := 8 }]
             | none => []) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.calls e evs = [] ∧
        evs.length = loopSteps m a acc idx rem +
          (match loopOutcome m a acc idx rem with
           | some _ => 3
           | none => 2) ∧
        match loopOutcome m a acc idx rem with
        | some total =>
          total < 2 ^ 64 ∧ sf.reg 10#5 = 0#64 ∧
          (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
        | none =>
          sf.reg 10#5 = 4#64 ∧ (∀ p, sf.mem p = m p) := by
  intro rem
  induction rem with
  | zero =>
    intro acc idx mL sL _ hacc_lt hbL hagL hplL hmemL hpcL hraL ha2L _ _ ha5L ha6L hpresL
    exact loop_zero_eval e m a hEnt hAdm hRamAll hHim hApart acc idx mL sL hacc_lt hbL hagL
      hplL hmemL hpcL hraL ha2L ha5L ha6L hpresL
  | succ rem ih =>
    intro acc idx mL sL hsum hacc_lt hbL hagL hplL hmemL hpcL hraL ha2L ha3L ha4L ha5L ha6L hpresL
    exact loop_succ_eval e m a hEnt hAdm hRamAll hHim hApart rem ih acc idx mL sL
      hsum hacc_lt hbL hagL hplL hmemL hpcL hraL ha2L ha3L ha4L ha5L ha6L hpresL

/-! ## Mainnet & Minimal Prologue Helpers -/

private theorem eval_mainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hp_eq : a.preset = .mainnet)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hBoard0 : ScalarBoard e.sail) (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hView0 : StateAgrees e.canRead e.sail e.cpu)
    (hPl0 : CodePlaced .mainnet a.fork e.base e.cpu.mem)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → ¬Within a.out 8 q) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = 11 + loopSteps m a 0 0 (partCount m a) +
        (match loopOutcome m a 0 0 (partCount m a) with | some _ => 3 | none => 2) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      match loopOutcome m a 0 0 (partCount m a) with
      | some total =>
        total < 2 ^ 64 ∧
        sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧
        (∀ p, sf.mem p = m p) := by
  have hmem0 : ∀ p, e.cpu.mem p = m p := hAdm.1.2.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    obtain ⟨_, _, _, _, _, _, hfk, hImg⟩ := hAdm.2
    rw [hAdm.1.2.pc, hImg.1]
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, GetPendingBalanceToWithdraw.argsList] using
      hAdm.1.2.argRegs 0 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.validatorIndex := by
    simpa [argsList, GetPendingBalanceToWithdraw.argsList] using
      hAdm.1.2.argRegs 1 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, GetPendingBalanceToWithdraw.argsList] using
      hAdm.1.2.argRegs 2 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have hEnt' := hEnt
  obtain ⟨_, _hsa, hfit_st, _hpa, _hpl, hfit_part, _hva, hfit_vi, _hoa, hfit_out, _, _, _⟩ := hEnt'
  -- 0x00: c.ld a3, 0(a1)
  have hvi_rd : ∀ j < 8, e.canRead (addr a.validatorIndex + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _ (Or.inr (Or.inr (within_vi a hfit_vi j hj)))
  have hvi_win : RAMWindow (addr a.validatorIndex) 8 := ramWindow_8_of_pointwise hRamAll _ hfit_vi hvi_rd
  have hvi_span : canReadSpan e.canRead (addr a.validatorIndex) 8 = true := canReadSpan_of_all _ 8 hvi_rd
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_cldValIdx .mainnet a.fork e.sail e.cpu e.base (lh_00 .mainnet a.fork)
      hBoard0 hView0 hPl0 hHim hpc0 a.validatorIndex ha1 hfit_vi _hva hvi_win hvi_span
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCldValIdx := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 11#5)) := by
    rw [hs1]; exact cpuStep_cldValIdx e.cpu
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_cpu, cpuPut_pc, cpuAdvance, hpc0]; exact pc_step e.base 0 2
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu, cpuPut_mem]; rfl
  have hs1_pl : CodePlaced .mainnet a.fork e.base s1.mem := hs1_mem ▸ hPl0
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; rfl
  have hs1_a0 : s1.reg 10#5 = addr a.state := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact ha0
  have hs1_a2 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact ha2
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), ha1]
    have hm_eq : e.cpu.mem = m := funext hmem0; rw [hm_eq]
    exact read64Mem_eq_ofNat_u64At m _ hfit_vi
  -- 0x02: lui a7, 0x29c
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_luiM a.fork m1 s1 e.base 2 (by decide) (by decide) (mw_02 a.fork)
      (by cases a.fork <;> decide) hb1 hag1 hs1_pl hHim hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iLuiM := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 17#5 0x29c000#64 := by rw [hs2]; exact cpuStep_luiM s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base 2 4
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
  have hs2_pl : CodePlaced .mainnet a.fork e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs1_pres r hr
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
  have hs2_a0 : s2.reg 10#5 = addr a.state := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a0
  have hs2_a2 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a2
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a3
  have hs2_a7 : s2.reg 17#5 = 0x29c000#64 := by rw [hs2_cpu, cpuPut_reg_eq _ (by decide)]
  -- 0x06: addi a7, a7, cntImm
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_i_addi .mainnet a.fork m2 s2 e.base 6 (by decide) (by decide)
      (cntWord .mainnet a.fork) (mw_06 a.fork) (by cases a.fork <;> decide)
      (cntImm .mainnet a.fork) 17#5 17#5 (dec_cntWord .mainnet a.fork m2 hb2)
      hb2 hag2 hs2_pl hHim hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iAddi17 (cntImm .mainnet a.fork)) := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 17#5 (s2.reg 17#5 + (cntImm .mainnet a.fork).signExtend 64) := by
    rw [hs3]; exact cpuStep_addi _ 17#5 17#5 s2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
    rw [hs3_cpu, cpuPut_pc, cpuAdvance, hs2_pc]; exact pc_step e.base 6 4
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu, cpuPut_mem]; rfl
  have hs3_pl : CodePlaced .mainnet a.fork e.base s3.mem := hs3_mem ▸ hs2_pl
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs2_pres r hr
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_ra
  have hs3_a0 : s3.reg 10#5 = addr a.state := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_a0
  have hs3_a2 : s3.reg 12#5 = addr a.out := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_a2
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_a3
  have hs3_a7 : s3.reg 17#5 = BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset .mainnet a.fork) := by
    rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hs2_a7, mainnet_cnt_imm_val]
  -- 0x0a: c.add a7, a0
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_c_add .mainnet a.fork m3 s3 e.base 0x0a (by decide) (by decide)
      0x98aa#16 (mh_0a a.fork) (by decide) 17#5 10#5 (dec_cadd17 m3 hb3)
      hb3 hag3 hs3_pl hHim hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCadd17 := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_cpu : s4 = cpuPut (cpuAdvance s3 2) 17#5 (s3.reg 17#5 + s3.reg 10#5) := by
    rw [hs4]; exact cpuStep_cadd 17#5 10#5 s3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by
    rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base 0x0a 2
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
  have hs4_pl : CodePlaced .mainnet a.fork e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs3_pres r hr
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
  have hs4_a0 : s4.reg 10#5 = addr a.state := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a0
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a3
  have hfit_cnt : Fits (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork) 8 := by
    rw [← hp_eq]; exact fits_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork)
  have hal_cnt : (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork) % 8 = 0 := by
    have h8 : pendingPartialWithdrawalsCountOffset .mainnet a.fork % 8 = 0 := by cases a.fork <;> decide
    omega
  have hs4_a7 : s4.reg 17#5 = addr (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork) := by
    rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_a7, hs3_a0]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  -- 0x0c: ld a5, 0(a7)
  have hcnt_rd : ∀ j < 8,
      e.canRead (addr (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _ (Or.inl (by
      simpa [hp_eq] using within_state_field a hfit_st
        (pendingPartialWithdrawalsCountOffset a.preset a.fork) (pending_cnt_fits a.preset a.fork) j hj))
  have hcnt_win : RAMWindow (addr (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_cnt hcnt_rd
  have hcnt_span : canReadSpan e.canRead
      (addr (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork)) 8 = true :=
    canReadSpan_of_all _ 8 hcnt_rd
  have hea_cnt : s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + pendingPartialWithdrawalsCountOffset .mainnet a.fork) := by
    rw [hs4_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_i_ld_off .mainnet a.fork m4 s4 e.base 0x0c (by decide) (by decide)
      0x0008b783#32 (mw_0c a.fork) (by cases a.fork <;> decide)
      0#12 17#5 15#5 (dec_ldCnt m4 hb4) hb4 hag4 hs4_pl hHim hs4_pc
      _ hea_cnt hfit_cnt hal_cnt hcnt_win hcnt_span
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLdCnt := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = cpuPut (cpuAdvance s4 4) 15#5
      (read64Mem s4.mem (s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [hs5]; exact cpuStep_ld 0#12 17#5 15#5 s4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
    rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base 0x0c 4
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
  have hs5_pl : CodePlaced .mainnet a.fork e.base s5.mem := hs5_mem ▸ hs4_pl
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs4_pres r hr
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
  have hs5_a0 : s5.reg 10#5 = addr a.state := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a0
  have hs5_a2 : s5.reg 12#5 = addr a.out := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a2
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a3
  have hs5_a5 : s5.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hea_cnt]
    have hm4 : s4.mem = m := funext (fun p => by rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmem0 p)
    rw [hm4, ← hp_eq]
    exact read64Mem_eq_ofNat_u64At m _ (fits_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork))
  -- 0x10: lui a7, 0x29c
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_luiM a.fork m5 s5 e.base 0x10 (by decide) (by decide) (mw_10 a.fork)
      (by cases a.fork <;> decide) hb5 hag5 hs5_pl hHim hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iLuiM := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_cpu : s6 = cpuPut (cpuAdvance s5 4) 17#5 0x29c000#64 := by rw [hs6]; exact cpuStep_luiM s5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by
    rw [hs6_cpu, cpuPut_pc, cpuAdvance, hs5_pc]; exact pc_step e.base 0x10 4
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu, cpuPut_mem]; rfl
  have hs6_pl : CodePlaced .mainnet a.fork e.base s6.mem := hs6_mem ▸ hs5_pl
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs5_pres r hr
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_ra
  have hs6_a0 : s6.reg 10#5 = addr a.state := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a0
  have hs6_a2 : s6.reg 12#5 = addr a.out := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a2
  have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a3
  have hs6_a5 : s6.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a5
  have hs6_a7 : s6.reg 17#5 = 0x29c000#64 := by rw [hs6_cpu, cpuPut_reg_eq _ (by decide)]
  -- 0x14: addi a7, a7, offImm
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_i_addi .mainnet a.fork m6 s6 e.base 0x14 (by decide) (by decide)
      (offWord .mainnet a.fork) (mw_14 a.fork) (by cases a.fork <;> decide)
      (offImm .mainnet a.fork) 17#5 17#5 (dec_offWord .mainnet a.fork m6 hb6)
      hb6 hag6 hs6_pl hHim hs6_pc
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iAddi17 (offImm .mainnet a.fork)) := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = cpuPut (cpuAdvance s6 4) 17#5 (s6.reg 17#5 + (offImm .mainnet a.fork).signExtend 64) := by
    rw [hs7]; exact cpuStep_addi _ 17#5 17#5 s6
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by
    rw [hs7_cpu, cpuPut_pc, cpuAdvance, hs6_pc]; exact pc_step e.base 0x14 4
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu, cpuPut_mem]; rfl
  have hs7_pl : CodePlaced .mainnet a.fork e.base s7.mem := hs7_mem ▸ hs6_pl
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs6_pres r hr
  have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_ra
  have hs7_a0 : s7.reg 10#5 = addr a.state := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a0
  have hs7_a2 : s7.reg 12#5 = addr a.out := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a2
  have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a3
  have hs7_a5 : s7.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a5
  have hs7_a7 : s7.reg 17#5 = BitVec.ofNat 64 (pendingPartialWithdrawalsOffset .mainnet a.fork) := by
    rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_a7, mainnet_off_imm_val]
  -- 0x18: c.add a7, a0
  obtain ⟨m8, hstep8, hb8, hag8⟩ :=
    step_c_add .mainnet a.fork m7 s7 e.base 0x18 (by decide) (by decide)
      0x98aa#16 (mh_18 a.fork) (by decide) 17#5 10#5 (dec_cadd17 m7 hb7)
      hb7 hag7 hs7_pl hHim hs7_pc
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCadd17 := ⟨_, rfl⟩
  rw [← hs8] at hag8
  have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 17#5 (s7.reg 17#5 + s7.reg 10#5) := by
    rw [hs8]; exact cpuStep_cadd 17#5 10#5 s7
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
    rw [hs8_cpu, cpuPut_pc, cpuAdvance, hs7_pc]; exact pc_step e.base 0x18 2
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu, cpuPut_mem]; rfl
  have hs8_pl : CodePlaced .mainnet a.fork e.base s8.mem := hs8_mem ▸ hs7_pl
  have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs7_pres r hr
  have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_ra
  have hs8_a0 : s8.reg 10#5 = addr a.state := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a0
  have hs8_a2 : s8.reg 12#5 = addr a.out := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a2
  have hs8_a3 : s8.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a3
  have hs8_a5 : s8.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a5
  have hfit_off : Fits (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork) 8 := by
    rw [← hp_eq]; exact fits_state_field a hfit_st _ (pending_off_fits a.preset a.fork)
  have hal_off : (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork) % 8 = 0 := by
    have h8 : pendingPartialWithdrawalsOffset .mainnet a.fork % 8 = 0 := by cases a.fork <;> decide
    omega
  have hs8_a7 : s8.reg 17#5 = addr (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork) := by
    rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hs7_a7, hs7_a0]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  -- 0x1a: ld a4, 0(a7)
  have hoff_rd : ∀ j < 8,
      e.canRead (addr (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _ (Or.inl (by
      simpa [hp_eq] using within_state_field a hfit_st
        (pendingPartialWithdrawalsOffset a.preset a.fork) (pending_off_fits a.preset a.fork) j hj))
  have hoff_win : RAMWindow (addr (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_off hoff_rd
  have hoff_span : canReadSpan e.canRead
      (addr (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork)) 8 = true :=
    canReadSpan_of_all _ 8 hoff_rd
  have hea_off : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + pendingPartialWithdrawalsOffset .mainnet a.fork) := by
    rw [hs8_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m9, hstep9, hb9, hag9⟩ :=
    step_i_ld_off .mainnet a.fork m8 s8 e.base 0x1a (by decide) (by decide)
      0x0008b703#32 (mw_1a a.fork) (by cases a.fork <;> decide)
      0#12 17#5 14#5 (dec_ldOff m8 hb8) hb8 hag8 hs8_pl hHim hs8_pc
      _ hea_off hfit_off hal_off hoff_win hoff_span
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLdOff := ⟨_, rfl⟩
  rw [← hs9] at hag9
  have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 14#5
      (read64Mem s8.mem (s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [hs9]; exact cpuStep_ld 0#12 17#5 14#5 s8
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1e := by
    rw [hs9_cpu, cpuPut_pc, cpuAdvance, hs8_pc]; exact pc_step e.base 0x1a 4
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu, cpuPut_mem]; rfl
  have hs9_pl : CodePlaced .mainnet a.fork e.base s9.mem := hs9_mem ▸ hs8_pl
  have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs8_pres r hr
  have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_ra
  have hs9_a0 : s9.reg 10#5 = addr a.state := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a0
  have hs9_a2 : s9.reg 12#5 = addr a.out := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a2
  have hs9_a3 : s9.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a3
  have hs9_a5 : s9.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a5
  have hs9_a4 : s9.reg 14#5 = BitVec.ofNat 64 (partOffset m a) := by
    rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hea_off]
    have hm8 : s8.mem = m := funext (fun p => by
      rw [hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmem0 p)
    rw [hm8, ← hp_eq]
    exact read64Mem_eq_ofNat_u64At m _ (fits_state_field a hfit_st _ (pending_off_fits a.preset a.fork))
  -- 0x1e: c.add a4, a0
  obtain ⟨m10, hstep10, hb10, hag10⟩ :=
    step_c_add .mainnet a.fork m9 s9 e.base 0x1e (by decide) (by decide)
      0x972a#16 (mh_1e a.fork) (by decide) 14#5 10#5 (dec_cadd14 m9 hb9)
      hb9 hag9 hs9_pl hHim hs9_pc
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCadd14 := ⟨_, rfl⟩
  rw [← hs10] at hag10
  have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 14#5 (s9.reg 14#5 + s9.reg 10#5) := by
    rw [hs10]; exact cpuStep_cadd 14#5 10#5 s9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by
    rw [hs10_cpu, cpuPut_pc, cpuAdvance, hs9_pc]; exact pc_step e.base 0x1e 2
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu, cpuPut_mem]; rfl
  have hs10_pl : CodePlaced .mainnet a.fork e.base s10.mem := hs10_mem ▸ hs9_pl
  have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs9_pres r hr
  have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_ra
  have hs10_a2 : s10.reg 12#5 = addr a.out := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_a2
  have hs10_a3 : s10.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_a3
  have hs10_a5 : s10.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_a5
  have hs10_a4 : s10.reg 14#5 = addr (withdrawalAddr m a 0) := by
    rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hs9_a4, hs9_a0]
    dsimp only [withdrawalAddr, addr, Lantern.Reference.addr]
    rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add, BitVec.add_comm]
  -- 0x20: c.li a6, 0
  obtain ⟨m11, hstep11, hb11, hag11⟩ :=
    step_c_li .mainnet a.fork m10 s10 e.base 0x20 (by decide) (by decide)
      0x4801#16 (mh_20 a.fork) (by decide) 0#6 16#5 (dec_cli16 m10 hb10)
      hb10 hag10 hs10_pl hHim hs10_pc
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iCli16 := ⟨_, rfl⟩
  rw [← hs11] at hag11
  have hs11_cpu : s11 = cpuPut (cpuAdvance s10 2) 16#5 0#64 := by rw [hs11]; exact cpuStep_cli 0#6 16#5 s10
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs11_cpu, cpuPut_pc, cpuAdvance, hs10_pc, hp_eq]; exact pc_step e.base 0x20 2
  have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu, cpuPut_mem]; rfl
  have hs11_mem0 : ∀ p, s11.mem p = m p := fun p => by
    rw [hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    exact hmem0 p
  have hs11_pl : CodePlaced a.preset a.fork e.base s11.mem := by
    rw [hp_eq]; exact hs11_mem ▸ hs10_pl
  have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs10_pres r hr
  have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_ra
  have hs11_a2 : s11.reg 12#5 = addr a.out := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a2
  have hs11_a3 : s11.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a3
  have hs11_a4 : s11.reg 14#5 = addr (withdrawalAddr m a 0) := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a4
  have hs11_a5 : s11.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a5
  have hs11_a6 : s11.reg 16#5 = BitVec.ofNat 64 0 := by
    rw [hs11_cpu, cpuPut_reg_eq _ (by decide)]
  obtain ⟨mf, sf, evsL, hwL, hsf_pc, hsf_sp, hsf_pres, haccL, hspL, hcallsL, hlenL, houtL⟩ :=
    loop_eval e m a hEnt hAdm hRamAll (by rwa [hp_eq]) (by rwa [hp_eq])
      (partCount m a) 0 0 m11 s11 (Nat.zero_add _) (by decide) hb11 hag11
      hs11_pl hs11_mem0 hs11_pc hs11_ra hs11_a2 hs11_a3 hs11_a4 hs11_a5 hs11_a6 hs11_pres
  have hwalk : SailWalk e.canRead e.sail e.cpu mf sf _ :=
    .step rfl hstep1 hs1 hag1
    (.step rfl hstep2 hs2 hag2
    (.step rfl hstep3 hs3 hag3
    (.step rfl hstep4 hs4 hag4
    (.step rfl hstep5 hs5 hag5
    (.step rfl hstep6 hs6 hag6
    (.step rfl hstep7 hs7 hag7
    (.step rfl hstep8 hs8 hag8
    (.step rfl hstep9 hs9 hag9
    (.step rfl hstep10 hs10 hag10
    (.step rfl hstep11 hs11 hag11 hwL))))))))))
  refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_sp, hsf_pres, houtL⟩
  · simp only [fullAccesses, List.flatMap_cons, dataAccessesAt, ha1, hea_cnt, hea_off, hp_eq,
      List.nil_append, List.cons_append, haccL]
  · simp only [List.length_cons, hlenL]; omega
  · change Contract.calls e ([_, _, _, _, _, _, _, _, _, _, _] ++ evsL) = []
    rw [calls_append, hcallsL]; simp [Contract.calls]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
    · rfl
    · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs10_pres 2 (by simp [lp64dPreservedRegs])
    · exact hspL ev hrest

private theorem eval_minimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hp_eq : a.preset = .minimal)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (hBoard0 : ScalarBoard e.sail) (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hView0 : StateAgrees e.canRead e.sail e.cpu)
    (hPl0 : CodePlaced .minimal a.fork e.base e.cpu.mem)
    (hHim : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true)
    (hApart : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → ¬Within a.out 8 q) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = 11 + loopSteps m a 0 0 (partCount m a) +
        (match loopOutcome m a 0 0 (partCount m a) with | some _ => 3 | none => 2) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      match loopOutcome m a 0 0 (partCount m a) with
      | some total =>
        total < 2 ^ 64 ∧
        sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧
        (∀ p, sf.mem p = m p) := by
  have hmem0 : ∀ p, e.cpu.mem p = m p := hAdm.1.2.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    obtain ⟨_, _, _, _, _, _, hfk, hImg⟩ := hAdm.2
    rw [hAdm.1.2.pc, hImg.1]
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, GetPendingBalanceToWithdraw.argsList] using
      hAdm.1.2.argRegs 0 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.validatorIndex := by
    simpa [argsList, GetPendingBalanceToWithdraw.argsList] using
      hAdm.1.2.argRegs 1 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, GetPendingBalanceToWithdraw.argsList] using
      hAdm.1.2.argRegs 2 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have hEnt' := hEnt
  obtain ⟨_, _hsa, hfit_st, _hpa, _hpl, hfit_part, _hva, hfit_vi, _hoa, hfit_out, _, _, _⟩ := hEnt'
  -- 0x00: c.ld a3, 0(a1)
  have hvi_rd : ∀ j < 8, e.canRead (addr a.validatorIndex + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _ (Or.inr (Or.inr (within_vi a hfit_vi j hj)))
  have hvi_win : RAMWindow (addr a.validatorIndex) 8 := ramWindow_8_of_pointwise hRamAll _ hfit_vi hvi_rd
  have hvi_span : canReadSpan e.canRead (addr a.validatorIndex) 8 = true := canReadSpan_of_all _ 8 hvi_rd
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_cldValIdx .minimal a.fork e.sail e.cpu e.base (lh_00 .minimal a.fork)
      hBoard0 hView0 hPl0 hHim hpc0 a.validatorIndex ha1 hfit_vi _hva hvi_win hvi_span
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuStep e.cpu iCldValIdx := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 11#5)) := by
    rw [hs1]; exact cpuStep_cldValIdx e.cpu
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_cpu, cpuPut_pc, cpuAdvance, hpc0]; exact pc_step e.base 0 2
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu, cpuPut_mem]; rfl
  have hs1_pl : CodePlaced .minimal a.fork e.base s1.mem := hs1_mem ▸ hPl0
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; rfl
  have hs1_a0 : s1.reg 10#5 = addr a.state := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact ha0
  have hs1_a2 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact ha2
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), ha1]
    have hm_eq : e.cpu.mem = m := funext hmem0; rw [hm_eq]
    exact read64Mem_eq_ofNat_u64At m _ hfit_vi
  -- 0x02: c.lui a7, 3
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_cluiN a.fork m1 s1 e.base 2 (by decide) (by decide) (nh_02 a.fork)
      hb1 hag1 hs1_pl hHim hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 iCluiN := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 17#5 0x3000#64 := by rw [hs2]; exact cpuStep_cluiN s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_cpu, cpuPut_pc, cpuAdvance, hs1_pc]; exact pc_step e.base 2 2
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu, cpuPut_mem]; rfl
  have hs2_pl : CodePlaced .minimal a.fork e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs1_pres r hr
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_ra
  have hs2_a0 : s2.reg 10#5 = addr a.state := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a0
  have hs2_a2 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a2
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs1_a3
  have hs2_a7 : s2.reg 17#5 = 0x3000#64 := by rw [hs2_cpu, cpuPut_reg_eq _ (by decide)]
  -- 0x04: addi a7, a7, cntImm
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_i_addi .minimal a.fork m2 s2 e.base 4 (by decide) (by decide)
      (cntWord .minimal a.fork) (nw_04 a.fork) (by cases a.fork <;> decide)
      (cntImm .minimal a.fork) 17#5 17#5 (dec_cntWord .minimal a.fork m2 hb2)
      hb2 hag2 hs2_pl hHim hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 (iAddi17 (cntImm .minimal a.fork)) := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 17#5 (s2.reg 17#5 + (cntImm .minimal a.fork).signExtend 64) := by
    rw [hs3]; exact cpuStep_addi _ 17#5 17#5 s2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs3_cpu, cpuPut_pc, cpuAdvance, hs2_pc]; exact pc_step e.base 4 4
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu, cpuPut_mem]; rfl
  have hs3_pl : CodePlaced .minimal a.fork e.base s3.mem := hs3_mem ▸ hs2_pl
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs2_pres r hr
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_ra
  have hs3_a0 : s3.reg 10#5 = addr a.state := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_a0
  have hs3_a2 : s3.reg 12#5 = addr a.out := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_a2
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs2_a3
  have hs3_a7 : s3.reg 17#5 = BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset .minimal a.fork) := by
    rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hs2_a7, minimal_cnt_imm_val]
  -- 0x08: c.add a7, a0
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_c_add .minimal a.fork m3 s3 e.base 8 (by decide) (by decide)
      0x98aa#16 (nh_08 a.fork) (by decide) 17#5 10#5 (dec_cadd17 m3 hb3)
      hb3 hag3 hs3_pl hHim hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 iCadd17 := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_cpu : s4 = cpuPut (cpuAdvance s3 2) 17#5 (s3.reg 17#5 + s3.reg 10#5) := by
    rw [hs4]; exact cpuStep_cadd 17#5 10#5 s3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0a := by
    rw [hs4_cpu, cpuPut_pc, cpuAdvance, hs3_pc]; exact pc_step e.base 8 2
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu, cpuPut_mem]; rfl
  have hs4_pl : CodePlaced .minimal a.fork e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs3_pres r hr
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_ra
  have hs4_a0 : s4.reg 10#5 = addr a.state := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a0
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs3_a3
  have hfit_cnt : Fits (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork) 8 := by
    rw [← hp_eq]; exact fits_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork)
  have hal_cnt : (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork) % 8 = 0 := by
    have h8 : pendingPartialWithdrawalsCountOffset .minimal a.fork % 8 = 0 := by cases a.fork <;> decide
    omega
  have hs4_a7 : s4.reg 17#5 = addr (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork) := by
    rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_a7, hs3_a0]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  -- 0x0a: ld a5, 0(a7)
  have hcnt_rd : ∀ j < 8,
      e.canRead (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _ (Or.inl (by
      simpa [hp_eq] using within_state_field a hfit_st
        (pendingPartialWithdrawalsCountOffset a.preset a.fork) (pending_cnt_fits a.preset a.fork) j hj))
  have hcnt_win : RAMWindow (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_cnt hcnt_rd
  have hcnt_span : canReadSpan e.canRead
      (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork)) 8 = true :=
    canReadSpan_of_all _ 8 hcnt_rd
  have hea_cnt : s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + pendingPartialWithdrawalsCountOffset .minimal a.fork) := by
    rw [hs4_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_i_ld_off .minimal a.fork m4 s4 e.base 0x0a (by decide) (by decide)
      0x0008b783#32 (nw_0a a.fork) (by cases a.fork <;> decide)
      0#12 17#5 15#5 (dec_ldCnt m4 hb4) hb4 hag4 hs4_pl hHim hs4_pc
      _ hea_cnt hfit_cnt hal_cnt hcnt_win hcnt_span
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 iLdCnt := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = cpuPut (cpuAdvance s4 4) 15#5
      (read64Mem s4.mem (s4.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [hs5]; exact cpuStep_ld 0#12 17#5 15#5 s4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by
    rw [hs5_cpu, cpuPut_pc, cpuAdvance, hs4_pc]; exact pc_step e.base 0x0a 4
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu, cpuPut_mem]; rfl
  have hs5_pl : CodePlaced .minimal a.fork e.base s5.mem := hs5_mem ▸ hs4_pl
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs4_pres r hr
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_ra
  have hs5_a0 : s5.reg 10#5 = addr a.state := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a0
  have hs5_a2 : s5.reg 12#5 = addr a.out := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a2
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs4_a3
  have hs5_a5 : s5.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hea_cnt]
    have hm4 : s4.mem = m := funext (fun p => by rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmem0 p)
    rw [hm4, ← hp_eq]
    exact read64Mem_eq_ofNat_u64At m _ (fits_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork))
  -- 0x0e: c.lui a7, 3
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_cluiN a.fork m5 s5 e.base 0x0e (by decide) (by decide) (nh_0e a.fork)
      hb5 hag5 hs5_pl hHim hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 iCluiN := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_cpu : s6 = cpuPut (cpuAdvance s5 2) 17#5 0x3000#64 := by rw [hs6]; exact cpuStep_cluiN s5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x10 := by
    rw [hs6_cpu, cpuPut_pc, cpuAdvance, hs5_pc]; exact pc_step e.base 0x0e 2
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu, cpuPut_mem]; rfl
  have hs6_pl : CodePlaced .minimal a.fork e.base s6.mem := hs6_mem ▸ hs5_pl
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs5_pres r hr
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_ra
  have hs6_a0 : s6.reg 10#5 = addr a.state := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a0
  have hs6_a2 : s6.reg 12#5 = addr a.out := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a2
  have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a3
  have hs6_a5 : s6.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs5_a5
  have hs6_a7 : s6.reg 17#5 = 0x3000#64 := by rw [hs6_cpu, cpuPut_reg_eq _ (by decide)]
  -- 0x10: addi a7, a7, offImm
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_i_addi .minimal a.fork m6 s6 e.base 0x10 (by decide) (by decide)
      (offWord .minimal a.fork) (nw_10 a.fork) (by cases a.fork <;> decide)
      (offImm .minimal a.fork) 17#5 17#5 (dec_offWord .minimal a.fork m6 hb6)
      hb6 hag6 hs6_pl hHim hs6_pc
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 (iAddi17 (offImm .minimal a.fork)) := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = cpuPut (cpuAdvance s6 4) 17#5 (s6.reg 17#5 + (offImm .minimal a.fork).signExtend 64) := by
    rw [hs7]; exact cpuStep_addi _ 17#5 17#5 s6
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by
    rw [hs7_cpu, cpuPut_pc, cpuAdvance, hs6_pc]; exact pc_step e.base 0x10 4
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu, cpuPut_mem]; rfl
  have hs7_pl : CodePlaced .minimal a.fork e.base s7.mem := hs7_mem ▸ hs6_pl
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs6_pres r hr
  have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_ra
  have hs7_a0 : s7.reg 10#5 = addr a.state := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a0
  have hs7_a2 : s7.reg 12#5 = addr a.out := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a2
  have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a3
  have hs7_a5 : s7.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs6_a5
  have hs7_a7 : s7.reg 17#5 = BitVec.ofNat 64 (pendingPartialWithdrawalsOffset .minimal a.fork) := by
    rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hs6_a7, minimal_off_imm_val]
  -- 0x14: c.add a7, a0
  obtain ⟨m8, hstep8, hb8, hag8⟩ :=
    step_c_add .minimal a.fork m7 s7 e.base 0x14 (by decide) (by decide)
      0x98aa#16 (nh_14 a.fork) (by decide) 17#5 10#5 (dec_cadd17 m7 hb7)
      hb7 hag7 hs7_pl hHim hs7_pc
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 iCadd17 := ⟨_, rfl⟩
  rw [← hs8] at hag8
  have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 17#5 (s7.reg 17#5 + s7.reg 10#5) := by
    rw [hs8]; exact cpuStep_cadd 17#5 10#5 s7
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x16 := by
    rw [hs8_cpu, cpuPut_pc, cpuAdvance, hs7_pc]; exact pc_step e.base 0x14 2
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu, cpuPut_mem]; rfl
  have hs8_pl : CodePlaced .minimal a.fork e.base s8.mem := hs8_mem ▸ hs7_pl
  have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2, cpuAdvance]; exact hs7_pres r hr
  have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_ra
  have hs8_a0 : s8.reg 10#5 = addr a.state := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a0
  have hs8_a2 : s8.reg 12#5 = addr a.out := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a2
  have hs8_a3 : s8.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a3
  have hs8_a5 : s8.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs7_a5
  have hfit_off : Fits (a.state + pendingPartialWithdrawalsOffset .minimal a.fork) 8 := by
    rw [← hp_eq]; exact fits_state_field a hfit_st _ (pending_off_fits a.preset a.fork)
  have hal_off : (a.state + pendingPartialWithdrawalsOffset .minimal a.fork) % 8 = 0 := by
    have h8 : pendingPartialWithdrawalsOffset .minimal a.fork % 8 = 0 := by cases a.fork <;> decide
    omega
  have hs8_a7 : s8.reg 17#5 = addr (a.state + pendingPartialWithdrawalsOffset .minimal a.fork) := by
    rw [hs8_cpu, cpuPut_reg_eq _ (by decide), hs7_a7, hs7_a0]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  -- 0x16: ld a4, 0(a7)
  have hoff_rd : ∀ j < 8,
      e.canRead (addr (a.state + pendingPartialWithdrawalsOffset .minimal a.fork) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.1.2.readPerm _ (Or.inl (by
      simpa [hp_eq] using within_state_field a hfit_st
        (pendingPartialWithdrawalsOffset a.preset a.fork) (pending_off_fits a.preset a.fork) j hj))
  have hoff_win : RAMWindow (addr (a.state + pendingPartialWithdrawalsOffset .minimal a.fork)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_off hoff_rd
  have hoff_span : canReadSpan e.canRead
      (addr (a.state + pendingPartialWithdrawalsOffset .minimal a.fork)) 8 = true :=
    canReadSpan_of_all _ 8 hoff_rd
  have hea_off : s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + pendingPartialWithdrawalsOffset .minimal a.fork) := by
    rw [hs8_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m9, hstep9, hb9, hag9⟩ :=
    step_i_ld_off .minimal a.fork m8 s8 e.base 0x16 (by decide) (by decide)
      0x0008b703#32 (nw_16 a.fork) (by cases a.fork <;> decide)
      0#12 17#5 14#5 (dec_ldOff m8 hb8) hb8 hag8 hs8_pl hHim hs8_pc
      _ hea_off hfit_off hal_off hoff_win hoff_span
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 iLdOff := ⟨_, rfl⟩
  rw [← hs9] at hag9
  have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 14#5
      (read64Mem s8.mem (s8.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [hs9]; exact cpuStep_ld 0#12 17#5 14#5 s8
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1a := by
    rw [hs9_cpu, cpuPut_pc, cpuAdvance, hs8_pc]; exact pc_step e.base 0x16 4
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu, cpuPut_mem]; rfl
  have hs9_pl : CodePlaced .minimal a.fork e.base s9.mem := hs9_mem ▸ hs8_pl
  have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs8_pres r hr
  have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_ra
  have hs9_a0 : s9.reg 10#5 = addr a.state := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a0
  have hs9_a2 : s9.reg 12#5 = addr a.out := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a2
  have hs9_a3 : s9.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a3
  have hs9_a5 : s9.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs8_a5
  have hs9_a4 : s9.reg 14#5 = BitVec.ofNat 64 (partOffset m a) := by
    rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hea_off]
    have hm8 : s8.mem = m := funext (fun p => by
      rw [hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hmem0 p)
    rw [hm8, ← hp_eq]
    exact read64Mem_eq_ofNat_u64At m _ (fits_state_field a hfit_st _ (pending_off_fits a.preset a.fork))
  -- 0x1a: c.add a4, a0
  obtain ⟨m10, hstep10, hb10, hag10⟩ :=
    step_c_add .minimal a.fork m9 s9 e.base 0x1a (by decide) (by decide)
      0x972a#16 (nh_1a a.fork) (by decide) 14#5 10#5 (dec_cadd14 m9 hb9)
      hb9 hag9 hs9_pl hHim hs9_pc
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 iCadd14 := ⟨_, rfl⟩
  rw [← hs10] at hag10
  have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 14#5 (s9.reg 14#5 + s9.reg 10#5) := by
    rw [hs10]; exact cpuStep_cadd 14#5 10#5 s9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x1c := by
    rw [hs10_cpu, cpuPut_pc, cpuAdvance, hs9_pc]; exact pc_step e.base 0x1a 2
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu, cpuPut_mem]; rfl
  have hs10_pl : CodePlaced .minimal a.fork e.base s10.mem := hs10_mem ▸ hs9_pl
  have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.1, cpuAdvance]; exact hs9_pres r hr
  have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_ra
  have hs10_a2 : s10.reg 12#5 = addr a.out := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_a2
  have hs10_a3 : s10.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_a3
  have hs10_a5 : s10.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs9_a5
  have hs10_a4 : s10.reg 14#5 = addr (withdrawalAddr m a 0) := by
    rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hs9_a4, hs9_a0]
    dsimp only [withdrawalAddr, addr, Lantern.Reference.addr]
    rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add, BitVec.add_comm]
  -- 0x1c: c.li a6, 0
  obtain ⟨m11, hstep11, hb11, hag11⟩ :=
    step_c_li .minimal a.fork m10 s10 e.base 0x1c (by decide) (by decide)
      0x4801#16 (nh_1c a.fork) (by decide) 0#6 16#5 (dec_cli16 m10 hb10)
      hb10 hag10 hs10_pl hHim hs10_pc
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cpuStep s10 iCli16 := ⟨_, rfl⟩
  rw [← hs11] at hag11
  have hs11_cpu : s11 = cpuPut (cpuAdvance s10 2) 16#5 0#64 := by rw [hs11]; exact cpuStep_cli 0#6 16#5 s10
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs11_cpu, cpuPut_pc, cpuAdvance, hs10_pc, hp_eq]; exact pc_step e.base 0x1c 2
  have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu, cpuPut_mem]; rfl
  have hs11_mem0 : ∀ p, s11.mem p = m p := fun p => by
    rw [hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    exact hmem0 p
  have hs11_pl : CodePlaced a.preset a.fork e.base s11.mem := by
    rw [hp_eq]; exact hs11_mem ▸ hs10_pl
  have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne := lp64d_preserved_ne hr
    rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance]; exact hs10_pres r hr
  have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_ra
  have hs11_a2 : s11.reg 12#5 = addr a.out := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a2
  have hs11_a3 : s11.reg 13#5 = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a3
  have hs11_a4 : s11.reg 14#5 = addr (withdrawalAddr m a 0) := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a4
  have hs11_a5 : s11.reg 15#5 = BitVec.ofNat 64 (partCount m a) := by
    rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance]; exact hs10_a5
  have hs11_a6 : s11.reg 16#5 = BitVec.ofNat 64 0 := by
    rw [hs11_cpu, cpuPut_reg_eq _ (by decide)]
  obtain ⟨mf, sf, evsL, hwL, hsf_pc, hsf_sp, hsf_pres, haccL, hspL, hcallsL, hlenL, houtL⟩ :=
    loop_eval e m a hEnt hAdm hRamAll (by rwa [hp_eq]) (by rwa [hp_eq])
      (partCount m a) 0 0 m11 s11 (Nat.zero_add _) (by decide) hb11 hag11
      hs11_pl hs11_mem0 hs11_pc hs11_ra hs11_a2 hs11_a3 hs11_a4 hs11_a5 hs11_a6 hs11_pres
  have hwalk : SailWalk e.canRead e.sail e.cpu mf sf _ :=
    .step rfl hstep1 hs1 hag1
    (.step rfl hstep2 hs2 hag2
    (.step rfl hstep3 hs3 hag3
    (.step rfl hstep4 hs4 hag4
    (.step rfl hstep5 hs5 hag5
    (.step rfl hstep6 hs6 hag6
    (.step rfl hstep7 hs7 hag7
    (.step rfl hstep8 hs8 hag8
    (.step rfl hstep9 hs9 hag9
    (.step rfl hstep10 hs10 hag10
    (.step rfl hstep11 hs11 hag11 hwL))))))))))
  refine ⟨mf, sf, _, hwalk, ?_, ?_, ?_, ?_, hsf_pc, hsf_sp, hsf_pres, houtL⟩
  · simp only [fullAccesses, List.flatMap_cons, dataAccessesAt, ha1, hea_cnt, hea_off, hp_eq,
      List.nil_append, List.cons_append, haccL]
  · simp only [List.length_cons, hlenL]; omega
  · change Contract.calls e ([_, _, _, _, _, _, _, _, _, _, _] ++ evsL) = []
    rw [calls_append, hcallsL]; simp [Contract.calls]
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
    · rfl
    · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs10_pres 2 (by simp [lp64dPreservedRegs])
    · exact hspL ev hrest

/-! ## Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = 11 + loopSteps m a 0 0 (partCount m a) +
        (match loopOutcome m a 0 0 (partCount m a) with | some _ => 3 | none => 2) ∧
      Contract.calls e evs = [] ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e sf evs) ∧
      Returned e ⟨mf, sf⟩ := by
  obtain ⟨v, _hv, hp_v, hfk_v, fk, hfk_eq, htb_v, _heo, hview0, hboard0, hpl0, him0, _hexec⟩ := hAdm.2
  have hfk_eq' : fk = a.fork := by rw [hfk_v] at hfk_eq; exact Option.some.inj hfk_eq.symm
  subst hfk_eq'
  have hBoard0 : ScalarBoard e.sail := by
    have hb := hAdm.1.2.board; rw [hboard0] at hb; exact hb.1
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := by
    have hb := hAdm.1.2.board; rw [hboard0] at hb; exact hb.2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := by
    have hv := hAdm.1.2.view; rwa [hview0] at hv
  have hPl0 : CodePlaced a.preset a.fork e.base e.cpu.mem := by
    have hp := hAdm.1.2.placed; rw [hpl0, hp_v] at hp; exact hp
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    have hi := hAdm.1.2.imageRead; rw [him0, hp_v] at hi; exact hi
  have hApart : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → ¬Within a.out 8 q := by
    intro q hq hw
    apply hAdm.1.2.dataApart q hw
    unfold Contract.image
    rw [htb_v, hp_v]
    exact hq
  have hBoardS : ScalarBoard e.sail := by
    have hb := hAdm.1.2.board; rw [hboard0] at hb; exact hb.1
  have hmain : ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = 11 + loopSteps m a 0 0 (partCount m a) +
        (match loopOutcome m a 0 0 (partCount m a) with | some _ => 3 | none => 2) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      match loopOutcome m a 0 0 (partCount m a) with
      | some total =>
        total < 2 ^ 64 ∧
        sf.reg 10#5 = 0#64 ∧
        (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 total) p)
      | none =>
        sf.reg 10#5 = 4#64 ∧
        (∀ p, sf.mem p = m p) := by
    cases hp_eq : a.preset with
    | mainnet =>
      exact eval_mainnet e m a hp_eq hEnt hAdm hBoardS hRamAll hView0 (hp_eq ▸ hPl0)
        (hp_eq ▸ hHim) (hp_eq ▸ hApart)
    | minimal =>
      exact eval_minimal e m a hp_eq hEnt hAdm hBoardS hRamAll hView0 (hp_eq ▸ hPl0)
        (hp_eq ▸ hHim) (hp_eq ▸ hApart)
  rcases hmain with ⟨mf, sf, evs, hwalk, hacc_full, hlen_full, hcalls, hsp_evs,
    hsf_pc, hsf_sp, hsf_pres, hout⟩
  have hstack : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs hsp_evs
  have hret : Returned e ⟨mf, sf⟩ := ⟨hsf_pc, hsf_pres⟩
  obtain ⟨_, _, hfit_st, _, _, hfit_part, _, hfit_vi, _, hfit_out, _, _, _⟩ := hEnt
  cases hres : loopOutcome m a 0 0 (partCount m a) with
  | some total =>
    have hacc_raw := hacc_full
    unfold fullAccesses at hacc_raw
    rw [hres] at hout hacc_raw
    obtain ⟨htotal_lt, hsf_a0, hsf_mem⟩ := hout
    have hst : (project e sf evs).status = Status.OK := by
      simpa [project, Status.OK] using congrArg BitVec.toNat hsf_a0
    have hguar_result : spec.result m a (project e sf evs).status (project e sf evs).after := by
      change GetPendingBalanceToWithdraw.result m a _ _
      rw [result_eq_loopOutcome, hres]
      refine ⟨hst, htotal_lt, ?_⟩
      change u64At (fun p => sf.mem p) a.out = total
      have hsf_eq : sf.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 total) := funext hsf_mem
      rw [hsf_eq, u64At_store64Mem m a.out (BitVec.ofNat 64 total) hfit_out,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotal_lt]
    have hguar_writes : ∀ p ∈ (project e sf evs).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | htail
      · rcases hpro with (rfl | rfl | rfl) | hlp
        · simp at hacc_w
        · simp at hacc_w
        · simp at hacc_w
        · have hw := loopAccessesAcc_writes_empty m a (partCount m a) 0 0 acc hlp
          rw [hw] at hacc_w; simp at hacc_w
      · rw [htail] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (within_out a hfit_out j hj)
    have hguar_reads : ∀ p ∈ (project e sf evs).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | htail
      · rcases hpro with (rfl | rfl | rfl) | hlp
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_vi a hfit_vi j hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj))
        · exact Or.inl (Or.inr (Or.inl (loopAccessesAcc_reads_subset m a (partCount m a) 0 0 acc
            (Nat.zero_add _) hfit_part hlp p hp_acc)))
      · rw [htail] at hacc_r; simp at hacc_r
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p →
        (project e sf evs).after p = m p := by
      intro p hnw _ _
      change sf.mem p = m p
      rw [hsf_mem p, store64Mem_outside m a.out (BitVec.ofNat 64 total) hfit_out p hnw]
    have hsteps : evs.length ≤ stepBound m a := by
      have hlp := loopSteps_le m a (partCount m a) 0 0
      rw [hres] at hlp; dsimp only at hlp
      have hlen_raw := hlen_full
      rw [hres] at hlen_raw; dsimp only at hlen_raw
      dsimp only [stepBound]
      exact Nat.le_trans (Nat.le_of_eq hlen_raw) (by
        calc 11 + loopSteps m a 0 0 (partCount m a) + 3
            ≤ 11 + (1 + 10 * partCount m a) + 3 := Nat.add_le_add_right (Nat.add_le_add_left hlp 11) 3
          _ = 15 + 10 * partCount m a := by omega)
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e sf evs) :=
      { result := hguar_result
        writes := hguar_writes
        reads := hguar_reads
        unchanged := hguar_unchanged
        rollback := fun hnz _ => absurd hst hnz
        noFailedEffects := fun hnz => absurd hst hnz
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetPendingBalanceToWithdraw.spec]
        stack := by simp [project, hstack, spec, GetPendingBalanceToWithdraw.spec]
        steps := by simp only [project]; exact hsteps }
    exact ⟨mf, sf, evs, hwalk, hacc_full, by rw [hlen_full, hres], hcalls, hguar, hret⟩
  | none =>
    have hacc_raw := hacc_full
    unfold fullAccesses at hacc_raw
    rw [hres] at hout hacc_raw
    obtain ⟨hsf_a0, hsf_mem⟩ := hout
    have hst : (project e sf evs).status = Status.INVALID_OVERFLOW := by
      simpa [project, Status.INVALID_OVERFLOW] using congrArg BitVec.toNat hsf_a0
    have hguar_result : spec.result m a (project e sf evs).status (project e sf evs).after := by
      change GetPendingBalanceToWithdraw.result m a _ _
      rw [result_eq_loopOutcome, hres]
      refine ⟨hst, fun i _ => ?_⟩
      change sf.mem (addr (a.out + i)) = m (addr (a.out + i))
      exact hsf_mem _
    have hguar_writes : ∀ p ∈ (project e sf evs).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.append_nil] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, _⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with (rfl | rfl | rfl) | hlp
      · simp at hacc_w
      · simp at hacc_w
      · simp at hacc_w
      · have hw := loopAccessesAcc_writes_empty m a (partCount m a) 0 0 acc hlp
        rw [hw] at hacc_w; simp at hacc_w
    have hguar_reads : ∀ p ∈ (project e sf evs).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      dsimp only [project, dataBytes] at hp
      rw [hacc_raw] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.append_nil] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, _⟩, hp_acc⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with (rfl | rfl | rfl) | hlp
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inr (Or.inr (within_vi a hfit_vi j hj)))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj))
      · exact Or.inl (Or.inr (Or.inl (loopAccessesAcc_reads_subset m a (partCount m a) 0 0 acc
          (Nat.zero_add _) hfit_part hlp p hp_acc)))
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬Contract.stack e p →
        (project e sf evs).after p = m p := by
      intro p _ _ _
      change sf.mem p = m p
      exact hsf_mem p
    have hsteps : evs.length ≤ stepBound m a := by
      have hlp := loopSteps_le m a (partCount m a) 0 0
      rw [hres] at hlp; dsimp only at hlp
      have hlen_raw := hlen_full
      rw [hres] at hlen_raw; dsimp only at hlen_raw
      dsimp only [stepBound]
      exact Nat.le_trans (Nat.le_of_eq hlen_raw) (by
        calc 11 + loopSteps m a 0 0 (partCount m a) + 2
            ≤ 11 + (10 * partCount m a) + 2 := Nat.add_le_add_right (Nat.add_le_add_left hlp 11) 2
          _ ≤ 15 + 10 * partCount m a := by omega)
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e sf evs) :=
      { result := hguar_result
        writes := hguar_writes
        reads := hguar_reads
        unchanged := hguar_unchanged
        rollback := fun _ _ hf => False.elim hf
        noFailedEffects := fun _ => rfl
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetPendingBalanceToWithdraw.spec]
        stack := by simp [project, hstack, spec, GetPendingBalanceToWithdraw.spec]
        steps := by simp only [project]; exact hsteps }
    exact ⟨mf, sf, evs, hwalk, hacc_full, by rw [hlen_full, hres], hcalls, hguar, hret⟩

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨mf, sf, evs, hwalk, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hexec⟩ := hadm.2
  refine ⟨⟨⟨mf, sf⟩, project e sf evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hexec]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hexec] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj]
    exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', sf₁', evs₁, hwalk₁, hacc₁, hlen₁, hcalls₁, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', sf₂', evs₂, hwalk₂, hacc₂, hlen₂, hcalls₂, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1, hw1, hproj1⟩
  rcases hexec2 with ⟨evs2, hw2, hproj2⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hexec_e1⟩ := hadm1.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hexec_e2⟩ := hadm2.2
  rw [hexec_e1] at hw1
  rw [hexec_e2] at hw2
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk₁ hw1
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hwalk₂ hw2
  rw [hproj1, hproj2]
  obtain ⟨_, _, hfit_st, _, _, hfit_part, _, hfit_vi, _, _, _, _, _⟩ := hent1
  have hvi_eq : validatorIndexVal m₁ a = validatorIndexVal m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_vi a hfit_vi j hj))) id
  have hpart_eq : partOffset m₁ a = partOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (pending_off_fits a.preset a.fork) j hj)) id
  have hcnt_eq : partCount m₁ a = partCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (pending_cnt_fits a.preset a.fork) j hj)) id
  have hwa_eq : ∀ i, withdrawalAddr m₁ a i = withdrawalAddr m₂ a i := by
    intro i; unfold withdrawalAddr; rw [hpart_eq]
  have hevi_eq : ∀ i < partCount m₁ a, entryValidatorIndex m₁ a i = entryValidatorIndex m₂ a i := by
    intro i hi
    unfold entryValidatorIndex; rw [hwa_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_withdrawal_field m₁ a hfit_part hi withdrawalValidatorIndexOffset (by decide) j hj
      rwa [hwa_eq i] at hw))) id
  have heamt_eq : ∀ i < partCount m₁ a, entryAmount m₁ a i = entryAmount m₂ a i := by
    intro i hi
    unfold entryAmount; rw [hwa_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inl (by
      have hw := within_withdrawal_field m₁ a hfit_part hi withdrawalAmountOffset (by decide) j hj
      rwa [hwa_eq i] at hw))) id
  have hloop_eq : ∀ rem acc idx, idx + rem = partCount m₁ a →
      loopOutcome m₁ a acc idx rem = loopOutcome m₂ a acc idx rem ∧
      loopAccessesAcc m₁ a acc idx rem = loopAccessesAcc m₂ a acc idx rem ∧
      loopSteps m₁ a acc idx rem = loopSteps m₂ a acc idx rem := by
    intro rem
    induction rem with
    | zero => intro acc idx _; simp [loopOutcome, loopAccessesAcc, loopSteps]
    | succ rem ih =>
      intro acc idx hsum
      have hi : idx < partCount m₁ a := by omega
      dsimp only [loopOutcome, loopAccessesAcc, loopSteps]
      rw [hevi_eq idx hi, hvi_eq, heamt_eq idx hi, hwa_eq idx]
      by_cases hm : entryValidatorIndex m₂ a idx = validatorIndexVal m₂ a
      · simp only [hm, ↓reduceIte]
        by_cases hs : acc + entryAmount m₂ a idx < 2 ^ 64
        · have ⟨ihO, ihA, ihS⟩ := ih (acc + entryAmount m₂ a idx) (idx + 1) (by omega)
          simp only [hs, ↓reduceIte, ihO, ihA, ihS, and_self]
        · simp [hs]
      · have ⟨ihO, ihA, ihS⟩ := ih acc (idx + 1) (by omega)
        simp only [hm, ↓reduceIte, ihO, ihA, ihS, and_self]
  obtain ⟨hlO, hlA, hlS⟩ := hloop_eq (partCount m₁ a) 0 0 (by omega)
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [hlO, hlA, ← hcnt_eq]
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, hfull_eq]
  have hfilt := pubFilter_eq hpub
  have hreads : (project e₁ sf₁' evs₁).reads = (project e₂ sf₂' evs₂).reads := by
    dsimp only [project, dataBytes]; rw [hacc_eq, hfilt]
  have hwrites : (project e₁ sf₁' evs₁).writes = (project e₂ sf₂' evs₂).writes := by
    dsimp only [project, dataBytes]; rw [hacc_eq, hfilt]
  have hcalls : (project e₁ sf₁' evs₁).calls = (project e₂ sf₂' evs₂).calls := by
    dsimp only [project]; rw [hcalls₁, hcalls₂]
  have hsteps : (project e₁ sf₁' evs₁).steps = (project e₂ sf₂' evs₂).steps := by
    dsimp only [project]; rw [hlen₁, hlen₂, hlS, hlO, hcnt_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80010000#64
private def wRa   : Addr := 0x80000800#64
private def wArgs : Args := ⟨.minimal, .electra, 0x80020000, 0x80030000, 0x80040000⟩

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal then
    linkedByte .minimal .electra (p.toNat - 0x80001000)
  else if p.toNat = wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1 then
    0x30#8
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte .minimal .electra n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte .minimal .electra (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte .minimal .electra n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte .minimal .electra n)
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
  (insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal .electra))
    0x80030000 8)
    0x80040000 8).insert
      (wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1) 0x30#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.validatorIndex
  else if r = 12#5 then addr wArgs.out
  else 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes .minimal) ||
     (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal .electra) ||
     (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ||
     (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  dsimp only [wInitMem]
  change ((insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
    (0x80001000 + presetTextBytes .minimal) 2)
    0x80020000 (beaconStateMinBytes .minimal .electra))
    0x80030000 8)
    0x80040000 8).insert
      (wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1) 0x30#8)[p.toNat]? =
    some (wRefMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  change (if wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1 == p.toNat
    then some 0x30#8
    else (insertZeros (insertZeros (insertZeros (insertZeros
      (insertCode ∅ 0x80001000 (presetTextBytes .minimal))
      (0x80001000 + presetTextBytes .minimal) 2)
      0x80020000 (beaconStateMinBytes .minimal .electra))
      0x80030000 8)
      0x80040000 8).get? p.toNat) = some (wRefMem p)
  simp only [insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  by_cases hbyte : p.toNat = wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1
  · have hnotCode : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
      have hsz : presetTextBytes .minimal = 72 := by decide
      simp only [wArgs, pendingPartialWithdrawalsOffset] at hbyte
      rw [hsz]; omega
    rw [hbyte] at hnotCode
    dsimp only [wRefMem]
    rw [hbyte]
    simp only [hnotCode, beq_self_eq_true, ↓reduceIte]
  · have hbeqF : (wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1 == p.toNat) = false :=
      beq_false_of_ne (Ne.symm hbyte)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
    rcases hp with ((hCode | hS) | hV) | hOut
    · by_cases hlt : p.toNat < 0x80001000 + presetTextBytes .minimal
      · have hsz : presetTextBytes .minimal = 72 := by decide
        rw [hsz] at hlt
        have hTail' : ¬(0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2) := by
          rw [hsz]; omega
        have hS' : ¬(0x80020000 ≤ p.toNat ∧
            p.toNat < 0x80020000 + beaconStateMinBytes .minimal .electra) := by omega
        have hV' : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        simp [wRefMem, hCode.1, show p.toNat < 0x80001000 + presetTextBytes .minimal by rw [hsz]; exact hlt,
          hTail', hS', hV', hOut']
      · have hsz1 : presetTextBytes .minimal = 72 := by decide
        have hsz2 : fetchTextBytes .minimal = 74 := by decide
        rw [hsz2] at hCode
        have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
          rw [hsz1]; omega
        have hTail : 0x80001000 + presetTextBytes .minimal ≤ p.toNat ∧
            p.toNat < 0x80001000 + presetTextBytes .minimal + 2 := by
          rw [hsz1] at hlt ⊢; omega
        have hS' : ¬(0x80020000 ≤ p.toNat ∧
            p.toNat < 0x80020000 + beaconStateMinBytes .minimal .electra) := by omega
        have hV' : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
        simp [wRefMem, hCode', hTail, hS', hV', hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 72 := by decide
        rw [hsz]; omega
      have hV' : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by
        dsimp only [beaconStateMinBytes, pendingPartialWithdrawalsCountOffset,
          pendingPartialWithdrawalsOffset] at hS
        omega
      have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
        dsimp only [beaconStateMinBytes, pendingPartialWithdrawalsCountOffset,
          pendingPartialWithdrawalsOffset] at hS
        omega
      simp [wRefMem, hCode', hS.1, hS.2, hV', hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 72 := by decide
        rw [hsz]; omega
      have hOut' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
      simp [wRefMem, hCode', hV.1, hV.2, hOut', hbyte]
    · have hCode' : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 72 := by decide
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
  placed := CodePlaced .minimal .electra wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity_witness : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨_, ((hq | hq) | hq) | hq⟩
    · have hsz : fetchTextBytes .minimal = 74 := by decide
      rw [hsz] at hq; exact ⟨by omega, by omega⟩
    · dsimp only [beaconStateMinBytes, pendingPartialWithdrawalsCountOffset,
        pendingPartialWithdrawalsOffset] at hq
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal .electra wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hsz : presetTextBytes .minimal = 72 := by decide
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧
        0x80001000 + i < 0x80001000 + presetTextBytes .minimal := ⟨by omega, by omega⟩
    simp only [hBaseN, hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl ⟨hq.1, hq.2⟩))
  have hHasImW : HasImage wEnv ⟨none, .minimal, some .electra, 2⟩ :=
    ⟨.electra, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hvMem : ⟨none, .minimal, some .electra, 2⟩ ∈ variants := by decide
  have hFixW : fixEnv wEnv := ⟨⟨none, .minimal, some .electra, 2⟩, hvMem, hHasImW⟩
  have hVMW : VariantMatch wEnv wArgs.preset wArgs.fork :=
    ⟨⟨none, .minimal, some .electra, 2⟩, hvMem, rfl, rfl, hHasImW⟩
  have hpart_eq : partOffset wRefMem wArgs = 0x3000 := by
    dsimp only [partOffset, u64At, wArgs]
    have hb : ∀ j < 8,
        (byteAt wRefMem (wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + j)).toNat =
          if j = 1 then 0x30 else 0 := by
      intro j hj
      dsimp only [byteAt, wRefMem, addr, Lantern.Reference.addr]
      have hfit : wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + j < 2 ^ 64 := by
        dsimp only [wArgs, pendingPartialWithdrawalsOffset]; omega
      have hnat : (BitVec.ofNat 64
          (wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + j)).toNat =
          wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      have hnc : ¬(0x80001000 ≤ wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + j ∧
          wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + j <
            0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 72 := by decide
        dsimp only [wArgs, pendingPartialWithdrawalsOffset]; rw [hsz]; omega
      rw [hnat]
      simp only [hnc, ↓reduceIte]
      split <;> rename_i h <;> split <;> rename_i h'
      · decide
      · omega
      · omega
      · decide
    have h0 : (byteAt wRefMem (0x80020000 + pendingPartialWithdrawalsOffset .minimal .electra)).toNat = 0 := by
      simpa [wArgs] using hb 0 (by omega)
    have h1 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + 1))).toNat = 0x30 := by
      simpa [wArgs, Nat.add_assoc] using hb 1 (by omega)
    have h2 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + (1 + 1)))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 2 (by omega)
    have h3 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + (1 + (1 + 1))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 3 (by omega)
    have h4 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + (1 + (1 + (1 + 1)))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 4 (by omega)
    have h5 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + (1 + (1 + (1 + (1 + 1))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 5 (by omega)
    have h6 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + (1 + (1 + (1 + (1 + (1 + 1)))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 6 (by omega)
    have h7 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsOffset .minimal .electra + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 7 (by omega)
    rw [readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE]
    simp only [Nat.add_assoc]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hcnt_eq : partCount wRefMem wArgs = 0 := by
    dsimp only [partCount, u64At, wArgs]
    have hb : ∀ j < 8,
        (byteAt wRefMem (wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j)).toNat = 0 := by
      intro j hj
      dsimp only [byteAt, wRefMem, addr, Lantern.Reference.addr]
      have hfit : wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j < 2 ^ 64 := by
        dsimp only [wArgs, pendingPartialWithdrawalsCountOffset, pendingPartialWithdrawalsOffset]; omega
      have hnat : (BitVec.ofNat 64
          (wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j)).toNat =
          wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      have hnc : ¬(0x80001000 ≤ wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j ∧
          wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j <
            0x80001000 + presetTextBytes .minimal) := by
        have hsz : presetTextBytes .minimal = 72 := by decide
        dsimp only [wArgs, pendingPartialWithdrawalsCountOffset, pendingPartialWithdrawalsOffset]
        rw [hsz]; omega
      have hnb : wArgs.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j ≠
          wArgs.state + pendingPartialWithdrawalsOffset .minimal .electra + 1 := by
        dsimp only [wArgs, pendingPartialWithdrawalsCountOffset, pendingPartialWithdrawalsOffset]; omega
      rw [hnat]
      simp only [hnc, hnb, ↓reduceIte]
      decide
    have h0 : (byteAt wRefMem (0x80020000 + pendingPartialWithdrawalsCountOffset .minimal .electra)).toNat = 0 := by
      simpa [wArgs] using hb 0 (by omega)
    have h1 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + 1))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 1 (by omega)
    have h2 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + (1 + 1)))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 2 (by omega)
    have h3 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + (1 + (1 + 1))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 3 (by omega)
    have h4 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + (1 + (1 + (1 + 1)))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 4 (by omega)
    have h5 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + (1 + (1 + (1 + (1 + 1))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 5 (by omega)
    have h6 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + (1 + (1 + (1 + (1 + (1 + 1)))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 6 (by omega)
    have h7 : (byteAt wRefMem (0x80020000 + (pendingPartialWithdrawalsCountOffset .minimal .electra + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))).toNat = 0 := by
      simpa [wArgs, Nat.add_assoc] using hb 7 (by omega)
    rw [readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE]
    simp only [Nat.add_assoc]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [wArgs, isSupportedFork]
    · simp [wArgs]
    · unfold Fits; simp [wArgs, beaconStateMinBytes, pendingPartialWithdrawalsCountOffset,
        pendingPartialWithdrawalsOffset]
    · rw [hpart_eq]
    · rw [hpart_eq]; decide
    · rw [hpart_eq, hcnt_eq]; unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · unfold Apart; simp [wArgs, beaconStateMinBytes, pendingPartialWithdrawalsCountOffset,
        pendingPartialWithdrawalsOffset]
    · rw [hpart_eq, hcnt_eq]; unfold Apart; simp [wArgs]
    · unfold Apart; simp [wArgs]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, GetPendingBalanceToWithdraw.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, GetPendingBalanceToWithdraw.argsList, wArgs]
  · intro x hx
    simp only [argsList, GetPendingBalanceToWithdraw.argsList, wArgs, List.mem_cons,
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
    have hsz : fetchTextBytes .minimal = 74 := by decide
    simp only [wEnv] at hImg
    rw [hwb, hsz] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes wArgs.preset wArgs.fork) p ∨
      Within (wArgs.state + partOffset wRefMem wArgs)
        (withdrawalMemBytes * partCount wRefMem wArgs) p ∨
      Within wArgs.validatorIndex 8 p at hp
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

/-! ## Concrete Non-Vacuity Witness -/

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  nonVacuity_witness

end Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw

namespace Lantern.RISCV64.lantern_get_pending_balance_to_withdraw

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPendingBalanceToWithdraw.Args :=
  Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetPendingBalanceToWithdraw.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw.stepBound

theorem equal : Lantern.Reference.GetPendingBalanceToWithdraw.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw.equal

theorem publicTrace : Lantern.Reference.GetPendingBalanceToWithdraw.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetPendingBalanceToWithdraw.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_pending_balance_to_withdraw.nonVacuity

end Lantern.RISCV64.lantern_get_pending_balance_to_withdraw

end
