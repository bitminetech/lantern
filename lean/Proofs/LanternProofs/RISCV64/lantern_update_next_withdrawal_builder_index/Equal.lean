import LanternReference.UpdateNextWithdrawalBuilderIndex
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_update_next_withdrawal_builder_indexImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_next_withdrawal_builder_index` (`fork` object, 66/60 bytes, presets `mainnet`
and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`) over `LeanRV64D` (`stepScalar`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_update_next_withdrawal_builder_index

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_update_next_withdrawal_builder_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalBuilderIndex
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.spec
abbrev argsList := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 19

/-! ## Code Images & Relocation Resolution -/

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 66
  | .minimal => 60

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch (`0x40` is 4B-aligned in `mainnet`). -/
def fetchTextBytes : Preset → Nat
  | .mainnet => 68
  | .minimal => 60

def addr2Off : Preset → Nat
  | .mainnet => 0x10
  | .minimal => 0x0e

def addr3Off : Preset → Nat
  | .mainnet => 0x2c
  | .minimal => 0x28

def ret0Off : Preset → Nat
  | .mainnet => 0x3a
  | .minimal => 0x34

def ret4Off : Preset → Nat
  | .mainnet => 0x3e
  | .minimal => 0x38

/-- Linked byte at `i`, resolving relocations:
    - `mainnet` (`bytes0`):
      - `+0x0e`: `R_RISCV_RVC_JUMP` -> `.local+0x3a` (`0xc715`, `c.beqz a4, +44`)
      - `+0x24`: `R_RISCV_BRANCH`   -> `.local+0x3e` (`0x00d66d63`, `bltu a2, a3, +26`)
    - `minimal` (`bytes1`):
      - `+0x0c`: `R_RISCV_RVC_JUMP` -> `.local+0x34` (`0xc705`, `c.beqz a4, +40`)
      - `+0x20`: `R_RISCV_BRANCH`   -> `.local+0x38` (`0x00d66c63`, `bltu a2, a3, +24`). -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let bs := presetBytes p
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    match p with
    | .mainnet =>
      if i = 0x0e then 0x15
      else if i = 0x0f then 0xc7
      else if i = 0x24 then 0x63
      else if i = 0x25 then 0x6d
      else raw
    | .minimal =>
      if i = 0x0c then 0x05
      else if i = 0x0d then 0xc7
      else if i = 0x20 then 0x63
      else if i = 0x21 then 0x6c
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private theorem relocs_check :
    relocations0 = [⟨0xe, ".local+0x3a", "R_RISCV_RVC_JUMP"⟩, ⟨0x24, ".local+0x3e", "R_RISCV_BRANCH"⟩] ∧
    relocations1 = [⟨0xc, ".local+0x34", "R_RISCV_RVC_JUMP"⟩, ⟨0x20, ".local+0x38", "R_RISCV_BRANCH"⟩] ∧
    bytes0.size = 66 ∧ bytes1.size = 60 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

-- Mainnet word/half checks
private theorem mw_00 : lWord .mainnet 0x00 = 0x0029c8b7#32 := by decide
private theorem mw_04 : lWord .mainnet 0x04 = 0x50088893#32 := by decide
private theorem mh_08 : lHalf .mainnet 0x08 = 0x98aa#16     := by decide
private theorem mw_0a : lWord .mainnet 0x0a = 0x0008b703#32 := by decide
private theorem mh_0e : lHalf .mainnet 0x0e = 0xc715#16     := by decide
private theorem mw_10 : lWord .mainnet 0x10 = 0x0029c8b7#32 := by decide
private theorem mw_14 : lWord .mainnet 0x14 = 0x50888893#32 := by decide
private theorem mh_18 : lHalf .mainnet 0x18 = 0x98aa#16     := by decide
private theorem mw_1a : lWord .mainnet 0x1a = 0x0008b683#32 := by decide
private theorem mh_1e : lHalf .mainnet 0x1e = 0x619c#16     := by decide
private theorem mw_20 : lWord .mainnet 0x20 = 0x00f68633#32 := by decide
private theorem mw_24 : lWord .mainnet 0x24 = 0x00d66d63#32 := by decide
private theorem mw_28 : lWord .mainnet 0x28 = 0x02e67633#32 := by decide
private theorem mw_2c : lWord .mainnet 0x2c = 0x0029c8b7#32 := by decide
private theorem mw_30 : lWord .mainnet 0x30 = 0x50888893#32 := by decide
private theorem mh_34 : lHalf .mainnet 0x34 = 0x98aa#16     := by decide
private theorem mw_36 : lWord .mainnet 0x36 = 0x00c8b023#32 := by decide
private theorem mh_3a : lHalf .mainnet 0x3a = 0x4501#16     := by decide
private theorem mh_3c : lHalf .mainnet 0x3c = 0x8082#16     := by decide
private theorem mh_3e : lHalf .mainnet 0x3e = 0x4511#16     := by decide
private theorem mh_40 : lHalf .mainnet 0x40 = 0x8082#16     := by decide

-- Minimal word/half checks
private theorem nw_00 : lHalf .minimal 0x00 = 0x688d#16     := by decide
private theorem nw_02 : lWord .minimal 0x02 = 0x98088893#32 := by decide
private theorem nh_06 : lHalf .minimal 0x06 = 0x98aa#16     := by decide
private theorem nw_08 : lWord .minimal 0x08 = 0x0008b703#32 := by decide
private theorem nh_0c : lHalf .minimal 0x0c = 0xc705#16     := by decide
private theorem nw_0e : lHalf .minimal 0x0e = 0x688d#16     := by decide
private theorem nw_10 : lWord .minimal 0x10 = 0x98888893#32 := by decide
private theorem nh_14 : lHalf .minimal 0x14 = 0x98aa#16     := by decide
private theorem nw_16 : lWord .minimal 0x16 = 0x0008b683#32 := by decide
private theorem nh_1a : lHalf .minimal 0x1a = 0x619c#16     := by decide
private theorem nw_1c : lWord .minimal 0x1c = 0x00f68633#32 := by decide
private theorem nw_20 : lWord .minimal 0x20 = 0x00d66c63#32 := by decide
private theorem nw_24 : lWord .minimal 0x24 = 0x02e67633#32 := by decide
private theorem nw_28 : lHalf .minimal 0x28 = 0x688d#16     := by decide
private theorem nw_2a : lWord .minimal 0x2a = 0x98888893#32 := by decide
private theorem nh_2e : lHalf .minimal 0x2e = 0x98aa#16     := by decide
private theorem nw_30 : lWord .minimal 0x30 = 0x00c8b023#32 := by decide
private theorem nh_34 : lHalf .minimal 0x34 = 0x4501#16     := by decide
private theorem nh_36 : lHalf .minimal 0x36 = 0x8082#16     := by decide
private theorem nh_38 : lHalf .minimal 0x38 = 0x4511#16     := by decide
private theorem nh_3a : lHalf .minimal 0x3a = 0x8082#16     := by decide

/-! ## Decoded Instructions -/

private abbrev iLuiM   : instruction := .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI))
private abbrev iCluiN  : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev iAddi   (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd   : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd14   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev iBeqz   (p : Preset) : instruction :=
  .Make_instruction_C (.C_BEQZ ((match p with | .mainnet => 22#8 | .minimal => 20#8), .Cregidx 6#3))
private abbrev iLd13   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))
private abbrev iCld15  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3))
private abbrev iAdd12  : instruction := .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 12#5, .ADD))
private abbrev iBltu   (p : Preset) : instruction :=
  .Make_instruction_B (.BTYPE ((match p with | .mainnet => 26#13 | .minimal => 24#13),
    .Regidx 13#5, .Regidx 12#5, .BLTU))
private abbrev iRemu   : instruction := .Make_instruction_R (.REM (.Regidx 14#5, .Regidx 12#5, .Regidx 12#5, true))
private abbrev iSd     : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 17#5, 8))
private abbrev iLi     (v : BitVec 6) : instruction := .Make_instruction_C (.C_LI (v, .Regidx 10#5))
private abbrev iRet    : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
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
    (ext_decode 0x50088893#32).run m = .ok (iAddi 0x500#12) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_508 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x50888893#32).run m = .ok (iAddi 0x508#12) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_980 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x98088893#32).run m = .ok (iAddi 0x980#12) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_988 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x98888893#32).run m = .ok (iAddi 0x988#12) m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok iLd14 m := by
  unfold ext_decode encdec_backwards iLd14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_beqz_m (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc715#16).run m = .ok (iBeqz .mainnet) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqz
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_beqz_n (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc705#16).run m = .ok (iBeqz .minimal) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqz
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b683#32).run m = .ok iLd13 m := by
  unfold ext_decode encdec_backwards iLd13
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cld15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x619c#16).run m = .ok iCld15 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCld15
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00f68633#32).run m = .ok iAdd12 m := by
  unfold ext_decode encdec_backwards iAdd12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_m (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d66d63#32).run m = .ok (iBltu .mainnet) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu_n (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d66c63#32).run m = .ok (iBltu .minimal) m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_remu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e67633#32).run m = .ok iRemu m := by
  unfold ext_decode encdec_backwards iRemu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c8b023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (iLi 0#6) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok (iLi 4#6) m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLi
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
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, _, false, 8)) =>
      [{ write := false, address := s.reg 17#5, bytes := 8 }]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, _)) =>
      [{ write := false, address := s.reg 11#5, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, _, .Regidx 17#5, 8)) =>
      [{ write := true, address := s.reg 17#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x29c000#64
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_C (.C_BEQZ (imm8, .Cregidx 6#3)) =>
      { s with pc := if s.reg 14#5 = 0#64 then s.pc + (imm8 +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 12#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 12#5 (s.reg 13#5 + s.reg 15#5)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx 13#5, .Regidx 12#5, .BLTU)) =>
      { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat
          then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.REM (.Regidx 14#5, .Regidx 12#5, .Regidx 12#5, true)) =>
      let remVal := if s.reg 14#5 = 0#64 then s.reg 12#5
        else BitVec.ofNat 64 ((s.reg 12#5).toNat % (s.reg 14#5).toNat)
      cpuPut (cpuAdvance s 4) 12#5 remVal
  | .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 17#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 17#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (v, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (v.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_iLuiM (s : CPU) :
    cpuStep s iLuiM = cpuPut (cpuAdvance s 4) 17#5 0x29c000#64 := rfl
private theorem cpuStep_iCluiN (s : CPU) :
    cpuStep s iCluiN = cpuPut (cpuAdvance s 2) 17#5 0x3000#64 := rfl
private theorem cpuStep_iAddi (imm12 : BitVec 12) (s : CPU) :
    cpuStep s (iAddi imm12) = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64) := rfl
private theorem cpuStep_iCadd (s : CPU) :
    cpuStep s iCadd = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_iLd14 (s : CPU) :
    cpuStep s iLd14 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 17#5)) := rfl
private theorem cpuStep_iBeqz (p : Preset) (s : CPU) :
    cpuStep s (iBeqz p) =
      { s with pc := if s.reg 14#5 = 0#64 then
          s.pc + (((match p with | .mainnet => 22#8 | .minimal => 20#8) +++ 0#1).signExtend 64)
        else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_iLd13 (s : CPU) :
    cpuStep s iLd13 = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 17#5)) := rfl
private theorem cpuStep_iCld15 (s : CPU) :
    cpuStep s iCld15 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_iAdd12 (s : CPU) :
    cpuStep s iAdd12 = cpuPut (cpuAdvance s 4) 12#5 (s.reg 13#5 + s.reg 15#5) := rfl
private theorem cpuStep_iBltu (p : Preset) (s : CPU) :
    cpuStep s (iBltu p) =
      { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat
          then s.pc + (match p with | .mainnet => 26#13 | .minimal => 24#13).signExtend 64
          else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_iRemu (s : CPU) :
    cpuStep s iRemu =
      let remVal := if s.reg 14#5 = 0#64 then s.reg 12#5
        else BitVec.ofNat 64 ((s.reg 12#5).toNat % (s.reg 14#5).toNat)
      cpuPut (cpuAdvance s 4) 12#5 remVal := rfl
private theorem cpuStep_iSd (s : CPU) :
    cpuStep s iSd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 17#5) (s.reg 12#5) } := rfl
private theorem cpuStep_iLi (v : BitVec 6) (s : CPU) :
    cpuStep s (iLi v) = cpuPut (cpuAdvance s 2) 10#5 (v.signExtend 64) := rfl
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
  e.textBytes = presetTextBytes v.preset ∧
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

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem next_idx_offset_fits (p : Preset) :
    nextWithdrawalBuilderIndexOffset p + 8 ≤ beaconStateMinBytes p := by
  unfold beaconStateMinBytes; omega

private theorem fits_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := builders_count_offset_fits a.preset; omega

private theorem fits_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := next_idx_offset_fits a.preset; omega

private theorem within_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_builders_count a hfit
  have hadd := addr_add_nat (a.state + buildersCountOffset a.preset) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := builders_count_offset_fits a.preset; omega

private theorem within_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_next_idx a hfit
  have hadd := addr_add_nat (a.state + nextWithdrawalBuilderIndexOffset a.preset) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalBuilderIndexOffset a.preset + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := next_idx_offset_fits a.preset; omega

private theorem within_sweep_count (a : Args) (hfit : Fits a.processed_builders_sweep_count 8)
    (j : Nat) (hj : j < 8) :
    Within a.processed_builders_sweep_count 8
      (addr a.processed_builders_sweep_count + BitVec.ofNat 64 j) := by
  have hadd := addr_add_nat a.processed_builders_sweep_count j (by unfold Fits at hfit; omega)
  rw [hadd]
  have hlt : a.processed_builders_sweep_count + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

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

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧
    BitVec.ofNat 5 r ≠ 17#5 := by
  decide +revert

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_luiM {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 4 = 0 ∧ off + 4 ≤ presetTextBytes .mainnet)
    (hw : lWord .mainnet off = 0x0029c8b7#32)
    (hnrvc_h : isRVC (lHalf .mainnet off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iLuiM) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLuiM) := by
  have hpt : presetTextBytes .mainnet = 66 := rfl
  have hft : fetchTextBytes .mainnet = 68 := rfl
  rw [hpt] at hoff
  have hft4 : off + 4 ≤ fetchTextBytes .mainnet := by rw [hft]; omega
  have hread4 : readValue s.mem s.pc 4 = 0x0029c8b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by rw [hpt]; omega)).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by rw [hpt]; omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iLuiM).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x29c000#64) := by
    simpa [iLuiM, show ((0x0029c#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x29c000#64 from rfl] using
      exec_UTYPE_LUI next 0x0029c#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iLuiM 17#5 0x29c000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0029c8b7#32 hread4 hnrvc iLuiM (dec_luiM m hboard) hret, hb', hag'⟩

private theorem step_cluiN {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes .minimal)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes .minimal)
    (hw : lHalf .minimal off = 0x688d#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCluiN) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCluiN) := by
  have hpt : presetTextBytes .minimal = 60 := rfl
  have hft : fetchTextBytes .minimal = 60 := rfl
  have hft2 : off + 2 ≤ fetchTextBytes .minimal := by rw [hpt] at hoff; rw [hft]; omega
  have hread2 : readValue s.mem s.pc 2 = 0x688d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 (by omega) hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 (by omega) hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_U (.UTYPE ((3#6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCluiN).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x3000#64) := by
    simpa [exp, show (((3#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x3000#64 from rfl] using
      exec_UTYPE_LUI next ((3#6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCluiN exp 17#5 0x3000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x688d#16 hread2 (by decide) iCluiN (dec_cluiN m hboard) hret, hb', hag'⟩

private theorem step_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p)
    (imm12 : BitVec 12) (w32 : BitVec 32)
    (hw : lWord p off = w32)
    (hnrvc : isRVC (lHalf p off) = false)
    (hdec : (ext_decode w32).run m = .ok (iAddi imm12) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iAddi imm12)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAddi imm12)) := by
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have hwin4 : RAMWindow s.pc 4 := by
    have hft : off + 4 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
    exact hpc ▸ hpl.1.offset hft
  have hmod2 : s.pc.toNat % 2 = 0 := by
    have hft : off < fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
    exact hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 hft
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    have hft : off + 4 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
    exact hpc ▸ code_canReadSpan him hpl.1 hft
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    have hft : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
    exact hpc ▸ code_canReadSpan him hpl.1 hft
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    have hft : (off + 2) + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iAddi imm12)).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + imm12.signExtend 64)) := by
    simpa [iAddi] using exec_ITYPE next s (hagree.regs.next pc') imm12 17#5 17#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iAddi imm12) 17#5 (s.reg 17#5 + imm12.signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w32 hread4 hnrvc' (iAddi imm12) hdec hret, hb', hag'⟩

private theorem step_cadd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p off = 0x98aa#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCadd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCadd) := by
  have hread2 : readValue s.mem s.pc 2 = 0x98aa#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2' : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 hmod2' hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCadd).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + s.reg 10#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 10#5 17#5 17#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCadd exp 17#5 (s.reg 17#5 + s.reg 10#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x98aa#16 hread2 (by decide) iCadd (dec_cadd m hboard) hret, hb', hag'⟩

private theorem step_ld_a7 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p)
    (rd : Reg) (w32 : BitVec 32) (hw : lWord p off = w32)
    (hnrvc : isRVC (lHalf p off) = false)
    (hdec : (ext_decode w32).run m = .ok (.Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8))) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (eaNat : Nat) (hea : s.reg 17#5 = addr eaNat)
    (hfit : Fits eaNat 8) (hal : eaNat % 8 = 0)
    (hwin : RAMWindow (addr eaNat) 8) (hspan : canReadSpan canRead (addr eaNat) 8 = true) :
    let ins : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have hft4 : off + 4 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft4
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hadd : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr eaNat := by rw [h0, BitVec.add_zero, hea]
  have hal_a : (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : eaNat < 2 ^ 64), hal]
  let ins : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx rd, false, 8))
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg 17#5))) := by
    have he := execute_LOAD8_RAM next s 17#5 rd 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [ins, h0, BitVec.add_zero] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd (read64Mem s.mem (s.reg 17#5)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    w32 hread4 hnrvc' ins hdec hret, hb', hag'⟩

private def beqzOff : Preset → Nat | .mainnet => 0x0e | .minimal => 0x0c

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (beqzOff p)) :
    ∃ m', stepScalar.run m = .ok (some (iBeqz p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBeqz p)) := by
  cases p <;> dsimp only [beqzOff] at hpc
  · have hread2 : readValue s.mem s.pc 2 = 0xc715#16 := by
      rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans mh_0e
    have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
    have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
      rw [hna] at hal; cases hal
    have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
      rw [hna] at hal; cases hal
    let imm9 : BitVec 9 := (22#8 : BitVec 8) +++ 0#1
    let imm13 : BitVec 13 := imm9.signExtend 13
    let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 14#5, .BEQ))
    let pc' := (cpuAdvance s 2).pc
    let next := setNextPC m pc'
    have hexp : (executeSupported (iBeqz .mainnet)).run next = .ok (.ExecuteAs exp) next := by
      dsimp only [iBeqz, exp, imm13, imm9]
      simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
    have himm_eq : imm13.signExtend 64 = imm9.signExtend 64 := by decide
    have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
    have hexec : (executeSupported exp).run next =
        .ok (.Retire_Success ())
          (if decide (s.reg 14#5 = 0#64) then setNextPC next (s.pc + imm9.signExtend 64) else next) := by
      have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
        (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 0#5 imm13 himm2 hmod2
      have h0 : s.reg 0#5 = 0#64 := rfl
      dsimp only [exp, zreg]; rw [h0, himm_eq] at he
      by_cases hc : s.reg 14#5 = 0#64
      · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
      · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_branch_expanded m s hagree hboard 2 (iBeqz .mainnet) exp (decide (s.reg 14#5 = 0#64))
        (s.pc + imm9.signExtend 64) hexp hexec
    have hstep := stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
      0xc715#16 hread2 (by decide) (iBeqz .mainnet) (dec_beqz_m m hboard) hret
    have hcpu : { s with pc := if decide (s.reg 14#5 = 0#64) = true then s.pc + imm9.signExtend 64 else pc' } =
        cpuStep s (iBeqz .mainnet) := by
      dsimp only [cpuStep, iBeqz, pc', imm9]
      by_cases hc : s.reg 14#5 = 0#64 <;> simp [hc]
    rw [hcpu] at hag'
    exact ⟨m', hstep, hb', hag'⟩
  · have hread2 : readValue s.mem s.pc 2 = 0xc705#16 := by
      rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans nh_0c
    have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
    have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
      hpc ▸ hpl.1.offset (by decide)
    have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    let imm9 : BitVec 9 := (20#8 : BitVec 8) +++ 0#1
    let imm13 : BitVec 13 := imm9.signExtend 13
    let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 14#5, .BEQ))
    let pc' := (cpuAdvance s 2).pc
    let next := setNextPC m pc'
    have hexp : (executeSupported (iBeqz .minimal)).run next = .ok (.ExecuteAs exp) next := by
      dsimp only [iBeqz, exp, imm13, imm9]
      simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
    have himm_eq : imm13.signExtend 64 = imm9.signExtend 64 := by decide
    have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
    have hexec : (executeSupported exp).run next =
        .ok (.Retire_Success ())
          (if decide (s.reg 14#5 = 0#64) then setNextPC next (s.pc + imm9.signExtend 64) else next) := by
      have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
        (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 0#5 imm13 himm2 hmod2
      have h0 : s.reg 0#5 = 0#64 := rfl
      dsimp only [exp, zreg]; rw [h0, himm_eq] at he
      by_cases hc : s.reg 14#5 = 0#64
      · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
      · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_branch_expanded m s hagree hboard 2 (iBeqz .minimal) exp (decide (s.reg 14#5 = 0#64))
        (s.pc + imm9.signExtend 64) hexp hexec
    have hstep := stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
      0xc705#16 hread2 (by decide) (iBeqz .minimal) (dec_beqz_n m hboard) hret
    have hcpu : { s with pc := if decide (s.reg 14#5 = 0#64) = true then s.pc + imm9.signExtend 64 else pc' } =
        cpuStep s (iBeqz .minimal) := by
      dsimp only [cpuStep, iBeqz, pc', imm9]
      by_cases hc : s.reg 14#5 = 0#64 <;> simp [hc]
    rw [hcpu] at hag'
    exact ⟨m', hstep, hb', hag'⟩

private theorem step_cld15 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff2 : off % 4 = 2 ∧ off + 2 ≤ presetTextBytes p)
    (hft2 : off + 2 ≤ fetchTextBytes p) (hw : lHalf p off = 0x619c#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha11 : s.reg 11#5 = addr a.processed_builders_sweep_count)
    (hfit : Fits a.processed_builders_sweep_count 8) (hal : a.processed_builders_sweep_count % 8 = 0)
    (hwin : RAMWindow (addr a.processed_builders_sweep_count) 8)
    (hspan : canReadSpan canRead (addr a.processed_builders_sweep_count) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCld15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCld15) := by
  have hread2 : readValue s.mem s.pc 2 = 0x619c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2.2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal' => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
      hpc ▸ pc_align4_false hpl.2.1 hoff2.1 hpl.1 (by omega)
    rw [hna] at hal'; cases hal'
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal' => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
      hpc ▸ pc_align4_false hpl.2.1 hoff2.1 hpl.1 (by omega)
    rw [hna] at hal'; cases hal'
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 15#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCld15).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.processed_builders_sweep_count := by
    rw [h0, BitVec.add_zero, ha11]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.processed_builders_sweep_count < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 11#5))) := by
    have he := execute_LOAD8_RAM next s 11#5 15#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h0, BitVec.add_zero] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCld15 exp 15#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x619c#16 hread2 (by decide) iCld15 (dec_cld15 m hboard) hret, hb', hag'⟩

private theorem step_add12 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p)
    (hft4 : off + 4 ≤ fetchTextBytes p)
    (hw : lWord p off = 0x00f68633#32)
    (hnrvc_h : isRVC (lHalf p off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iAdd12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAdd12) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00f68633#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iAdd12).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 13#5 + s.reg 15#5)) := by
    simpa [iAdd12] using exec_RTYPE next s (hagree.regs.next pc') 15#5 13#5 12#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAdd12 12#5 (s.reg 13#5 + s.reg 15#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00f68633#32 hread4 hnrvc iAdd12 (dec_add12 m hboard) hret, hb', hag'⟩

private def bltuOff : Preset → Nat | .mainnet => 0x24 | .minimal => 0x20

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (bltuOff p)) :
    ∃ m', stepScalar.run m = .ok (some (iBltu p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBltu p)) := by
  cases p <;> dsimp only [bltuOff] at hpc
  · have hread4 : readValue s.mem s.pc 4 = 0x00d66d63#32 := by
      rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans mw_24
    have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, code_readValue_2 hpl (by decide)]; decide
    have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
    have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by decide)
    let pc' := (cpuAdvance s 4).pc
    let next := setNextPC m pc'
    have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
    have himm : (26#13 : BitVec 13).signExtend 64 = 26#64 := by decide
    have haligned : Sail.BitVec.access (s.pc + (26#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
      rw [himm, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hno := hpl.1.noWrap; simp only [fetchTextBytes] at hno
      have hnat : (base + BitVec.ofNat 64 (0x24 + 26)).toNat = base.toNat + (0x24 + 26) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hev : (base + BitVec.ofNat 64 (0x24 + 26))[0] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
        have h4 := hpl.2.1
        exact decide_eq_false (by omega)
      simp [Sail.BitVec.access, hev]
    have hexec : (executeSupported (iBltu .mainnet)).run next =
        .ok (.Retire_Success ())
          (if decide ((s.reg 12#5).toNat < (s.reg 13#5).toNat) then setNextPC next (s.pc + 26#64) else next) := by
      have he := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 26#13 13#5 12#5 haligned
      rw [himm] at he
      by_cases hlt : (s.reg 12#5).toNat < (s.reg 13#5).toNat
      · simp only [hlt, decide_true, ↓reduceIte] at he ⊢; exact he
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at he ⊢; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_branch m s hagree hboard 4 (iBltu .mainnet) (decide ((s.reg 12#5).toNat < (s.reg 13#5).toNat))
        (s.pc + 26#64) hexec
    have hcpu : { s with pc := if decide ((s.reg 12#5).toNat < (s.reg 13#5).toNat) = true then s.pc + 26#64 else pc' } =
        cpuStep s (iBltu .mainnet) := by
      rw [cpuStep_iBltu, himm]
      by_cases hlt : (s.reg 12#5).toNat < (s.reg 13#5).toNat <;> simp [hlt, pc']
    rw [hcpu] at hag'
    exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      0x00d66d63#32 hread4 hnrvc (iBltu .mainnet) (dec_bltu_m m hboard) hret, hb', hag'⟩
  · have hread4 : readValue s.mem s.pc 4 = 0x00d66c63#32 := by
      rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_20
    have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, code_readValue_2 hpl (by decide)]; decide
    have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
    have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by decide)
    let pc' := (cpuAdvance s 4).pc
    let next := setNextPC m pc'
    have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
    have himm : (24#13 : BitVec 13).signExtend 64 = 24#64 := by decide
    have haligned : Sail.BitVec.access (s.pc + (24#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
      rw [himm, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hno := hpl.1.noWrap; simp only [fetchTextBytes] at hno
      have hnat : (base + BitVec.ofNat 64 (0x20 + 24)).toNat = base.toNat + (0x20 + 24) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hev : (base + BitVec.ofNat 64 (0x20 + 24))[0] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
        have h4 := hpl.2.1
        exact decide_eq_false (by omega)
      simp [Sail.BitVec.access, hev]
    have hexec : (executeSupported (iBltu .minimal)).run next =
        .ok (.Retire_Success ())
          (if decide ((s.reg 12#5).toNat < (s.reg 13#5).toNat) then setNextPC next (s.pc + 24#64) else next) := by
      have he := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 24#13 13#5 12#5 haligned
      rw [himm] at he
      by_cases hlt : (s.reg 12#5).toNat < (s.reg 13#5).toNat
      · simp only [hlt, decide_true, ↓reduceIte] at he ⊢; exact he
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at he ⊢; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_branch m s hagree hboard 4 (iBltu .minimal) (decide ((s.reg 12#5).toNat < (s.reg 13#5).toNat))
        (s.pc + 24#64) hexec
    have hcpu : { s with pc := if decide ((s.reg 12#5).toNat < (s.reg 13#5).toNat) = true then s.pc + 24#64 else pc' } =
        cpuStep s (iBltu .minimal) := by
      rw [cpuStep_iBltu, himm]
      by_cases hlt : (s.reg 12#5).toNat < (s.reg 13#5).toNat <;> simp [hlt, pc']
    rw [hcpu] at hag'
    exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      0x00d66c63#32 hread4 hnrvc (iBltu .minimal) (dec_bltu_n m hboard) hret, hb', hag'⟩

private theorem step_remu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p)
    (hft4 : off + 4 ≤ fetchTextBytes p)
    (hw : lWord p off = 0x02e67633#32)
    (hnrvc_h : isRVC (lHalf p off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnz : s.reg 14#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iRemu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRemu) := by
  have hread4 : readValue s.mem s.pc 4 = 0x02e67633#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft4
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let v : Addr := BitVec.ofNat 64 ((s.reg 12#5).toNat % (s.reg 14#5).toNat)
  have hexec : (executeSupported iRemu).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 v) :=
    exec_REMU next s (hagree.regs.next pc') 14#5 12#5 12#5 hnz
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iRemu 12#5 v hexec
  have hcpu : cpuPut (cpuAdvance s 4) 12#5 v = cpuStep s iRemu := by
    dsimp only [cpuStep, iRemu]; simp [hnz, v]
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x02e67633#32 hread4 hnrvc iRemu (dec_remu m hboard) hret, hb', hag'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 4 ≤ presetTextBytes p)
    (hft4 : off + 4 ≤ fetchTextBytes p)
    (hw : lWord p off = 0x00c8b023#32)
    (hnrvc_h : isRVC (lHalf p off) = false)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha17 : s.reg 17#5 = addr (a.state + nextWithdrawalBuilderIndexOffset a.preset))
    (hfit : Fits (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8)
    (hal : (a.state + nextWithdrawalBuilderIndexOffset a.preset) % 8 = 0)
    (hwin : RAMWindow (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00c8b023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff.2).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc_h
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hft4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hft4
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) := by
    rw [h0, BitVec.add_zero, ha17]
  have hal_a : (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.state + nextWithdrawalBuilderIndexOffset a.preset < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 12#5 17#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00c8b023#32 hread4 hnrvc iSd (dec_sd m hboard) hret, hb', hag'⟩

private theorem step_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (v : BitVec 6) (w16 : BitVec 16)
    (hw : lHalf p off = w16)
    (hrvc : isRVC w16 = true)
    (hdec : (ext_decode_compressed w16).run m = .ok (iLi v) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iLi v)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iLi v)) := by
  have hread2 : readValue s.mem s.pc 2 = w16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2' : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 hmod2' hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let imm12 : BitVec 12 := v.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, zreg, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iLi v)).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, imm12, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = v.signExtend 64 := by
    dsimp only [imm12]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 (v.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 0#5 10#5 .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    simpa [exp, zreg, zero_extend, Sail.BitVec.zeroExtend, h0, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 (iLi v) exp 10#5 (v.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    w16 hread2 hrvc (iLi v) hdec hret, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (off : Nat) (hoff : off % 2 = 0 ∧ off + 2 ≤ presetTextBytes p)
    (halign : off % 4 = 0 → off + 4 ≤ fetchTextBytes p)
    (hw : lHalf p off = 0x8082#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff.2).trans hw
  have hft2 : off + 2 ≤ fetchTextBytes p := by cases p <;> dsimp only [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hft2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ hpl.1.offset (halign h4)
    · have hmod2 : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 hmod2 hpl.1 (by omega)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoff.1 hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hft2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    by_cases h4 : off % 4 = 0
    · exact hpc ▸ code_canReadSpan him hpl.1 (halign h4)
    · have hmod2' : off % 4 = 2 := by omega
      have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
        hpc ▸ pc_align4_false hpl.2.1 hmod2' hpl.1 (by omega)
      rw [hna] at hal; cases hal
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported iRet).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    simp [executeSupported, executeScalar, zreg, zeros, zero_extend, Sail.BitVec.zeroExtend]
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

/-! ## Sub-Chain Helpers (`addrLoadSteps` and `ret_tail_exec`) -/

/-- Load `addr (a.state + offset)` into `a7` (`x17`) at `startOff`:
    - `mainnet`: `lui a7, 0x29c` (4B) → `addi a7, a7, imm` (4B) → `c.add a7, a0` (2B) [10B total]
    - `minimal`: `c.lui a7, 0x3` (2B) → `addi a7, a7, imm` (4B) → `c.add a7, a0` (2B) [8B total]. -/
private def addr1EndOff : Preset → Nat | .mainnet => 0x0a | .minimal => 0x08

private theorem load_count_addr_exec {canRead : Addr → Nat → Bool}
    (p : Preset) (m0 : SailMachine) (s0 : CPU) (e : Env) (a : Args)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees canRead m0 s0)
    (hpl0 : CodePlaced p e.base s0.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 0)
    (h10 : s0.reg 10#5 = addr a.state)
    (h11 : s0.reg 11#5 = addr a.processed_builders_sweep_count)
    (h1 : s0.reg 1#5 = e.cpu.reg 1#5)
    (h2 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpr : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mMid sMid evs,
      (∀ mf f tailEvs,
        SailWalk canRead mMid sMid mf f tailEvs →
        SailWalk canRead m0 s0 mf f (evs ++ tailEvs)) ∧
      ScalarBoard mMid ∧ StateAgrees canRead mMid sMid ∧
      sMid.pc = e.base + BitVec.ofNat 64 (addr1EndOff p) ∧
      sMid.mem = s0.mem ∧
      sMid.reg 17#5 = addr (a.state + buildersCountOffset p) ∧
      sMid.reg 10#5 = addr a.state ∧
      sMid.reg 11#5 = addr a.processed_builders_sweep_count ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.accesses = [] ∧ ev.target = none) := by
  cases p
  · obtain ⟨m1, hs0, hb1, hv1⟩ := step_luiM m0 s0 e.base hb0 hv0 hpl0 him 0 (by decide) mw_00 (by decide) hpc0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 iLuiM := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iLuiM, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := hs1_mem ▸ hpl0
    have hs1_17 : s1.reg 17#5 = 0x29c000#64 := by rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_eq _ (by decide)]
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10]
    have hs1_11 : s1.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h11]
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h2]
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hpr r hr
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi .mainnet m1 s1 e.base hb1 hv1 hs1_pl him 0x04 (by decide)
      0x500#12 0x50088893#32 mw_04 (by decide) (dec_addi_500 m1 hb1) hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x500#12) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ hpl0
    have hs2_17 : s2.reg 17#5 = 0x29c500#64 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17]; decide
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_cadd .mainnet m2 s2 e.base hb2 hv2 hs2_pl him 0x08 (by decide)
      (fun _ => by decide) mh_08 hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iCadd := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (addr1EndOff .mainnet) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_17 : s3.reg 17#5 = addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10]
      simp [addr, Lantern.Reference.addr, buildersCountOffset, buildersOffset, BitVec.add_comm, BitVec.ofNat_add]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iLuiM, none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 0x500#12), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd, none⟩
    refine ⟨m3, s3, [ev0, ev1, ev2],
      fun _ _ _ hw => .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 (.step rfl hs2 hs3_def hv3 hw)),
      hb3, hv3, hs3_pc, hs3_mem, hs3_17, hs3_10, hs3_11, hs3_1, hs3_2, hs3_pr, rfl, ?_, ?_⟩
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> first | exact h2 | exact hs1_2 | exact hs2_2
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · obtain ⟨m1, hs0, hb1, hv1⟩ := step_cluiN m0 s0 e.base hb0 hv0 hpl0 him 0 (by decide) (fun _ => by decide) nw_00 hpc0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 iCluiN := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iCluiN, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .minimal e.base s1.mem := hs1_mem ▸ hpl0
    have hs1_17 : s1.reg 17#5 = 0x3000#64 := by rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_eq _ (by decide)]
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10]
    have hs1_11 : s1.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h11]
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h2]
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hpr r hr
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi .minimal m1 s1 e.base hb1 hv1 hs1_pl him 0x02 (by decide)
      0x980#12 0x98088893#32 nw_02 (by decide) (dec_addi_980 m1 hb1) hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x980#12) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ hpl0
    have hs2_17 : s2.reg 17#5 = 0x2980#64 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17]; decide
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_cadd .minimal m2 s2 e.base hb2 hv2 hs2_pl him 0x06 (by decide)
      (fun _ => by decide) nh_06 hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iCadd := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (addr1EndOff .minimal) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_17 : s3.reg 17#5 = addr (a.state + buildersCountOffset .minimal) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10]
      simp [addr, Lantern.Reference.addr, buildersCountOffset, buildersOffset, BitVec.add_comm, BitVec.ofNat_add]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iCluiN, none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 0x980#12), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd, none⟩
    refine ⟨m3, s3, [ev0, ev1, ev2],
      fun _ _ _ hw => .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 (.step rfl hs2 hs3_def hv3 hw)),
      hb3, hv3, hs3_pc, hs3_mem, hs3_17, hs3_10, hs3_11, hs3_1, hs3_2, hs3_pr, rfl, ?_, ?_⟩
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> first | exact h2 | exact hs1_2 | exact hs2_2
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Load `addr (a.state + nextWithdrawalBuilderIndexOffset p)` into `a7` (`x17`) starting at `addr2Off p` or `addr3Off p`. -/
private def addrNextLen : Preset → Nat | .mainnet => 0x0a | .minimal => 0x08

private theorem load_next_addr_exec {canRead : Addr → Nat → Bool}
    (p : Preset) (isTail : Bool) (m0 : SailMachine) (s0 : CPU) (e : Env) (a : Args)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees canRead m0 s0)
    (hpl0 : CodePlaced p e.base s0.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (if isTail then addr3Off p else addr2Off p))
    (h10 : s0.reg 10#5 = addr a.state)
    (h11 : s0.reg 11#5 = addr a.processed_builders_sweep_count)
    (h12 : s0.reg 12#5 = s0.reg 12#5)
    (h14 : s0.reg 14#5 = s0.reg 14#5)
    (h1 : s0.reg 1#5 = e.cpu.reg 1#5)
    (h2 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpr : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mMid sMid evs,
      (∀ mf f tailEvs,
        SailWalk canRead mMid sMid mf f tailEvs →
        SailWalk canRead m0 s0 mf f (evs ++ tailEvs)) ∧
      ScalarBoard mMid ∧ StateAgrees canRead mMid sMid ∧
      sMid.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off p else addr2Off p) + addrNextLen p) ∧
      sMid.mem = s0.mem ∧
      sMid.reg 17#5 = addr (a.state + nextWithdrawalBuilderIndexOffset p) ∧
      sMid.reg 10#5 = addr a.state ∧
      sMid.reg 11#5 = addr a.processed_builders_sweep_count ∧
      sMid.reg 12#5 = s0.reg 12#5 ∧
      sMid.reg 14#5 = s0.reg 14#5 ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.accesses = [] ∧ ev.target = none) := by
  let _ := h12; let _ := h14
  cases p
  · have hstep0 : ∃ m1, stepScalar.run m0 = .ok (some iLuiM) m1 ∧
        ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 iLuiM) := by
      cases isTail
      · exact step_luiM m0 s0 e.base hb0 hv0 hpl0 him 0x10 (by decide) mw_10 (by decide) (by simpa [addr2Off] using hpc0)
      · exact step_luiM m0 s0 e.base hb0 hv0 hpl0 him 0x2c (by decide) mw_2c (by decide) (by simpa [addr3Off] using hpc0)
    obtain ⟨m1, hs0, hb1, hv1⟩ := hstep0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 iLuiM := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off .mainnet else addr2Off .mainnet) + 4) := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iLuiM, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := hs1_mem ▸ hpl0
    have hs1_17 : s1.reg 17#5 = 0x29c000#64 := by rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_eq _ (by decide)]
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10]
    have hs1_11 : s1.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h11]
    have hs1_12 : s1.reg 12#5 = s0.reg 12#5 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_14 : s1.reg 14#5 = s0.reg 14#5 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h2]
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iLuiM, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hpr r hr
    have hstep1 : ∃ m2, stepScalar.run m1 = .ok (some (iAddi 0x508#12)) m2 ∧
        ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 (iAddi 0x508#12)) := by
      cases isTail
      · exact step_addi .mainnet m1 s1 e.base hb1 hv1 hs1_pl him 0x14 (by decide)
          0x508#12 0x50888893#32 mw_14 (by decide) (dec_addi_508 m1 hb1) (by simpa [addr2Off] using hs1_pc)
      · exact step_addi .mainnet m1 s1 e.base hb1 hv1 hs1_pl him 0x30 (by decide)
          0x508#12 0x50888893#32 mw_30 (by decide) (dec_addi_508 m1 hb1) (by simpa [addr3Off] using hs1_pc)
    obtain ⟨m2, hs1, hb2, hv2⟩ := hstep1
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x508#12) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off .mainnet else addr2Off .mainnet) + 8) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := hs2_mem ▸ hpl0
    have hs2_17 : s2.reg 17#5 = 0x29c508#64 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17]; decide
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_12 : s2.reg 12#5 = s0.reg 12#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
    have hs2_14 : s2.reg 14#5 = s0.reg 14#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_14]
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    have hstep2 : ∃ m3, stepScalar.run m2 = .ok (some iCadd) m3 ∧
        ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 iCadd) := by
      cases isTail
      · exact step_cadd .mainnet m2 s2 e.base hb2 hv2 hs2_pl him 0x18 (by decide) (fun _ => by decide) mh_18
          (by simpa [addr2Off] using hs2_pc)
      · exact step_cadd .mainnet m2 s2 e.base hb2 hv2 hs2_pl him 0x34 (by decide) (fun _ => by decide) mh_34
          (by simpa [addr3Off] using hs2_pc)
    obtain ⟨m3, hs2, hb3, hv3⟩ := hstep2
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iCadd := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off .mainnet else addr2Off .mainnet) + addrNextLen .mainnet) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_17 : s3.reg 17#5 = addr (a.state + nextWithdrawalBuilderIndexOffset .mainnet) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10]
      simp [addr, Lantern.Reference.addr, nextWithdrawalBuilderIndexOffset, BitVec.add_comm, BitVec.ofNat_add]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_12 : s3.reg 12#5 = s0.reg 12#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
    have hs3_14 : s3.reg 14#5 = s0.reg 14#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_14]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iLuiM, none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 0x508#12), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd, none⟩
    refine ⟨m3, s3, [ev0, ev1, ev2],
      fun _ _ _ hw => .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 (.step rfl hs2 hs3_def hv3 hw)),
      hb3, hv3, hs3_pc, hs3_mem, hs3_17, hs3_10, hs3_11, hs3_12, hs3_14, hs3_1, hs3_2, hs3_pr, rfl, ?_, ?_⟩
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> first | exact h2 | exact hs1_2 | exact hs2_2
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · have hstep0 : ∃ m1, stepScalar.run m0 = .ok (some iCluiN) m1 ∧
        ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 iCluiN) := by
      cases isTail
      · exact step_cluiN m0 s0 e.base hb0 hv0 hpl0 him 0x0e
          (by decide) (fun h => absurd h (by decide)) nw_0e (by simpa [addr2Off] using hpc0)
      · exact step_cluiN m0 s0 e.base hb0 hv0 hpl0 him 0x28
          (by decide) (fun _ => by decide) nw_28 (by simpa [addr3Off] using hpc0)
    obtain ⟨m1, hs0, hb1, hv1⟩ := hstep0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s0 iCluiN := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off .minimal else addr2Off .minimal) + 2) := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuStep_iCluiN, cpuPut_mem, cpuAdvance_mem]
    have hs1_pl : CodePlaced .minimal e.base s1.mem := hs1_mem ▸ hpl0
    have hs1_17 : s1.reg 17#5 = 0x3000#64 := by rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_eq _ (by decide)]
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h10]
    have hs1_11 : s1.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h11]
    have hs1_12 : s1.reg 12#5 = s0.reg 12#5 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_14 : s1.reg 14#5 = s0.reg 14#5 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h2]
    have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs1_def, cpuStep_iCluiN, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hpr r hr
    have hstep1 : ∃ m2, stepScalar.run m1 = .ok (some (iAddi 0x988#12)) m2 ∧
        ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 (iAddi 0x988#12)) := by
      cases isTail
      · exact step_addi .minimal m1 s1 e.base hb1 hv1 hs1_pl him 0x10 (by decide)
          0x988#12 0x98888893#32 nw_10 (by decide) (dec_addi_988 m1 hb1) (by simpa [addr2Off] using hs1_pc)
      · exact step_addi .minimal m1 s1 e.base hb1 hv1 hs1_pl him 0x2a (by decide)
          0x988#12 0x98888893#32 nw_2a (by decide) (dec_addi_988 m1 hb1) (by simpa [addr3Off] using hs1_pc)
    obtain ⟨m2, hs1, hb2, hv2⟩ := hstep1
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (iAddi 0x988#12) := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off .minimal else addr2Off .minimal) + 6) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .minimal e.base s2.mem := hs2_mem ▸ hpl0
    have hs2_17 : s2.reg 17#5 = 0x2988#64 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), hs1_17]; decide
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
    have hs2_11 : s2.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
    have hs2_12 : s2.reg 12#5 = s0.reg 12#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
    have hs2_14 : s2.reg 14#5 = s0.reg 14#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_14]
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs1_pr r hr
    have hstep2 : ∃ m3, stepScalar.run m2 = .ok (some iCadd) m3 ∧
        ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 iCadd) := by
      cases isTail
      · exact step_cadd .minimal m2 s2 e.base hb2 hv2 hs2_pl him 0x14 (by decide) (fun _ => by decide) nh_14
          (by simpa [addr2Off] using hs2_pc)
      · exact step_cadd .minimal m2 s2 e.base hb2 hv2 hs2_pl him 0x2e (by decide) (fun _ => by decide) nh_2e
          (by simpa [addr3Off] using hs2_pc)
    obtain ⟨m3, hs2, hb3, hv3⟩ := hstep2
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iCadd := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 ((if isTail then addr3Off .minimal else addr2Off .minimal) + addrNextLen .minimal) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuStep_iCadd, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_17 : s3.reg 17#5 = addr (a.state + nextWithdrawalBuilderIndexOffset .minimal) := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10]
      simp [addr, Lantern.Reference.addr, nextWithdrawalBuilderIndexOffset, BitVec.add_comm, BitVec.ofNat_add]
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
    have hs3_12 : s3.reg 12#5 = s0.reg 12#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
    have hs3_14 : s3.reg 14#5 = s0.reg 14#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_14]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCadd, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    let ev0 : Event := ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 iCluiN, none⟩
    let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iAddi 0x988#12), none⟩
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCadd, none⟩
    refine ⟨m3, s3, [ev0, ev1, ev2],
      fun _ _ _ hw => .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 (.step rfl hs2 hs3_def hv3 hw)),
      hb3, hv3, hs3_pc, hs3_mem, hs3_17, hs3_10, hs3_11, hs3_12, hs3_14, hs3_1, hs3_2, hs3_pr, rfl, ?_, ?_⟩
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> first | exact h2 | exact hs1_2 | exact hs2_2
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Return tail (`c.li a0, v; c.jr ra`) at `ret0Off p` (`v = 0#6`) or `ret4Off p` (`v = 4#6`). -/
private theorem ret_tail_exec {canRead : Addr → Nat → Bool}
    (p : Preset) (isFour : Bool) (mMid : SailMachine) (sMid : CPU) (e : Env)
    (hb : ScalarBoard mMid) (hv : StateAgrees canRead mMid sMid)
    (hpl : CodePlaced p e.base sMid.mem)
    (him : ∀ q, Within e.base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : sMid.pc = e.base + BitVec.ofNat 64 (if isFour then ret4Off p else ret0Off p))
    (hsp : sMid.reg 2#5 = e.cpu.reg 2#5)
    (h1 : sMid.reg 1#5 = e.cpu.reg 1#5)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hpr : ∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    let v : BitVec 6 := if isFour then 4#6 else 0#6
    ∃ fSail fCpu evs,
      SailWalk canRead mMid sMid fSail fCpu evs ∧
      evs.length = 2 ∧
      fCpu.reg 10#5 = v.signExtend 64 ∧
      fCpu.mem = sMid.mem ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] := by
  let v : BitVec 6 := if isFour then 4#6 else 0#6
  have hstep0 : ∃ m1, stepScalar.run mMid = .ok (some (iLi v)) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep sMid (iLi v)) := by
    cases p <;> cases isFour
    · exact step_li .mainnet mMid sMid e.base hb hv hpl him 0x3a (by decide) (fun h => absurd h (by decide))
        0#6 0x4501#16 mh_3a (by decide) (dec_li0 mMid hb) (by simpa [ret0Off] using hpc)
    · exact step_li .mainnet mMid sMid e.base hb hv hpl him 0x3e (by decide) (fun h => absurd h (by decide))
        4#6 0x4511#16 mh_3e (by decide) (dec_li4 mMid hb) (by simpa [ret4Off] using hpc)
    · exact step_li .minimal mMid sMid e.base hb hv hpl him 0x34 (by decide) (fun _ => by decide)
        0#6 0x4501#16 nh_34 (by decide) (dec_li0 mMid hb) (by simpa [ret0Off] using hpc)
    · exact step_li .minimal mMid sMid e.base hb hv hpl him 0x38 (by decide) (fun _ => by decide)
        4#6 0x4511#16 nh_38 (by decide) (dec_li4 mMid hb) (by simpa [ret4Off] using hpc)
  obtain ⟨m1, hs0, hb1, hv1⟩ := hstep0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep sMid (iLi v) := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 ((if isFour then ret4Off p else ret0Off p) + 2) := by
    rw [hs1_def, cpuStep_iLi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = sMid.mem := by rw [hs1_def, cpuStep_iLi, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced p e.base s1.mem := hs1_mem ▸ hpl
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iLi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iLi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_1]; exact hra_even
  have hstep1 : ∃ m2, stepScalar.run m1 = .ok (some iRet) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 iRet) := by
    cases p <;> cases isFour
    · exact step_ret .mainnet m1 s1 e.base hb1 hv1 hs1_pl him 0x3c (by decide) (fun _ => by decide)
        mh_3c (by simpa [ret0Off] using hs1_pc) hs1_ra_even
    · exact step_ret .mainnet m1 s1 e.base hb1 hv1 hs1_pl him 0x40 (by decide) (fun _ => by decide)
        mh_40 (by simpa [ret4Off] using hs1_pc) hs1_ra_even
    · exact step_ret .minimal m1 s1 e.base hb1 hv1 hs1_pl him 0x36 (by decide) (fun h => absurd h (by decide))
        nh_36 (by simpa [ret0Off] using hs1_pc) hs1_ra_even
    · exact step_ret .minimal m1 s1 e.base hb1 hv1 hs1_pl him 0x3a (by decide) (fun h => absurd h (by decide))
        nh_3a (by simpa [ret4Off] using hs1_pc) hs1_ra_even
  obtain ⟨m2, hs1, _hb2, hv2⟩ := hstep1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iRet := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  let ev0 : Event := ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid (iLi v), none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iRet, none⟩
  have hwalk : SailWalk canRead mMid sMid m2 s2 [ev0, ev1] :=
    .step rfl hs0 hs1_def hv1 (.last rfl hs1 hs2_def hv2)
  have hev0 : ev0 = ⟨sMid.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt, hsp]
  have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
  have h10_2 : s2.reg 10#5 = v.signExtend 64 := by
    rw [hs2_def, cpuStep_iRet]; change s1.reg 10#5 = v.signExtend 64
    rw [hs1_def, cpuStep_iLi]; exact cpuPut_reg_eq _ (by decide) _
  have hmem_2 : s2.mem = sMid.mem := by rw [hs2_def, cpuStep_iRet]; exact hs1_mem
  have hret_2 : Returned e ⟨m2, s2⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hs2_def, cpuStep_iRet]; change s1.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hs1_1]; exact mask1_eq_of_even _ hra_even
    · intro r hr
      have ⟨h0, hne10, _, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iRet]; change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs1_def, cpuStep_iLi, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]
      exact hpr r hr
  refine ⟨m2, s2, [ev0, ev1], hwalk, rfl, h10_2, hmem_2, hret_2, ?_, ?_, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> first | exact (by rw [hev0]) | exact (by rw [hev1])
  · simp [dataBytes, hev0, hev1]
  · simp [dataBytes, hev0, hev1]
  · simp [calls, hev0, hev1]

/-! ## Shared Guarantees Helpers -/

private theorem guarantees_stack_of_eq {e : Env} {fCpu : CPU} {evs : List Event}
    (h : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) : (project e fCpu evs).stack ≤ 0 := by
  dsimp only [project]
  exact stackUse_le_of_all e evs 0 fun ev hev => by
    rw [h ev hev, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl, BitVec.sub_self]; decide

/-! ## Full Function Evaluation -/

private theorem dataBytes_eq_nil_of_empty (e : Env) (w : Bool) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.accesses = [] ∧ ev.target = none) : dataBytes e w evs = [] := by
  dsimp only [dataBytes]
  have hnil : evs.flatMap Event.accesses = [] := by
    rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (h ev hev).1
  rw [hnil]; rfl

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset) :
    ∃ fSail fCpu evs,
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        (if buildersCount m a = 0 then
          ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e)
        else
          (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e)) ∧
      (project e fCpu evs).writes =
        (if buildersCount m a = 0 ∨ 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a then []
        else
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e)) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).effects = [] ∧
      (project e fCpu evs).steps =
        (if buildersCount m a = 0 then 7
        else if 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a then 14
        else 19) := by
  rcases hent with ⟨_hSal, hSFit, _hCal, hCFit, _hApart⟩
  obtain ⟨v, _hv, hpv, him⟩ := hvMatch
  have hText : e.textBytes = presetTextBytes a.preset := hpv ▸ him.1
  have hOff : e.entryOffset = 0 := him.2.1
  have hView0 : StateAgrees e.canRead e.sail e.cpu := him.2.2.1 ▸ hadm.view
  have hBoard0 : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    him.2.2.2.1 ▸ hadm.board
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hpv ▸ (him.2.2.2.2.1 ▸ hadm.placed)
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hpv ▸ (him.2.2.2.2.2.1 ▸ hadm.imageRead)
  obtain ⟨hb0, hRamAll⟩ := hBoard0
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hOff]
  have h10_0 : e.cpu.reg 10#5 = addr a.state := by
    simpa [argsList, UpdateNextWithdrawalBuilderIndex.argsList, addr] using
      hadm.argRegs 0 (by simp [argsList, UpdateNextWithdrawalBuilderIndex.argsList])
  have h11_0 : e.cpu.reg 11#5 = addr a.processed_builders_sweep_count := by
    simpa [argsList, UpdateNextWithdrawalBuilderIndex.argsList, addr] using
      hadm.argRegs 1 (by simp [argsList, UpdateNextWithdrawalBuilderIndex.argsList])
  have hRaEven : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  -- Mem read/write capabilities
  have hCntFit := fits_builders_count a hSFit
  have hCntAl : (a.state + buildersCountOffset a.preset) % 8 = 0 := by
    cases a.preset <;> simp [buildersCountOffset, buildersOffset] at _hSal ⊢ <;> omega
  have hCntCan : ∀ j < 8, e.canRead (addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_builders_count a hSFit j hj))
  have hCntWin : RAMWindow (addr (a.state + buildersCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hCntFit hCntCan
  have hCntSpan : canReadSpan e.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 hCntCan
  have hNextFit := fits_next_idx a hSFit
  have hNextAl : (a.state + nextWithdrawalBuilderIndexOffset a.preset) % 8 = 0 := by
    cases a.preset <;> simp [nextWithdrawalBuilderIndexOffset] at _hSal ⊢ <;> omega
  have hNextCan : ∀ j < 8, e.canRead (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_next_idx a hSFit j hj))
  have hNextWin : RAMWindow (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hNextFit hNextCan
  have hNextSpan : canReadSpan e.canRead (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 hNextCan
  have hNextCanW : ∀ j < 8, e.canRead (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hadm.writePerm _ (within_next_idx a hSFit j hj)).1
  have hNextWinW : RAMWindow (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hNextFit hNextCanW
  have hSweepCan : ∀ j < 8, e.canRead (addr a.processed_builders_sweep_count + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (within_sweep_count a hCFit j hj))
  have hSweepWin : RAMWindow (addr a.processed_builders_sweep_count) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hCFit hSweepCan
  have hSweepSpan : canReadSpan e.canRead (addr a.processed_builders_sweep_count) 8 = true :=
    canReadSpan_of_all _ 8 hSweepCan
  have hMod : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hMem0 : e.cpu.mem = m := funext hMod
  let cntNat := buildersCount m a
  let cntVal : BitVec 64 := BitVec.ofNat 64 cntNat
  have hCntRead : read64Mem e.cpu.mem (addr (a.state + buildersCountOffset a.preset)) = cntVal := by
    rw [hMem0]; exact read64Mem_eq_ofNat_u64At m _ hCntFit
  let curIdxNat := nextBuilderIndex m a
  let curIdxVal : BitVec 64 := BitVec.ofNat 64 curIdxNat
  have hCurRead : read64Mem e.cpu.mem (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) = curIdxVal := by
    rw [hMem0]; exact read64Mem_eq_ofNat_u64At m _ hNextFit
  let sweepNat := sweepCount m a
  let sweepVal : BitVec 64 := BitVec.ofNat 64 sweepNat
  have hSweepRead : read64Mem e.cpu.mem (addr a.processed_builders_sweep_count) = sweepVal := by
    rw [hMem0]; exact read64Mem_eq_ofNat_u64At m _ hCFit
  have hCnt_toNat : cntVal.toNat = cntNat := by
    dsimp only [cntVal, cntNat, buildersCount]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _)]
  have hCur_toNat : curIdxVal.toNat = curIdxNat := by
    dsimp only [curIdxVal, curIdxNat, nextBuilderIndex]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _)]
  have hSweep_toNat : sweepVal.toNat = sweepNat := by
    dsimp only [sweepVal, sweepNat, sweepCount]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _)]
  -- Step block 1: materialize addr (a.state + buildersCountOffset a.preset) in a7
  obtain ⟨m3, s3, evs1, hWalk1, hb3, hv3, hs3_pc, hs3_mem, hs3_17, hs3_10, hs3_11, hs3_1, hs3_2, hs3_pr,
      hLen1, hSp1, hAcc1⟩ :=
    load_count_addr_exec a.preset e.sail e.cpu e a hb0 hView0 hPl0 hIm0 hPc0 h10_0 h11_0 rfl rfl (fun _ _ => rfl)
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hPl0
  -- Step 3: ld a4, 0(a7)
  have hstep_ld14 : ∃ m4, stepScalar.run m3 = .ok (some iLd14) m4 ∧
      ScalarBoard m4 ∧ StateAgrees e.canRead m4 (cpuStep s3 iLd14) := by
    cases hPre : a.preset
    · exact step_ld_a7 .mainnet m3 s3 e.base hb3 hv3 (hPre ▸ hs3_pl) (hPre ▸ hIm0) 0x0a (by decide) 14#5
        0x0008b703#32 mw_0a (by decide) (dec_ld14 m3 hb3) (by simpa [hPre, addr1EndOff] using hs3_pc)
        (a.state + buildersCountOffset a.preset) hs3_17 hCntFit hCntAl hCntWin hCntSpan
    · exact step_ld_a7 .minimal m3 s3 e.base hb3 hv3 (hPre ▸ hs3_pl) (hPre ▸ hIm0) 0x08 (by decide) 14#5
        0x0008b703#32 nw_08 (by decide) (dec_ld14 m3 hb3) (by simpa [hPre, addr1EndOff] using hs3_pc)
        (a.state + buildersCountOffset a.preset) hs3_17 hCntFit hCntAl hCntWin hCntSpan
  obtain ⟨m4, hs3, hb4, hv4⟩ := hstep_ld14
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 iLd14 := ⟨_, rfl⟩
  rw [← hs4_def] at hv4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (beqzOff a.preset) := by
    rw [hs4_def, cpuStep_iLd14, cpuPut_pc]; dsimp only [cpuAdvance]
    cases hPre : a.preset <;> · rw [hPre] at hs3_pc; rw [hs3_pc, addr1EndOff, beqzOff, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuStep_iLd14, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hPl0
  have hs4_14 : s4.reg 14#5 = cntVal := by
    rw [hs4_def, cpuStep_iLd14, cpuPut_reg_eq _ (by decide), hs3_mem, hs3_17, hCntRead]
  have hs4_10 : s4.reg 10#5 = addr a.state := by
    rw [hs4_def, cpuStep_iLd14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
  have hs4_11 : s4.reg 11#5 = addr a.processed_builders_sweep_count := by
    rw [hs4_def, cpuStep_iLd14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_def, cpuStep_iLd14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_def, cpuStep_iLd14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
    rw [hs4_def, cpuStep_iLd14, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs3_pr r hr
  -- Step 4: c.beqz a4, ret0Off
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_beqz a.preset m4 s4 e.base hb4 hv4 hs4_pl hIm0 hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 (iBeqz a.preset) := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuStep_iBeqz, hs4_mem]
  have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hPl0
  have hs5_14 : s5.reg 14#5 = cntVal := by rw [hs5_def, cpuStep_iBeqz]; exact hs4_14
  have hs5_10 : s5.reg 10#5 = addr a.state := by rw [hs5_def, cpuStep_iBeqz]; exact hs4_10
  have hs5_11 : s5.reg 11#5 = addr a.processed_builders_sweep_count := by rw [hs5_def, cpuStep_iBeqz]; exact hs4_11
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuStep_iBeqz]; exact hs4_1
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuStep_iBeqz]; exact hs4_2
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs5_def, cpuStep_iBeqz]; exact hs4_pr r hr
  let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iLd14, none⟩
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iBeqz a.preset), none⟩
  have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5, [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩], none⟩ := by
    simp [ev3, dataAccessesAt, hs3_17, hs3_2]
  have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev4, dataAccessesAt, hs4_2]
  have hCntEqZero : cntVal = 0#64 ↔ buildersCount m a = 0 := by
    constructor
    · intro h; change cntNat = 0; rw [← hCnt_toNat, h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hCnt_toNat]; exact h
  by_cases hZero : buildersCount m a = 0
  · -- Branch 1: builders.count = 0 -> c.beqz taken -> ret0Off
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (ret0Off a.preset) := by
      have hc : s4.reg 14#5 = 0#64 := hs4_14.trans (hCntEqZero.mpr hZero)
      rw [hs5_def, cpuStep_iBeqz]
      simp only [hc, ↓reduceIte]
      cases hPre : a.preset <;> · have h' := hPre ▸ hs4_pc; rw [h', beqzOff, ret0Off, BitVec.add_assoc]; rfl
    obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet,
        hTailSp, hTailRd, hTailWr, hTailCalls⟩ :=
      ret_tail_exec a.preset false m5 s5 e hb5 hv5 hs5_pl hIm0 (by simpa using hs5_pc)
        hs5_2 hs5_1 hRaEven hs5_pr
    let allEvs := evs1 ++ [ev3, ev4] ++ tailEvs
    have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
      simpa [allEvs, List.append_assoc] using
        hWalk1 fSail fCpu ([ev3, ev4] ++ tailEvs) (.step rfl hs3 hs4_def hv4 (.step rfl hs4 hs5_def hv5 hTailWalk))
    have hRds : (project e fCpu allEvs).reads =
        ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j).filter
          (pubFilter e) := by
      change dataBytes e false ((evs1 ++ [ev3, ev4]) ++ tailEvs) = _
      rw [dataBytes_append, dataBytes_append, hTailRd, List.append_nil]
      have h1_nil : dataBytes e false evs1 = [] := dataBytes_eq_nil_of_empty e false evs1 hAcc1
      rw [h1_nil, List.nil_append]
      simp [dataBytes, DataAccess.addresses, hev3, hev4]; rfl
    have hWrs : (project e fCpu allEvs).writes = [] := by
      change dataBytes e true ((evs1 ++ [ev3, ev4]) ++ tailEvs) = []
      rw [dataBytes_append, dataBytes_append, hTailWr, List.append_nil]
      have h1_nil : dataBytes e true evs1 = [] := dataBytes_eq_nil_of_empty e true evs1 hAcc1
      rw [h1_nil, List.nil_append]
      simp [dataBytes, hev3, hev4]
    have hCls : (project e fCpu allEvs).calls = [] := by
      change calls e ((evs1 ++ [ev3, ev4]) ++ tailEvs) = []
      rw [calls_append, calls_append, hTailCalls, List.append_nil]
      have h1_nil : calls e evs1 = [] := by
        simp only [calls, List.filterMap_eq_nil_iff]; intro ev hev; simp [(hAcc1 ev hev).2]
      rw [h1_nil, List.nil_append]
      simp [calls, hev3, hev4]
    have hMemF : fCpu.mem = m := by
      funext p; rw [hTailMem, hs5_mem, hMod]
    refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
    · refine
        { result := ?_
          writes := fun p hp => by change p ∈ (project e fCpu allEvs).writes at hp; rw [hWrs] at hp; cases hp
          reads := fun p hp => by
            change p ∈ (project e fCpu allEvs).reads at hp
            rw [hRds] at hp
            simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
            exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
          unchanged := fun p _ _ _ => congrFun hMemF p
          rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu allEvs).status = 0) hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by rw [hCls] at hc; cases hc
          stack := guarantees_stack_of_eq fun ev hev => by
            simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (hev | (rfl | rfl)) | hev
            · exact hSp1 ev hev
            · rw [hev3]
            · rw [hev4]
            · exact hTailSp ev hev
          steps := show allEvs.length ≤ stepBound m a from by simp [allEvs, hLen1, hTailLen, stepBound]
          effects := rfl }
      · have hexp := expectedNextWithdrawalBuilderIndex_zero hZero
        dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
        rw [hexp]
        refine ⟨?_, ?_, ?_⟩
        · simp [Status.OK, project, hTail10]
        · refine ⟨Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _, ?_⟩
          change u64At fCpu.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) = nextBuilderIndex m a
          rw [hMemF]; rfl
        · intro i _ _; exact congrFun hMemF _
    · simp [hZero, hRds]
    · simp [hZero, hWrs]
    · simp [allEvs, project, hZero, hLen1, hTailLen]
  · -- Branch 2: builders.count > 0 -> c.beqz fallthrough
    have hPos : 0 < buildersCount m a := Nat.pos_of_ne_zero hZero
    have hCntNz : cntVal ≠ 0#64 := fun h => hZero (hCntEqZero.mp h)
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (addr2Off a.preset) := by
      have hc : s4.reg 14#5 ≠ 0#64 := hs4_14 ▸ hCntNz
      rw [hs5_def, cpuStep_iBeqz]
      simp only [hc, ↓reduceIte]
      dsimp only [cpuAdvance]
      cases hPre : a.preset <;> · have h' := hPre ▸ hs4_pc; rw [h', addr2Off, BitVec.add_assoc]; rfl
    -- Step block 2: materialize addr (a.state + nextWithdrawalBuilderIndexOffset p) in a7
    obtain ⟨m8, s8, evs2, hWalk2, hb8, hv8, hs8_pc, hs8_mem, hs8_17, hs8_10, hs8_11, _, hs8_14,
        hs8_1, hs8_2, hs8_pr, hLen2, hSp2, hAcc2⟩ :=
      load_next_addr_exec a.preset false m5 s5 e a hb5 hv5 hs5_pl hIm0 (by simpa using hs5_pc)
        hs5_10 hs5_11 rfl rfl hs5_1 hs5_2 hs5_pr
    have hs8_pl : CodePlaced a.preset e.base s8.mem := hs8_mem ▸ hs5_pl
    -- Step 8: ld a3, 0(a7)
    have hstep_ld13 : ∃ m9, stepScalar.run m8 = .ok (some iLd13) m9 ∧
        ScalarBoard m9 ∧ StateAgrees e.canRead m9 (cpuStep s8 iLd13) := by
      cases hPre : a.preset
      · exact step_ld_a7 .mainnet m8 s8 e.base hb8 hv8 (hPre ▸ hs8_pl) (hPre ▸ hIm0) 0x1a (by decide) 13#5
          0x0008b683#32 mw_1a (by decide) (dec_ld13 m8 hb8) (by simpa [hPre, addr2Off, addrNextLen] using hs8_pc)
          (a.state + nextWithdrawalBuilderIndexOffset a.preset) hs8_17 hNextFit hNextAl hNextWin hNextSpan
      · exact step_ld_a7 .minimal m8 s8 e.base hb8 hv8 (hPre ▸ hs8_pl) (hPre ▸ hIm0) 0x16 (by decide) 13#5
          0x0008b683#32 nw_16 (by decide) (dec_ld13 m8 hb8) (by simpa [hPre, addr2Off, addrNextLen] using hs8_pc)
          (a.state + nextWithdrawalBuilderIndexOffset a.preset) hs8_17 hNextFit hNextAl hNextWin hNextSpan
    obtain ⟨m9, hs8, hb9, hv9⟩ := hstep_ld13
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 iLd13 := ⟨_, rfl⟩
    rw [← hs9_def] at hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (match a.preset with | .mainnet => 0x1e | .minimal => 0x1a) := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_pc]; dsimp only [cpuAdvance]
      cases hPre : a.preset <;> · have h' := hPre ▸ hs8_pc; dsimp only [addr2Off, addrNextLen] at h'; rw [h', BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_def, cpuStep_iLd13, cpuPut_mem, cpuAdvance_mem, hs8_mem, hs5_mem]
    have hs9_pl : CodePlaced a.preset e.base s9.mem := hs9_mem ▸ hPl0
    have hs9_13 : s9.reg 13#5 = curIdxVal := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_eq _ (by decide), hs8_mem, hs5_mem, hs8_17, hCurRead]
    have hs9_10 : s9.reg 10#5 = addr a.state := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_10]
    have hs9_11 : s9.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_11]
    have hs9_14 : s9.reg 14#5 = cntVal := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_14, hs5_14]
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_1]
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_2]
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs9_def, cpuStep_iLd13, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs8_pr r hr
    -- Step 9: c.ld a5, 0(a1)
    have hstep_cld15 : ∃ m10, stepScalar.run m9 = .ok (some iCld15) m10 ∧
        ScalarBoard m10 ∧ StateAgrees e.canRead m10 (cpuStep s9 iCld15) := by
      cases hPre : a.preset
      · exact step_cld15 .mainnet m9 s9 e.base a hb9 hv9 (hPre ▸ hs9_pl) (hPre ▸ hIm0) 0x1e
          (by decide) (by decide) mh_1e (by simpa [hPre] using hs9_pc)
          hs9_11 hCFit _hCal hSweepWin hSweepSpan
      · exact step_cld15 .minimal m9 s9 e.base a hb9 hv9 (hPre ▸ hs9_pl) (hPre ▸ hIm0) 0x1a
          (by decide) (by decide) nh_1a (by simpa [hPre] using hs9_pc)
          hs9_11 hCFit _hCal hSweepWin hSweepSpan
    obtain ⟨m10, hs9, hb10, hv10⟩ := hstep_cld15
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 iCld15 := ⟨_, rfl⟩
    rw [← hs10_def] at hv10
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (match a.preset with | .mainnet => 0x20 | .minimal => 0x1c) := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_pc]; dsimp only [cpuAdvance]
      cases hPre : a.preset <;> · have h' := hPre ▸ hs9_pc; rw [h', BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_def, cpuStep_iCld15, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_pl : CodePlaced a.preset e.base s10.mem := hs10_mem ▸ hPl0
    have hs10_15 : s10.reg 15#5 = sweepVal := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_eq _ (by decide), hs9_mem, hs9_11, hSweepRead]
    have hs10_13 : s10.reg 13#5 = curIdxVal := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_13]
    have hs10_14 : s10.reg 14#5 = cntVal := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_14]
    have hs10_10 : s10.reg 10#5 = addr a.state := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_10]
    have hs10_11 : s10.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_11]
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_1]
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_2]
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
      rw [hs10_def, cpuStep_iCld15, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs9_pr r hr
    -- Step 10: add a2, a3, a5
    have hstep_add12 : ∃ m11, stepScalar.run m10 = .ok (some iAdd12) m11 ∧
        ScalarBoard m11 ∧ StateAgrees e.canRead m11 (cpuStep s10 iAdd12) := by
      cases hPre : a.preset
      · exact step_add12 .mainnet m10 s10 e.base hb10 hv10 (hPre ▸ hs10_pl) (hPre ▸ hIm0) 0x20
          (by decide) (by decide) mw_20 (by decide) (by simpa [hPre] using hs10_pc)
      · exact step_add12 .minimal m10 s10 e.base hb10 hv10 (hPre ▸ hs10_pl) (hPre ▸ hIm0) 0x1c
          (by decide) (by decide) nw_1c (by decide) (by simpa [hPre] using hs10_pc)
    obtain ⟨m11, hs10, hb11, hv11⟩ := hstep_add12
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 iAdd12 := ⟨_, rfl⟩
    rw [← hs11_def] at hv11
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (bltuOff a.preset) := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_pc]; dsimp only [cpuAdvance]
      cases hPre : a.preset <;> · have h' := hPre ▸ hs10_pc; rw [h', bltuOff, BitVec.add_assoc]; rfl
    have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_def, cpuStep_iAdd12, cpuPut_mem, cpuAdvance_mem, hs10_mem]
    have hs11_pl : CodePlaced a.preset e.base s11.mem := hs11_mem ▸ hPl0
    have hs11_12 : s11.reg 12#5 = curIdxVal + sweepVal := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_eq _ (by decide), hs10_13, hs10_15]
    have hs11_13 : s11.reg 13#5 = curIdxVal := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_13]
    have hs11_14 : s11.reg 14#5 = cntVal := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_14]
    have hs11_10 : s11.reg 10#5 = addr a.state := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_10]
    have hs11_11 : s11.reg 11#5 = addr a.processed_builders_sweep_count := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_11]
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_1]
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_2]
    have hs11_pr : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne12, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs11_def, cpuStep_iAdd12, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]; exact hs10_pr r hr
    -- Step 11: bltu a2, a3, ret4Off
    obtain ⟨m12, hs11, hb12, hv12⟩ := step_bltu a.preset m11 s11 e.base hb11 hv11 hs11_pl hIm0 hs11_pc
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 (iBltu a.preset) := ⟨_, rfl⟩
    rw [← hs12_def] at hv12
    have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12_def, cpuStep_iBltu, hs11_mem]
    have hs12_pl : CodePlaced a.preset e.base s12.mem := hs12_mem ▸ hPl0
    have hs12_12 : s12.reg 12#5 = curIdxVal + sweepVal := by rw [hs12_def, cpuStep_iBltu]; exact hs11_12
    have hs12_14 : s12.reg 14#5 = cntVal := by rw [hs12_def, cpuStep_iBltu]; exact hs11_14
    have hs12_10 : s12.reg 10#5 = addr a.state := by rw [hs12_def, cpuStep_iBltu]; exact hs11_10
    have hs12_11 : s12.reg 11#5 = addr a.processed_builders_sweep_count := by rw [hs12_def, cpuStep_iBltu]; exact hs11_11
    have hs12_1 : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12_def, cpuStep_iBltu]; exact hs11_1
    have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12_def, cpuStep_iBltu]; exact hs11_2
    have hs12_pr : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs12_def, cpuStep_iBltu]; exact hs11_pr r hr
    let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iLd13, none⟩
    let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCld15, none⟩
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iAdd12, none⟩
    let ev11 : Event := ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iBltu a.preset), none⟩
    have hev8 : ev8 = ⟨s8.pc, e.cpu.reg 2#5, [⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩], none⟩ := by
      simp [ev8, dataAccessesAt, hs8_17, hs8_2]
    have hev9 : ev9 = ⟨s9.pc, e.cpu.reg 2#5, [⟨false, addr a.processed_builders_sweep_count, 8⟩], none⟩ := by
      simp [ev9, dataAccessesAt, hs9_11, hs9_2]
    have hev10 : ev10 = ⟨s10.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev10, dataAccessesAt, hs10_2]
    have hev11 : ev11 = ⟨s11.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev11, dataAccessesAt, hs11_2]
    let pfx12 := evs1 ++ [ev3, ev4] ++ evs2 ++ [ev8, ev9, ev10, ev11]
    have hPfx12Walk : ∀ mf f tailEvs, SailWalk e.canRead m12 s12 mf f tailEvs →
        SailWalk e.canRead e.sail e.cpu mf f (pfx12 ++ tailEvs) := fun mf f tailEvs hw => by
      simp only [pfx12, List.append_assoc, List.cons_append, List.nil_append]
      exact hWalk1 mf f _ (.step rfl hs3 hs4_def hv4 (.step rfl hs4 hs5_def hv5
        (hWalk2 mf f _ (.step rfl hs8 hs9_def hv9 (.step rfl hs9 hs10_def hv10
          (.step rfl hs10 hs11_def hv11 (.step rfl hs11 hs12_def hv12 hw)))))))
    have hPfx12Len : pfx12.length = 12 := by simp [pfx12, hLen1, hLen2]
    have hPfx12Sp : ∀ ev ∈ pfx12, ev.sp = e.cpu.reg 2#5 := by
      intro ev hev
      simp only [pfx12, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (((hev | (rfl | rfl)) | hev) | (rfl | rfl | rfl | rfl))
      · exact hSp1 ev hev
      · rw [hev3]
      · rw [hev4]
      · exact hSp2 ev hev
      · rw [hev8]
      · rw [hev9]
      · rw [hev10]
      · rw [hev11]
    have hPfx12Rds : dataBytes e false pfx12 =
        (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      simp only [pfx12, dataBytes_append]
      have h1_nil : dataBytes e false evs1 = [] := dataBytes_eq_nil_of_empty e false evs1 hAcc1
      have h2_nil : dataBytes e false evs2 = [] := dataBytes_eq_nil_of_empty e false evs2 hAcc2
      rw [h1_nil, h2_nil, List.nil_append, List.append_nil]
      simp [dataBytes, DataAccess.addresses, hev3, hev4, hev8, hev9, hev10, hev11, List.append_assoc]; rfl
    have hPfx12Wrs : dataBytes e true pfx12 = [] := by
      simp only [pfx12, dataBytes_append]
      have h1_nil : dataBytes e true evs1 = [] := dataBytes_eq_nil_of_empty e true evs1 hAcc1
      have h2_nil : dataBytes e true evs2 = [] := dataBytes_eq_nil_of_empty e true evs2 hAcc2
      rw [h1_nil, h2_nil, List.nil_append, List.append_nil]
      simp [dataBytes, hev3, hev4, hev8, hev9, hev10, hev11]
    have hPfx12Cls : calls e pfx12 = [] := by
      simp only [pfx12, calls_append]
      have h1_nil : calls e evs1 = [] := by
        simp only [calls, List.filterMap_eq_nil_iff]; intro ev hev; simp [(hAcc1 ev hev).2]
      have h2_nil : calls e evs2 = [] := by
        simp only [calls, List.filterMap_eq_nil_iff]; intro ev hev; simp [(hAcc2 ev hev).2]
      rw [h1_nil, h2_nil, List.nil_append, List.append_nil]
      simp [calls, hev3, hev4, hev8, hev9, hev10, hev11]
    have hOvIff : (s11.reg 12#5).toNat < (s11.reg 13#5).toNat ↔ 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a := by
      rw [hs11_12, hs11_13, u64_add_lt_iff_overflow, hCur_toNat, hSweep_toNat]
    by_cases hOv : 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a
    · -- Branch 2a: overflow -> bltu taken -> ret4Off
      have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (ret4Off a.preset) := by
        have hlt := hOvIff.mpr hOv
        rw [hs12_def, cpuStep_iBltu]
        simp only [hlt, ↓reduceIte]
        cases hPre : a.preset <;> · have h' := hPre ▸ hs11_pc; rw [h', bltuOff, ret4Off, BitVec.add_assoc]; rfl
      obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet,
          hTailSp, hTailRd, hTailWr, hTailCalls⟩ :=
        ret_tail_exec a.preset true m12 s12 e hb12 hv12 hs12_pl hIm0 (by simpa using hs12_pc)
          hs12_2 hs12_1 hRaEven hs12_pr
      let allEvs := pfx12 ++ tailEvs
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := hPfx12Walk fSail fCpu tailEvs hTailWalk
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter
            (pubFilter e) := by
        change dataBytes e false (pfx12 ++ tailEvs) = _
        rw [dataBytes_append, hPfx12Rds, hTailRd, List.append_nil]
      have hWrs : (project e fCpu allEvs).writes = [] := by
        change dataBytes e true (pfx12 ++ tailEvs) = []
        rw [dataBytes_append, hPfx12Wrs, hTailWr]; rfl
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e (pfx12 ++ tailEvs) = []
        rw [calls_append, hPfx12Cls, hTailCalls]; rfl
      have hMemF : fCpu.mem = m := by funext p; rw [hTailMem, hs12_mem, hMod]
      refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
      · refine
          { result := ?_
            writes := fun p hp => by change p ∈ (project e fCpu allEvs).writes at hp; rw [hWrs] at hp; cases hp
            reads := fun p hp => by
              change p ∈ (project e fCpu allEvs).reads at hp
              rw [hRds] at hp
              simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
              · exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
              · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
              · exact Or.inl (Or.inr (within_sweep_count a hCFit j hj))
            unchanged := fun p _ _ _ => congrFun hMemF p
            rollback := fun _ p _ => congrFun hMemF p
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCls] at hc; cases hc
            stack := guarantees_stack_of_eq fun ev hev => by
              simp only [allEvs, List.mem_append] at hev
              rcases hev with hev | hev
              · exact hPfx12Sp ev hev
              · exact hTailSp ev hev
            steps := show allEvs.length ≤ stepBound m a from by simp [allEvs, hPfx12Len, hTailLen, stepBound]
            effects := rfl }
        · have hexp := expectedNextWithdrawalBuilderIndex_overflow hPos hOv
          dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
          rw [hexp]
          refine ⟨?_, ?_⟩
          · simp [Status.INVALID_OVERFLOW, project, hTail10]
          · intro i _; exact congrFun hMemF _
      · simp [hZero, hRds]
      · simp [hZero, hOv, hWrs]
      · simp [allEvs, project, hZero, hOv, hPfx12Len, hTailLen]
    · -- Branch 2b: no overflow -> bltu fallthrough -> remu -> addr3 -> sd -> ret0
      have hNoOv : nextBuilderIndex m a + sweepCount m a < 2 ^ 64 := Nat.lt_of_not_le hOv
      have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (match a.preset with | .mainnet => 0x28 | .minimal => 0x24) := by
        have hge := mt hOvIff.mp hOv
        rw [hs12_def, cpuStep_iBltu]
        simp only [hge, ↓reduceIte]
        dsimp only [cpuAdvance]
        cases hPre : a.preset <;> · have h' := hPre ▸ hs11_pc; rw [h', bltuOff, BitVec.add_assoc]; rfl
      -- Step 12: remu a2, a2, a4
      have hs12_14_nz : s12.reg 14#5 ≠ 0#64 := hs12_14 ▸ hCntNz
      have hstep_remu : ∃ m13, stepScalar.run m12 = .ok (some iRemu) m13 ∧
          ScalarBoard m13 ∧ StateAgrees e.canRead m13 (cpuStep s12 iRemu) := by
        cases hPre : a.preset
        · exact step_remu .mainnet m12 s12 e.base hb12 hv12 (hPre ▸ hs12_pl) (hPre ▸ hIm0) 0x28
            (by decide) (by decide) mw_28 (by decide) (by simpa [hPre] using hs12_pc) hs12_14_nz
        · exact step_remu .minimal m12 s12 e.base hb12 hv12 (hPre ▸ hs12_pl) (hPre ▸ hIm0) 0x24
            (by decide) (by decide) nw_24 (by decide) (by simpa [hPre] using hs12_pc) hs12_14_nz
      obtain ⟨m13, hs12, hb13, hv13⟩ := hstep_remu
      obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = cpuStep s12 iRemu := ⟨_, rfl⟩
      rw [← hs13_def] at hv13
      have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (addr3Off a.preset) := by
        rw [hs13_def, cpuStep_iRemu, cpuPut_pc]; dsimp only [cpuAdvance]
        cases hPre : a.preset <;> · have h' := hPre ▸ hs12_pc; rw [h', addr3Off, BitVec.add_assoc]; rfl
      have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13_def, cpuStep_iRemu, cpuPut_mem, cpuAdvance_mem, hs12_mem]
      have hs13_pl : CodePlaced a.preset e.base s13.mem := hs13_mem ▸ hPl0
      let newIdxNat := (nextBuilderIndex m a + sweepCount m a) % buildersCount m a
      let newIdxVal : BitVec 64 := BitVec.ofNat 64 newIdxNat
      have hSumToNat : (curIdxVal + sweepVal).toNat = nextBuilderIndex m a + sweepCount m a := by
        rw [BitVec.toNat_add, hCur_toNat, hSweep_toNat, Nat.mod_eq_of_lt hNoOv]
      have hs13_12 : s13.reg 12#5 = newIdxVal := by
        rw [hs13_def, cpuStep_iRemu]
        simp only [hs12_14_nz, ↓reduceIte]
        rw [cpuPut_reg_eq _ (by decide), hs12_12, hs12_14, hSumToNat, hCnt_toNat]
      have hs13_10 : s13.reg 10#5 = addr a.state := by
        rw [hs13_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_10]
      have hs13_11 : s13.reg 11#5 = addr a.processed_builders_sweep_count := by
        rw [hs13_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_11]
      have hs13_14 : s13.reg 14#5 = cntVal := by
        rw [hs13_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_14]
      have hs13_1 : s13.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs13_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_1]
      have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs13_def, cpuStep_iRemu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_2]
      have hs13_pr : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have ⟨h0, _, hne12, _, _, _, _⟩ := lp64d_preserved_ne hr
        rw [hs13_def, cpuStep_iRemu, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]; exact hs12_pr r hr
      -- Step block 3: materialize addr (a.state + nextWithdrawalBuilderIndexOffset p) in a7
      obtain ⟨m16, s16, evs3, hWalk3, hb16, hv16, hs16_pc, hs16_mem, hs16_17, _, _, hs16_12, _,
          hs16_1, hs16_2, hs16_pr, hLen3, hSp3, hAcc3⟩ :=
        load_next_addr_exec a.preset true m13 s13 e a hb13 hv13 hs13_pl hIm0 (by simpa using hs13_pc)
          hs13_10 hs13_11 rfl rfl hs13_1 hs13_2 hs13_pr
      have hs16_pl : CodePlaced a.preset e.base s16.mem := hs16_mem ▸ hs13_pl
      have hs16_pc' : s16.pc = e.base + BitVec.ofNat 64 (match a.preset with | .mainnet => 0x36 | .minimal => 0x30) := by
        cases hPre : a.preset <;> · have h' := hPre ▸ hs16_pc; dsimp only [addr3Off, addrNextLen] at h' ⊢; exact h'
      -- Step 16: sd a2, 0(a7)
      have hstep_sd : ∃ m17, stepScalar.run m16 = .ok (some iSd) m17 ∧
          ScalarBoard m17 ∧ StateAgrees e.canRead m17 (cpuStep s16 iSd) := by
        cases hPre : a.preset
        · exact step_sd .mainnet m16 s16 e.base a hb16 hv16 (hPre ▸ hs16_pl) (hPre ▸ hIm0) 0x36
            (by decide) (by decide) mw_36 (by decide) (by simpa [hPre] using hs16_pc')
            hs16_17 hNextFit hNextAl hNextWinW
        · exact step_sd .minimal m16 s16 e.base a hb16 hv16 (hPre ▸ hs16_pl) (hPre ▸ hIm0) 0x30
            (by decide) (by decide) nw_30 (by decide) (by simpa [hPre] using hs16_pc')
            hs16_17 hNextFit hNextAl hNextWinW
      obtain ⟨m17, hs16, hb17, hv17⟩ := hstep_sd
      obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = cpuStep s16 iSd := ⟨_, rfl⟩
      rw [← hs17_def] at hv17
      have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (ret0Off a.preset) := by
        rw [hs17_def, cpuStep_iSd]; dsimp only [cpuAdvance]
        cases hPre : a.preset <;> · have h' := hPre ▸ hs16_pc'; rw [h', ret0Off, BitVec.add_assoc]; rfl
      have hs17_mem : s17.mem = store64Mem m (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal := by
        rw [hs17_def, cpuStep_iSd]; dsimp only [cpuAdvance]
        have hmEq : s16.mem = m := by funext p; rw [hs16_mem, hs13_mem, hMod]
        rw [hmEq, hs16_17, hs16_12, hs13_12]
      have hs17_pl : CodePlaced a.preset e.base s17.mem := by
        refine ⟨hPl0.1, hPl0.2.1, fun i hi => ?_⟩
        rw [hs17_mem]
        have hNotW : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 (e.base + BitVec.ofNat 64 i) := by
          intro hw
          have hSlotW : spec.writable m a (e.base + BitVec.ofNat 64 i) := by
            change Within a.state (beaconStateMinBytes a.preset) _
            unfold Within at hw ⊢; have := next_idx_offset_fits a.preset; omega
          apply hadm.dataApart _ hSlotW
          change Within e.base.toNat e.textBytes _
          have hno := hPl0.1.noWrap
          have hft : presetTextBytes a.preset ≤ fetchTextBytes a.preset := by cases a.preset <;> decide
          have hi64 : i < 2 ^ 64 := by omega
          have hsum : e.base.toNat + i < 2 ^ 64 := by omega
          rw [hText]
          simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
            Nat.mod_eq_of_lt hsum]
          omega
        rw [store64Mem_outside m _ newIdxVal hNextFit _ hNotW, ← hMod]
        exact hPl0.2.2 i hi
      have hs17_1 : s17.reg 1#5 = e.cpu.reg 1#5 := by rw [hs17_def, cpuStep_iSd]; exact hs16_1
      have hs17_2 : s17.reg 2#5 = e.cpu.reg 2#5 := by rw [hs17_def, cpuStep_iSd]; exact hs16_2
      have hs17_pr : ∀ r ∈ lp64dPreservedRegs, s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs17_def, cpuStep_iSd]; exact hs16_pr r hr
      -- Return tail: c.li a0, 0; c.jr ra
      obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet,
          hTailSp, hTailRd, hTailWr, hTailCalls⟩ :=
        ret_tail_exec a.preset false m17 s17 e hb17 hv17 hs17_pl hIm0 (by simpa using hs17_pc)
          hs17_2 hs17_1 hRaEven hs17_pr
      let ev12 : Event := ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 iRemu, none⟩
      let ev16 : Event := ⟨s16.pc, s16.reg 2#5, dataAccessesAt s16 iSd, none⟩
      have hev12 : ev12 = ⟨s12.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev12, dataAccessesAt, hs12_2]
      have hev16 : ev16 = ⟨s16.pc, e.cpu.reg 2#5, [⟨true, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩], none⟩ := by
        simp [ev16, dataAccessesAt, hs16_17, hs16_2]
      let allEvs := pfx12 ++ [ev12] ++ evs3 ++ [ev16] ++ tailEvs
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        simp only [allEvs, List.append_assoc, List.cons_append, List.nil_append]
        exact hPfx12Walk fSail fCpu _ (.step rfl hs12 hs13_def hv13
          (hWalk3 fSail fCpu _ (.step rfl hs16 hs17_def hv17 hTailWalk)))
      have hevs3_rd : dataBytes e false evs3 = [] := dataBytes_eq_nil_of_empty e false evs3 hAcc3
      have hevs3_wr : dataBytes e true evs3 = [] := dataBytes_eq_nil_of_empty e true evs3 hAcc3
      have hevs3_cl : calls e evs3 = [] := by
        simp only [calls, List.filterMap_eq_nil_iff]; intro ev hev; simp [(hAcc3 ev hev).2]
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter
            (pubFilter e) := by
        change dataBytes e false ((((pfx12 ++ [ev12]) ++ evs3) ++ [ev16]) ++ tailEvs) = _
        rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hPfx12Rds, hevs3_rd, hTailRd]
        simp [dataBytes, hev12, hev16, List.append_assoc]
      have hWrs : (project e fCpu allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true ((((pfx12 ++ [ev12]) ++ evs3) ++ [ev16]) ++ tailEvs) = _
        rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hPfx12Wrs, hevs3_wr, hTailWr]
        simp [dataBytes, DataAccess.addresses, hev12, hev16]; rfl
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e ((((pfx12 ++ [ev12]) ++ evs3) ++ [ev16]) ++ tailEvs) = []
        rw [calls_append, calls_append, calls_append, calls_append,
          hPfx12Cls, hevs3_cl, hTailCalls]
        simp [calls, hev12, hev16]
      have hMemF : fCpu.mem = store64Mem m (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal := by
        rw [hTailMem, hs17_mem]
      refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
      · refine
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
              simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
              · exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
              · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
              · exact Or.inl (Or.inr (within_sweep_count a hCFit j hj))
            unchanged := fun p hnw _ _ => by
              change fCpu.mem p = m p
              rw [hMemF]
              have hNotIn : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 p := by
                intro hw; apply hnw
                change Within a.state (beaconStateMinBytes a.preset) p
                unfold Within at hw ⊢; have := next_idx_offset_fits a.preset; omega
              exact store64Mem_outside m _ newIdxVal hNextFit p hNotIn
            rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu allEvs).status = 0) hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCls] at hc; cases hc
            stack := guarantees_stack_of_eq fun ev hev => by
              simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (((hev | rfl) | hev) | rfl) | hev
              · exact hPfx12Sp ev hev
              · rw [hev12]
              · exact hSp3 ev hev
              · rw [hev16]
              · exact hTailSp ev hev
            steps := show allEvs.length ≤ stepBound m a from by simp [allEvs, hPfx12Len, hLen3, hTailLen, stepBound]
            effects := rfl }
        · have hexp := expectedNextWithdrawalBuilderIndex_pos hPos hNoOv
          dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
          rw [hexp]
          refine ⟨?_, ?_, ?_⟩
          · simp [Status.OK, project, hTail10]
          · have hModLT : newIdxNat < 2 ^ 64 := by
              have := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m (a.state + buildersCountOffset a.preset)
              exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hPos) (Nat.le_of_lt this)
            refine ⟨hModLT, ?_⟩
            change u64At fCpu.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) = newIdxNat
            rw [hMemF, u64At_store64Mem m _ newIdxVal hNextFit]
            simp [newIdxVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hModLT]
          · intro i hi hnot
            change fCpu.mem (addr (a.state + i)) = m (addr (a.state + i))
            rw [hMemF]
            have hNotIn : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 (addr (a.state + i)) := by
              intro hw
              unfold Within at hw
              have hlt : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
              simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw
              omega
            exact store64Mem_outside m _ newIdxVal hNextFit _ hNotIn
      · simp [hZero, hRds]
      · simp [hZero, hOv, hWrs]
      · simp [allEvs, project, hZero, hOv, hPfx12Len, hLen3, hTailLen]

/-! ## Exported Verification Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _hr, _hw, _hc, _he, _hs⟩ :=
    eval_fn e m a hent hfix hadm hvm
  have hexec_eq : e.execRun = SailWalk e.canRead := by
    rcases hvm with ⟨v, _hv, _hp, him⟩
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
    rcases hvm1 with ⟨v, _hv, _hp, him⟩; exact him.2.2.2.2.2.2
  have hexec2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hvm2 with ⟨v, _hv, _hp, him⟩; exact him.2.2.2.2.2.2
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨f1S, f1C, evs1, hwalk1, _hg1, _hr1, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f2S, f2C, evs2, hwalk2, _hg2, _hr2, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hcntEq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_builders_count a hent1.2.1 j hj
    have hadd := addr_add_nat (a.state + buildersCountOffset a.preset) j
      (by have := fits_builders_count a hent1.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hcurEq : nextBuilderIndex m₁ a = nextBuilderIndex m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_next_idx a hent1.2.1 j hj
    have hadd := addr_add_nat (a.state + nextWithdrawalBuilderIndexOffset a.preset) j
      (by have := fits_next_idx a hent1.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hswpEq : sweepCount m₁ a = sweepCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_sweep_count a hent1.2.2.2.1 j hj
    have hadd := addr_add_nat a.processed_builders_sweep_count j
      (by have := hent1.2.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inr hw) (by dsimp [spec]; exact not_false)
  have hpfEq : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [← hcpu1, ← hcpu2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrds1, hrds2, hcntEq, hpfEq]
  · rw [hwrs1, hwrs2, hcntEq, hcurEq, hswpEq, hpfEq]
  · rw [hcls1, hcls2]
  · rw [heff1, heff2]
  · rw [hstp1, hstp2, hcntEq, hcurEq, hswpEq]

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80010000#64

private def wArgs : Args :=
  { preset := .minimal
    state := 0x80020000
    processed_builders_sweep_count := 0x80040000 }

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 60 then
    linkedByte .minimal (p.toNat - wBase.toNat)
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
  insertZeros (insertZeros (insertCode ∅ 0x80001000 60)
    0x80020000 (beaconStateMinBytes .minimal)) 0x80040000 8

private def wRegFn : Reg → Addr
  | 2#5 => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.processed_builders_sweep_count
  | _ => 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat && p.toNat < 0x80001000 + 60) ||
     (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + beaconStateMinBytes .minimal) ||
     (0x80040000 ≤ p.toNat && p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + beaconStateMinBytes .minimal)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hS) | hSwp
  · have hRef : wRefMem p = linkedByte .minimal (p.toNat - 0x80001000) := by
      dsimp only [wRefMem]
      have hwb : wBase.toNat = 0x80001000 := by decide
      rw [hwb]; simp [hCode]
    rw [hRef]
    have hS' : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal) := by
      dsimp only [beaconStateMinBytes, nextWithdrawalBuilderIndexOffset]; omega
    have hSwp' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    simp only [hCode.1, hCode.2, hS', hSwp', and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hwb : wBase.toNat = 0x80001000 := by decide
      have hNR : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 60) := by
        simp only [beaconStateMinBytes, nextWithdrawalBuilderIndexOffset] at hS; omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    have hSwp' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
      simp only [beaconStateMinBytes, nextWithdrawalBuilderIndexOffset] at hS; omega
    simp only [hS.1, hS.2, hSwp', and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hwb : wBase.toNat = 0x80001000 := by decide
      have hNR : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 60) := by omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    simp only [hSwp.1, hSwp.2, and_self, ↓reduceIte]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := 60
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := CodePlaced .minimal wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat 60 q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨_, (hq | hq) | hq⟩
    · exact ⟨by omega, by omega⟩
    · simp only [beaconStateMinBytes, nextWithdrawalBuilderIndexOffset] at hq
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi60 : i < 60 := hi
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 60 := by omega
    simp only [hwb, hBaseN, hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat 60 q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hq.1, by omega⟩)
  have hHasImW : HasImage wEnv ⟨none, .minimal, some .gloas, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hvMem : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have hFixW : fixEnv wEnv := ⟨⟨none, .minimal, some .gloas, 1⟩, hvMem, hHasImW⟩
  have hVMW : VariantMatch wEnv wArgs.preset := ⟨⟨none, .minimal, some .gloas, 1⟩, hvMem, rfl, hHasImW⟩
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [wArgs]
    · unfold Fits; simp [wArgs, beaconStateMinBytes, nextWithdrawalBuilderIndexOffset]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · unfold Apart; simp [wArgs, beaconStateMinBytes, nextWithdrawalBuilderIndexOffset]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, UpdateNextWithdrawalBuilderIndex.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, UpdateNextWithdrawalBuilderIndex.argsList, wArgs]
  · intro x hx
    simp only [argsList, UpdateNextWithdrawalBuilderIndex.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.state (beaconStateMinBytes wArgs.preset) p at hp
    unfold Within at hp
    simp only [wArgs, beaconStateMinBytes, nextWithdrawalBuilderIndexOffset] at hp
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
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    change Within wArgs.state (beaconStateMinBytes wArgs.preset) p ∨
      Within wArgs.processed_builders_sweep_count 8 p at hp
    rcases hp with hp | hp
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inl (Or.inr hp)
    · unfold Within at hp; simp only [wArgs] at hp; exact Or.inr hp
  · intro p hp
    change Within wArgs.state (beaconStateMinBytes wArgs.preset) p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inr hp)
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_update_next_withdrawal_builder_index

end
