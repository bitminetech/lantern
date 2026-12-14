import LanternReference.UpdateNextWithdrawalIndex
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_update_next_withdrawal_indexImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_next_withdrawal_index` (`fork` object, 38/36 bytes, presets `mainnet` and
`minimal`, forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`) over `LeanRV64D`
(`stepScalar`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_update_next_withdrawal_index

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_update_next_withdrawal_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalIndex
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalIndex.spec
abbrev argsList := Lantern.Reference.UpdateNextWithdrawalIndex.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

/-! ## Code Images & Relocation Resolution -/

def forkPresetBytes : Preset → Fork → ByteArray
  | .mainnet, .gloas => bytes1
  | .mainnet, _ => bytes0
  | .minimal, .gloas => bytes3
  | .minimal, _ => bytes2

def presetTextBytes : Preset → Nat
  | .mainnet => 38
  | .minimal => 36

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch (`0x24` is 4B-aligned in `mainnet`). -/
def fetchTextBytes : Preset → Nat
  | .mainnet => 40
  | .minimal => 36

def retOff : Preset → Nat
  | .mainnet => 0x22
  | .minimal => 0x20

def tailOff : Preset → Nat
  | .mainnet => 0x1c
  | .minimal => 0x1a

/-- Linked image byte at `i`, resolving `R_RISCV_RVC_JUMP` at `+0x2`:
    - `mainnet` (`bytes0`/`bytes1`, target `.local+0x22`): `0xc205` (`0x05, 0xc2`), `c.beqz a2, +32`
    - `minimal` (`bytes2`/`bytes3`, target `.local+0x20`): `0xce19` (`0x19, 0xce`), `c.beqz a2, +30`. -/
def linkedByte (p : Preset) (fk : Fork) (i : Nat) : BitVec 8 :=
  let bs := forkPresetBytes p fk
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    match p with
    | .mainnet => if i = 0x2 then 0x05 else if i = 0x3 then 0xc2 else raw
    | .minimal => if i = 0x2 then 0x19 else if i = 0x3 then 0xce else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (p : Preset) (fk : Fork) (off : Nat) : BitVec 16 :=
  (linkedByte p fk (off + 1)).append (linkedByte p fk off)

private def lWord (p : Preset) (fk : Fork) (off : Nat) : BitVec 32 :=
  (((linkedByte p fk (off + 3)).append (linkedByte p fk (off + 2))).append
    (linkedByte p fk (off + 1))).append (linkedByte p fk off)

private theorem relocs_check :
    relocations0 = [⟨0x2, ".local+0x22", "R_RISCV_RVC_JUMP"⟩] ∧
    relocations1 = [⟨0x2, ".local+0x22", "R_RISCV_RVC_JUMP"⟩] ∧
    relocations2 = [⟨0x2, ".local+0x20", "R_RISCV_RVC_JUMP"⟩] ∧
    relocations3 = [⟨0x2, ".local+0x20", "R_RISCV_RVC_JUMP"⟩] ∧
    bytes0.size = 38 ∧ bytes1.size = 38 ∧ bytes2.size = 36 ∧ bytes3.size = 36 := by
  exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

private theorem lh_00 (p : Preset) (fk : Fork) : lHalf p fk 0x00 = 0x6990#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_02 (p : Preset) (fk : Fork) :
    lHalf p fk 0x02 = match p with | .mainnet => 0xc205#16 | .minimal => 0xce19#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_04 (p : Preset) (fk : Fork) : lHalf p fk 0x04 = 0x167d#16 := by
  cases p <;> cases fk <;> decide
private theorem lw_06 (p : Preset) (fk : Fork) : lWord p fk 0x06 = 0x03000693#32 := by
  cases p <;> cases fk <;> decide
private theorem lw_0a (p : Preset) (fk : Fork) : lWord p fk 0x0a = 0x02d606b3#32 := by
  cases p <;> cases fk <;> decide
private theorem lh_0e (p : Preset) (fk : Fork) : lHalf p fk 0x0e = 0x96ae#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_10 (p : Preset) (fk : Fork) : lHalf p fk 0x10 = 0x6e94#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_12 (p : Preset) (fk : Fork) : lHalf p fk 0x12 = 0x0685#16 := by
  cases p <;> cases fk <;> decide
private theorem lw_m14 (fk : Fork) : lWord .mainnet fk 0x14 = 0x0029c8b7#32 := by
  cases fk <;> decide
private theorem lw_m18 (fk : Fork) :
    lWord .mainnet fk 0x18 = match fk with | .gloas => 0x27888893#32 | _ => 0x26888893#32 := by
  cases fk <;> decide
private theorem lh_n14 (fk : Fork) : lHalf .minimal fk 0x14 = 0x688d#16 := by
  cases fk <;> decide
private theorem lw_n16 (fk : Fork) :
    lWord .minimal fk 0x16 = match fk with | .gloas => 0x87888893#32 | _ => 0x86888893#32 := by
  cases fk <;> decide
private theorem lh_tail0 (p : Preset) (fk : Fork) : lHalf p fk (tailOff p) = 0x98aa#16 := by
  cases p <;> cases fk <;> decide
private theorem lw_tail2 (p : Preset) (fk : Fork) : lWord p fk (tailOff p + 2) = 0x00d8b023#32 := by
  cases p <;> cases fk <;> decide
private theorem lh_ret0 (p : Preset) (fk : Fork) : lHalf p fk (retOff p) = 0x4501#16 := by
  cases p <;> cases fk <;> decide
private theorem lh_ret2 (p : Preset) (fk : Fork) : lHalf p fk (retOff p + 2) = 0x8082#16 := by
  cases p <;> cases fk <;> decide

/-! ## Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i02 (p : Preset) : instruction :=
  .Make_instruction_C (.C_BEQZ ((match p with | .mainnet => 0x10#8 | .minimal => 0x0f#8), .Cregidx 4#3))
private abbrev i04 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5))
private abbrev i06 : instruction := .Make_instruction_I (.ITYPE (48#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
private abbrev i0a : instruction :=
  .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 13#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i0e : instruction := .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 11#5))
private abbrev i10 : instruction := .Make_instruction_C (.C_LD (3#5, .Cregidx 5#3, .Cregidx 5#3))
private abbrev i12 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 13#5))
private abbrev im14 : instruction := .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI))
private abbrev im18 (fk : Fork) : instruction :=
  .Make_instruction_I (.ITYPE ((match fk with | .gloas => 0x278#12 | _ => 0x268#12), .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev in14 : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))
private abbrev in16 (fk : Fork) : instruction :=
  .Make_instruction_I (.ITYPE ((match fk with | .gloas => 0x878#12 | _ => 0x868#12), .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iAddA7 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iSd : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 17#5, 8))
private abbrev iLi0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6990#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_02_m (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc205#16).run m = .ok (i02 .mainnet) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_02_n (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xce19#16).run m = .ok (i02 .minimal) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x167d#16).run m = .ok i04 m := by
  have hne : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards i04
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03000693#32).run m = .ok i06 m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d606b3#32).run m = .ok i0a m := by
  unfold ext_decode encdec_backwards i0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rw [show BitVec.extractLsb' 12 (14 - 12 + 1) (47580851#32 : BitVec 32) = (0#3 : BitVec (14 - 12 + 1)) from by decide]
  rw [show encdec_mul_op_backwards (0#3 : BitVec 3) =
    pure { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } from rfl]
  simp only [run_pure, run_orM, run_ext_m_ok m b, ite_true]
  rfl

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96ae#16).run m = .ok i0e m := by
  have hne2 : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards i0e
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6e94#16).run m = .ok i10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0685#16).run m = .ok i12 m := by
  have hne : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_m14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok im14 m := by
  unfold ext_decode encdec_backwards im14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_m18 (fk : Fork) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (match fk with | .gloas => 0x27888893#32 | _ => 0x26888893#32)).run m =
      .ok (im18 fk) m := by
  cases fk <;> (
    unfold ext_decode encdec_backwards im18
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

private theorem dec_n14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok in14 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards in14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_n16 (fk : Fork) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (match fk with | .gloas => 0x87888893#32 | _ => 0x86888893#32)).run m =
      .ok (in16 fk) m := by
  cases fk <;> (
    unfold ext_decode encdec_backwards in16
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

private theorem dec_addA7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iAddA7 m := by
  have hne2 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iAddA7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d8b023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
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
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨false, s.reg 11#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LD (3#5, .Cregidx 5#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 13#5 + 24#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 17#5, 8)) =>
      [⟨true, s.reg 17#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64))
  | .Make_instruction_C (.C_BEQZ (imm, .Cregidx 4#3)) =>
      let off : Addr := (imm +++ 0#1).signExtend 64
      { s with pc := if s.reg 12#5 = 0#64 then s.pc + off else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + (0x3f#6 : BitVec 6).signExtend 64)
  | .Make_instruction_I (.ITYPE (48#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 48#64
  | .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 13#5, _)) =>
      cpuPut (cpuAdvance s 4) 13#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 11#5)
  | .Make_instruction_C (.C_LD (3#5, .Cregidx 5#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 13#5 + 24#64))
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 1#64)
  | .Make_instruction_U (.UTYPE (0x0029c#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x29c000#64
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_I (.ITYPE (imm, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 17#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 17#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64)) := rfl
private theorem cpuStep_i02 (p : Preset) (s : CPU) :
    cpuStep s (i02 p) =
      { s with pc := if s.reg 12#5 = 0#64 then
          s.pc + (((match p with | .mainnet => 0x10#8 | .minimal => 0x0f#8) +++ 0#1).signExtend 64)
        else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + (0x3f#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_i06 (s : CPU) :
    cpuStep s i06 = cpuPut (cpuAdvance s 4) 13#5 48#64 := rfl
private theorem cpuStep_i0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 4) 13#5
      (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 11#5) := rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 13#5 + 24#64)) := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 1#64) := rfl
private theorem cpuStep_im14 (s : CPU) :
    cpuStep s im14 = cpuPut (cpuAdvance s 4) 17#5 0x29c000#64 := rfl
private theorem cpuStep_im18 (fk : Fork) (s : CPU) :
    cpuStep s (im18 fk) = cpuPut (cpuAdvance s 4) 17#5
      (s.reg 17#5 + (match fk with | .gloas => 0x278#12 | _ => 0x268#12).signExtend 64) := by
  cases fk <;> rfl
private theorem cpuStep_in14 (s : CPU) :
    cpuStep s in14 = cpuPut (cpuAdvance s 2) 17#5 0x3000#64 := rfl
private theorem cpuStep_in16 (fk : Fork) (s : CPU) :
    cpuStep s (in16 fk) = cpuPut (cpuAdvance s 4) 17#5
      (s.reg 17#5 + (match fk with | .gloas => 0x878#12 | _ => 0x868#12).signExtend 64) := by
  cases fk <;> rfl
private theorem cpuStep_iAddA7 (s : CPU) :
    cpuStep s iAddA7 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_iSd (s : CPU) :
    cpuStep s iSd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 17#5) (s.reg 13#5) } := rfl
private theorem cpuStep_iLi0 (s : CPU) :
    cpuStep s iLi0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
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

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem offset_fits (p : Preset) (fk : Fork) :
    nextWithdrawalIndexOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  unfold beaconStateMinBytes; omega

private theorem offset_aligned (p : Preset) (fk : Fork) :
    nextWithdrawalIndexOffset p fk % 8 = 0 := by
  cases p <;> cases fk <;> decide

private theorem maxWithdrawals_le_16 (p : Preset) : maxWithdrawalsPerPayload p ≤ 16 := by
  cases p <;> decide

private theorem fits_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem fits_last_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) :
    Fits (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) 8 := by
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem fits_state_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢
  have := offset_fits a.preset a.fork; omega

private theorem within_state_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) := by
  have hfit' := fits_state_slot a hfit
  have hadd := addr_add_nat (a.state + nextWithdrawalIndexOffset a.preset a.fork) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalIndexOffset a.preset a.fork + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := offset_fits a.preset a.fork; omega

private theorem within_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  have hfit' := fits_count a m hfit
  have hadd := addr_add_nat (a.withdrawals + 16) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 16 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalsBytes; omega

private theorem within_last_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
        BitVec.ofNat 64 j) := by
  have hfit' := fits_last_index a m hfit hpos
  have hadd := addr_add_nat (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) j
    (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit hfit' ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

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

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

/-! ## Per-Instruction Step Lemmas -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (ha11 : s.reg 11#5 = addr a.withdrawals)
    (hfit : Fits (a.withdrawals + 16) 8) (hal : (a.withdrawals + 16) % 8 = 0)
    (hwin : RAMWindow (addr (a.withdrawals + 16)) 8)
    (hspan : canReadSpan canRead (addr (a.withdrawals + 16)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i00) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6990#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_00 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 11#5, .Regidx 12#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i00).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := by decide
  have hadd : s.reg 11#5 + (16#12 : BitVec 12).signExtend 64 = addr (a.withdrawals + 16) := by
    rw [ha11, h16]
    exact addr_add_nat a.withdrawals 16 (by unfold Fits at hfit; omega)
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
    retire_gpr_expanded m s hagree hboard 2 i00 exp 12#5 (read64Mem s.mem (s.reg 11#5 + 16#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6990#16 hread2 (by decide) i00 (dec_00 m hboard) hret, hb', hag'⟩

private theorem step_02 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2) :
    ∃ m', stepScalar.run m = .ok (some (i02 p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i02 p)) := by
  cases p
  · have hread2 : readValue s.mem s.pc 2 = 0xc205#16 := by
      rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans (lh_02 .mainnet fk)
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
    let imm9 : BitVec 9 := (0x10#8 : BitVec 8) +++ 0#1
    let imm13 : BitVec 13 := imm9.signExtend 13
    let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 12#5, .BEQ))
    let pc' := (cpuAdvance s 2).pc
    let next := setNextPC m pc'
    have hexp : (executeSupported (i02 .mainnet)).run next = .ok (.ExecuteAs exp) next := by
      dsimp only [i02, exp, imm13, imm9]
      simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
    have himm_eq : imm13.signExtend 64 = imm9.signExtend 64 := by decide
    have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
    have hexec : (executeSupported exp).run next =
        .ok (.Retire_Success ())
          (if decide (s.reg 12#5 = 0#64) then setNextPC next (s.pc + imm9.signExtend 64) else next) := by
      have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
        (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 12#5 0#5 imm13 himm2 hmod2
      have h0 : s.reg 0#5 = 0#64 := rfl
      dsimp only [exp, zreg]; rw [h0, himm_eq] at he
      by_cases hc : s.reg 12#5 = 0#64
      · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
      · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_branch_expanded m s hagree hboard 2 (i02 .mainnet) exp (decide (s.reg 12#5 = 0#64))
        (s.pc + imm9.signExtend 64) hexp hexec
    have hstep := stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
      0xc205#16 hread2 (by decide) (i02 .mainnet) (dec_02_m m hboard) hret
    have hcpu : { s with pc := if decide (s.reg 12#5 = 0#64) = true then s.pc + imm9.signExtend 64 else pc' } =
        cpuStep s (i02 .mainnet) := by
      dsimp only [cpuStep, i02, pc', imm9]
      by_cases hc : s.reg 12#5 = 0#64 <;> simp [hc]
    rw [hcpu] at hag'
    exact ⟨m', hstep, hb', hag'⟩
  · have hread2 : readValue s.mem s.pc 2 = 0xce19#16 := by
      rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans (lh_02 .minimal fk)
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
    let imm9 : BitVec 9 := (0x0f#8 : BitVec 8) +++ 0#1
    let imm13 : BitVec 13 := imm9.signExtend 13
    let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 12#5, .BEQ))
    let pc' := (cpuAdvance s 2).pc
    let next := setNextPC m pc'
    have hexp : (executeSupported (i02 .minimal)).run next = .ok (.ExecuteAs exp) next := by
      dsimp only [i02, exp, imm13, imm9]
      simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
    have himm_eq : imm13.signExtend 64 = imm9.signExtend 64 := by decide
    have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
    have hexec : (executeSupported exp).run next =
        .ok (.Retire_Success ())
          (if decide (s.reg 12#5 = 0#64) then setNextPC next (s.pc + imm9.signExtend 64) else next) := by
      have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
        (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 12#5 0#5 imm13 himm2 hmod2
      have h0 : s.reg 0#5 = 0#64 := rfl
      dsimp only [exp, zreg]; rw [h0, himm_eq] at he
      by_cases hc : s.reg 12#5 = 0#64
      · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
      · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_branch_expanded m s hagree hboard 2 (i02 .minimal) exp (decide (s.reg 12#5 = 0#64))
        (s.pc + imm9.signExtend 64) hexp hexec
    have hstep := stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
      0xce19#16 hread2 (by decide) (i02 .minimal) (dec_02_n m hboard) hret
    have hcpu : { s with pc := if decide (s.reg 12#5 = 0#64) = true then s.pc + imm9.signExtend 64 else pc' } =
        cpuStep s (i02 .minimal) := by
      dsimp only [cpuStep, i02, pc', imm9]
      by_cases hc : s.reg 12#5 = 0#64 <;> simp [hc]
    rw [hcpu] at hag'
    exact ⟨m', hstep, hb', hag'⟩

private theorem step_04 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i04) := by
  have hread2 : readValue s.mem s.pc 2 = 0x167d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_04 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let imm12 : BitVec 12 := (0x3f#6 : BitVec 6).signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i04).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, imm12, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = (0x3f#6 : BitVec 6).signExtend 64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 12#5 + (0x3f#6 : BitVec 6).signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 12#5 12#5 .ADDI
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i04 exp 12#5 (s.reg 12#5 + (0x3f#6 : BitVec 6).signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x167d#16 hread2 (by decide) i04 (dec_04 m hboard) hret, hb', hag'⟩

private theorem step_06 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i06) := by
  have hread4 : readValue s.mem s.pc 4 = 0x03000693#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (lw_06 p fk)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]; cases p <;> cases fk <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported i06).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 48#64) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 48#12 0#5 13#5 .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    simpa [i06, h0, show (48#12 : BitVec 12).signExtend 64 = 48#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 i06 13#5 48#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x03000693#32 hread4 hnrvc i06 (dec_06 m hboard) hret, hb', hag'⟩

private theorem step_0a {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0a) := by
  have hread4 : readValue s.mem s.pc 4 = 0x02d606b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (lw_0a p fk)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]; cases p <;> cases fk <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let prod := BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)
  have hexec : (executeSupported i0a).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 prod) := by
    have he := exec_MUL_run next s (hagree.regs.next pc') 13#5 12#5 13#5
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
    simpa [i0a, mult_signed_low, prod] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 i0a 13#5 prod hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x02d606b3#32 hread4 hnrvc i0a (dec_0a m hboard) hret, hb', hag'⟩

private theorem step_0e {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 14) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0e) := by
  have hread2 : readValue s.mem s.pc 2 = 0x96ae#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_0e p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
      hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
      hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 13#5, .Regidx 13#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i0e).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 + s.reg 11#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 11#5 13#5 13#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i0e exp 13#5 (s.reg 13#5 + s.reg 11#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x96ae#16 hread2 (by decide) i0e (dec_0e m hboard) hret, hb', hag'⟩

private theorem step_10 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr) (a : Args) (mRef : Lantern.Reference.Memory)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16)
    (ha13 : s.reg 13#5 = addr (a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride))
    (hfit : Fits (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride) 8)
    (hal : (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride) % 8 = 0)
    (hwin : RAMWindow (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride)) 8)
    (hspan : canReadSpan canRead (addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i10) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6e94#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_10 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_L (.LOAD (24#12, .Regidx 13#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i10).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h24 : (24#12 : BitVec 12).signExtend 64 = 24#64 := by decide
  have hadd : s.reg 13#5 + (24#12 : BitVec 12).signExtend 64 =
      addr (a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride) := by
    rw [ha13, h24]
    unfold Fits at hfit
    apply BitVec.eq_of_toNat_eq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount mRef a.withdrawals - 1) * withdrawalStride + 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride < 2 ^ 64)]
    omega
  have hal_a : (s.reg 13#5 + (24#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.withdrawals + 24 + (listCount mRef a.withdrawals - 1) * withdrawalStride < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 13#5 + 24#64))) := by
    have he := execute_LOAD8_RAM next s 13#5 13#5 24#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h24] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i10 exp 13#5 (read64Mem s.mem (s.reg 13#5 + 24#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6e94#16 hread2 (by decide) i10 (dec_10 m hboard) hret, hb', hag'⟩

private theorem step_12 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some i12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i12) := by
  have hread2 : readValue s.mem s.pc 2 = 0x0685#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_12 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
      hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false :=
      hpc ▸ pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let imm12 : BitVec 12 := (1#6 : BitVec 6).signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i12).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, imm12, sign_extend, Sail.BitVec.signExtend]
  have himm : imm12.signExtend 64 = 1#64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 + 1#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm12 13#5 13#5 .ADDI
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i12 exp 13#5 (s.reg 13#5 + 1#64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x0685#16 hread2 (by decide) i12 (dec_12 m hboard) hret, hb', hag'⟩

private theorem step_m14 {canRead : Addr → Nat → Bool}
    (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some im14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s im14) := by
  have hread4 : readValue s.mem s.pc 4 = 0x0029c8b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans (lw_m14 fk)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; cases fk <;> decide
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
  have hexec : (executeSupported im14).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x29c000#64) := by
    simpa [im14, show ((0x0029c#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x29c000#64 from by decide] using
      exec_UTYPE_LUI next 0x0029c#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 im14 17#5 0x29c000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0029c8b7#32 hread4 hnrvc im14 (dec_m14 m hboard) hret, hb', hag'⟩

private theorem step_m18 {canRead : Addr → Nat → Bool}
    (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 24) :
    ∃ m', stepScalar.run m = .ok (some (im18 fk)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (im18 fk)) := by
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
  let runCase : ∀ (w : BitVec 32) (imm : BitVec 12),
      lWord .mainnet fk 24 = w →
      (readValue s.mem s.pc 2 |> isRVC) = false →
      im18 fk = .Make_instruction_I (.ITYPE (imm, .Regidx 17#5, .Regidx 17#5, .ADDI)) →
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm.signExtend 64) = cpuStep s (im18 fk) →
      (ext_decode w).run m = .ok (im18 fk) m →
      ∃ m', stepScalar.run m = .ok (some (im18 fk)) m' ∧
        ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (im18 fk)) := fun w imm hw hnrvc hi hstep_eq hdec => by
    have hread4 : readValue s.mem s.pc 4 = w := by
      rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans hw
    have hexec : (executeSupported (im18 fk)).run next =
        .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + imm.signExtend 64)) := by
      rw [hi]; exact exec_ITYPE next s (hagree.regs.next pc') imm 17#5 17#5 .ADDI
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_gpr m s hagree hboard 4 (im18 fk) 17#5 (s.reg 17#5 + imm.signExtend 64) hexec
    rw [hstep_eq] at hag'
    exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      w hread4 hnrvc (im18 fk) hdec hret, hb', hag'⟩
  cases fk
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .phase0)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .phase0 m hboard)
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .altair)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .altair m hboard)
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .bellatrix)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .bellatrix m hboard)
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .capella)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .capella m hboard)
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .deneb)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .deneb m hboard)
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .electra)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .electra m hboard)
  · exact runCase 0x26888893#32 0x268#12 (lw_m18 .fulu)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .fulu m hboard)
  · exact runCase 0x27888893#32 0x278#12 (lw_m18 .gloas)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_m18 .gloas m hboard)

private theorem step_n14 {canRead : Addr → Nat → Bool}
    (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some in14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s in14) := by
  have hread2 : readValue s.mem s.pc 2 = 0x688d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans (lh_n14 fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_U (.UTYPE ((3#6 : BitVec 6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported in14).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x3000#64) := by
    simpa [exp, show (((3#6 : BitVec 6).signExtend 20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 =
      0x3000#64 from by decide] using exec_UTYPE_LUI next ((3#6 : BitVec 6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 in14 exp 17#5 0x3000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x688d#16 hread2 (by decide) in14 (dec_n14 m hboard) hret, hb', hag'⟩

private theorem step_n16 {canRead : Addr → Nat → Bool}
    (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 22) :
    ∃ m', stepScalar.run m = .ok (some (in16 fk)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (in16 fk)) := by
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
  let runCase : ∀ (w : BitVec 32) (imm : BitVec 12),
      lWord .minimal fk 22 = w →
      (readValue s.mem s.pc 2 |> isRVC) = false →
      in16 fk = .Make_instruction_I (.ITYPE (imm, .Regidx 17#5, .Regidx 17#5, .ADDI)) →
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm.signExtend 64) = cpuStep s (in16 fk) →
      (ext_decode w).run m = .ok (in16 fk) m →
      ∃ m', stepScalar.run m = .ok (some (in16 fk)) m' ∧
        ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (in16 fk)) := fun w imm hw hnrvc hi hstep_eq hdec => by
    have hread4 : readValue s.mem s.pc 4 = w := by
      rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans hw
    have hexec : (executeSupported (in16 fk)).run next =
        .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + imm.signExtend 64)) := by
      rw [hi]; exact exec_ITYPE next s (hagree.regs.next pc') imm 17#5 17#5 .ADDI
    obtain ⟨m', hret, hb', hag'⟩ :=
      retire_gpr m s hagree hboard 4 (in16 fk) 17#5 (s.reg 17#5 + imm.signExtend 64) hexec
    rw [hstep_eq] at hag'
    exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      w hread4 hnrvc (in16 fk) hdec hret, hb', hag'⟩
  cases fk
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .phase0)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .phase0 m hboard)
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .altair)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .altair m hboard)
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .bellatrix)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .bellatrix m hboard)
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .capella)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .capella m hboard)
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .deneb)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .deneb m hboard)
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .electra)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .electra m hboard)
  · exact runCase 0x86888893#32 0x868#12 (lw_n16 .fulu)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .fulu m hboard)
  · exact runCase 0x87888893#32 0x878#12 (lw_n16 .gloas)
      (by rw [hpc, code_readValue_2 hpl (by decide)]; decide) rfl rfl (dec_n16 .gloas m hboard)

private theorem step_addA7 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p)) :
    ∃ m', stepScalar.run m = .ok (some iAddA7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddA7) := by
  have hread2 : readValue s.mem s.pc 2 = 0x98aa#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_tail0 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iAddA7).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + s.reg 10#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 10#5 17#5 17#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iAddA7 exp 17#5 (s.reg 17#5 + s.reg 10#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x98aa#16 hread2 (by decide) iAddA7 (dec_addA7 m hboard) hret, hb', hag'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 2))
    (ha17 : s.reg 17#5 = addr (a.state + nextWithdrawalIndexOffset a.preset a.fork))
    (hfit : Fits (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8)
    (hal : (a.state + nextWithdrawalIndexOffset a.preset a.fork) % 8 = 0)
    (hwin : RAMWindow (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00d8b023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (lw_tail2 p fk)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]; cases p <;> cases fk <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) := by
    rw [h0, BitVec.add_zero, ha17]
  have hal_a : (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.state + nextWithdrawalIndexOffset a.preset a.fork < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 13#5 17#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s iSd) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00d8b023#32 hread4 hnrvc iSd (dec_sd m hboard) hret, hb', hag'⟩

private theorem step_li0 {canRead : Addr → Nat → Bool}
    (p : Preset) (fk : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p fk base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (retOff p)) :
    ∃ m', stepScalar.run m = .ok (some iLi0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLi0) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (lh_ret0 p fk)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iLi0).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iLi0 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) iLi0 (dec_li0 m hboard) hret, hb', hag'⟩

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
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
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
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_li0 p fk mMid sMid e.base hb hv hpl him hpc
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep sMid iLi0 := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (retOff p + 2) := by
    rw [hs1_def, cpuStep_iLi0, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = sMid.mem := by rw [hs1_def, cpuStep_iLi0, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced p fk e.base s1.mem := by rw [hs1_mem]; exact hpl
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iLi0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, h1]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iLi0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_1]; exact hra_even
  obtain ⟨m2, hs1, _hb2, hv2⟩ := step_ret p fk m1 s1 e.base hb1 hv1 hs1_pl him hs1_pc hs1_ra_even
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iRet := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  let ev0 : Event := ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid iLi0, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iRet, none⟩
  have hwalk : SailWalk canRead mMid sMid m2 s2 [ev0, ev1] :=
    .step rfl hs0 hs1_def hv1 (.last rfl hs1 hs2_def hv2)
  have hev0 : ev0 = ⟨sMid.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev0, dataAccessesAt, hsp]
  have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev1, dataAccessesAt, hs1_2]
  have h10_2 : s2.reg 10#5 = 0#64 := by
    rw [hs2_def, cpuStep_iRet]; change s1.reg 10#5 = 0#64
    rw [hs1_def, cpuStep_iLi0]; exact cpuPut_reg_eq _ (by decide) _
  have hmem_2 : s2.mem = sMid.mem := by rw [hs2_def, cpuStep_iRet]; exact hs1_mem
  have hret_2 : Returned e ⟨m2, s2⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hs2_def, cpuStep_iRet]; change s1.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hs1_1]; exact mask1_eq_of_even _ hra_even
    · intro r hr
      have ⟨h0, hne10, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_iRet]; change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs1_def, cpuStep_iLi0, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]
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

/-! ## Prefix Execution & Full Proof -/

private theorem dataBytes_append (e : Env) (w : Bool) (l₁ l₂ : List Event) :
    dataBytes e w (l₁ ++ l₂) = dataBytes e w l₁ ++ dataBytes e w l₂ := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (l₁ l₂ : List Event) :
    calls e (l₁ ++ l₂) = calls e l₁ ++ calls e l₂ := by
  simp [calls, List.filterMap_append]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset a.fork) :
    ∃ fSail fCpu evs,
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        (if listCount m a.withdrawals = 0 then
          ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j).filter (pubFilter e)
        else
          (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
               BitVec.ofNat 64 j)).filter (pubFilter e)) ∧
      (project e fCpu evs).writes =
        (if listCount m a.withdrawals = 0 then []
        else
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e)) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).effects = [] ∧
      (project e fCpu evs).steps = (if listCount m a.withdrawals = 0 then 4 else 14) := by
  have hEntCopy := hent
  rcases hent with ⟨hForkSup, hSal, hSFit, hWal, hWmax, hWFit, _hApart, hNoOv⟩
  rcases hvMatch with ⟨v, hv, hpv, hfkv, hText, hEntOff, hViewProp, hBoardProp, hPlacedProp, hImgProp, _hExecRun⟩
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
    simpa [argsList, UpdateNextWithdrawalIndex.argsList, addr] using
      hadm.argRegs 0 (by simp [argsList, UpdateNextWithdrawalIndex.argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.withdrawals := by
    simpa [argsList, UpdateNextWithdrawalIndex.argsList, addr] using
      hadm.argRegs 1 (by simp [argsList, UpdateNextWithdrawalIndex.argsList])
  have hRaEven : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hCntFit := fits_count a m hWFit
  have hCntAl : (a.withdrawals + 16) % 8 = 0 := by omega
  have hCntRead : ∀ j < 8, spec.readable m a (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) :=
    fun j hj => within_count a m hWFit j hj
  have hCntCan : ∀ j < 8, e.canRead (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (hCntRead j hj)
  have hWinCnt : RAMWindow (addr (a.withdrawals + 16)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hCntFit hCntCan
  have hSpanCnt : canReadSpan e.canRead (addr (a.withdrawals + 16)) 8 = true :=
    canReadSpan_of_all _ 8 hCntCan
  -- Step 0: c.ld a2, 16(a1) at 0x00
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_00 a.preset a.fork e.sail e.cpu e.base a hBoard0 hView0 hPl0 hIm0 hPc0 hA1 hCntFit hCntAl hWinCnt hSpanCnt
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuStep_i00, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuStep_i00, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced a.preset a.fork e.base s1.mem := by rw [hs1_mem]; exact hPl0
  let cntVal : Addr := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hs1_12 : s1.reg 12#5 = cntVal := by
    have hval : read64Mem e.cpu.mem (e.cpu.reg 11#5 + 16#64) = cntVal := by
      rw [hA1, addr_add_nat a.withdrawals 16 (by unfold Fits at hCntFit; omega), hMem0]
      exact read64Mem_eq_ofNat_u64At m (a.withdrawals + 16) hCntFit
    rw [hs1_def, cpuStep_i00, cpuPut_reg_eq _ (by decide), hval]
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0]
  have hs1_11 : s1.reg 11#5 = addr a.withdrawals := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA1]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne12, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]
  -- Step 1: c.beqz a2, ... at 0x02
  obtain ⟨m2, hs1, hb2, hv2⟩ :=
    step_02 a.preset a.fork m1 s1 e.base hb1 hv1 hs1_pl hIm0 hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 (i02 a.preset) := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuStep_i02]; exact hs1_mem
  have hs2_pl : CodePlaced a.preset a.fork e.base s2.mem := by rw [hs2_mem]; exact hPl0
  have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun r => by rw [hs2_def, cpuStep_i02]; rfl
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (i02 a.preset), none⟩
  have hev0 : ev0 = ⟨e.cpu.pc, e.cpu.reg 2#5, [⟨false, addr (a.withdrawals + 16), 8⟩], none⟩ := by
    simp [ev0, dataAccessesAt, hA1, addr_add_nat a.withdrawals 16 (by unfold Fits at hCntFit; omega)]
  have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by
    simp [ev1, dataAccessesAt, hs1_2]
  by_cases hZero : listCount m a.withdrawals = 0
  · -- Branch 1: count = 0 -> branch taken to retOff
    have hcnt0 : cntVal = 0#64 := by simp [cntVal, hZero]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (retOff a.preset) := by
      rw [hs2_def, cpuStep_i02]
      simp only [hs1_12, hcnt0, ↓reduceIte, hs1_pc, BitVec.add_assoc]
      cases a.preset <;> (rw [retOff]; congr 1)
    obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet,
        hTailSp, hTailRd, hTailWr, hTailCalls⟩ :=
      ret_tail_exec a.preset a.fork m2 s2 e hb2 hv2 hs2_pl hIm0 hs2_pc
        (by rw [hs2_reg, hs1_2]) (by rw [hs2_reg, hs1_1]) hRaEven (fun r hr => by rw [hs2_reg]; exact hs1_pr r hr)
    have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu (ev0 :: ev1 :: tailEvs) :=
      .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 hTailWalk)
    have hRds : (project e fCpu (ev0 :: ev1 :: tailEvs)).reads =
        ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e false ([ev0, ev1] ++ tailEvs) = _
      rw [dataBytes_append, hTailRd, List.append_nil]
      simp [dataBytes, hev0, hev1]; rfl
    have hWrs : (project e fCpu (ev0 :: ev1 :: tailEvs)).writes = [] := by
      change dataBytes e true ([ev0, ev1] ++ tailEvs) = []
      rw [dataBytes_append, hTailWr]
      simp [dataBytes, hev0, hev1]
    have hCls : (project e fCpu (ev0 :: ev1 :: tailEvs)).calls = [] := by
      change calls e ([ev0, ev1] ++ tailEvs) = []
      rw [calls_append, hTailCalls, List.append_nil]
      simp [calls, hev0, hev1]
    refine ⟨fSail, fCpu, ev0 :: ev1 :: tailEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
    · refine
        { result := ?_
          writes := fun p hp => by rw [hWrs] at hp; cases hp
          reads := fun p hp => by
            change p ∈ (project e fCpu (ev0 :: ev1 :: tailEvs)).reads at hp
            rw [hRds] at hp
            simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
            exact Or.inl (hCntRead j hj)
          unchanged := fun p _ _ _ => by dsimp only [project]; rw [hTailMem, hs2_mem, hMem0]
          rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu _).status = 0) hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by rw [hCls] at hc; simp at hc
          stack := by
            dsimp only [project, spec, UpdateNextWithdrawalIndex.spec]
            exact stackUse_le_of_all e (ev0 :: ev1 :: tailEvs) 0 fun ev hev => by
              have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat ≤ 0 := by rw [BitVec.sub_self]; decide
              simp only [List.mem_cons] at hev
              rcases hev with rfl | rfl | hev
              · rw [hev0]; exact hsp0
              · rw [hev1]; exact hsp0
              · exact Nat.le_of_eq (hTailSp ev hev)
          steps := by change (ev0 :: ev1 :: tailEvs).length ≤ stepBound m a; simp [hTailLen, stepBound]
          effects := rfl }
      · refine ⟨by simp [project, hTail10]; rfl, ?_, ?_⟩
        · refine ⟨u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork),
            expectedNextWithdrawalIndex_zero hZero, Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m _, ?_⟩
          dsimp only [project]; rw [hTailMem, hs2_mem, hMem0]
        · intro i _ _; dsimp only [project]; rw [hTailMem, hs2_mem, hMem0]
    · simp [hZero, hRds]
    · simp [hZero, hWrs]
    · simp [hZero, project, hTailLen]
  · -- Branch 2: 0 < listCount m a.withdrawals
    have hPos : 0 < listCount m a.withdrawals := Nat.pos_of_ne_zero hZero
    have hltCnt : listCount m a.withdrawals < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m (a.withdrawals + 16)
    have hne0 : s1.reg 12#5 ≠ 0#64 := by
      rw [hs1_12]; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt] at ht
      exact hZero ht
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
      rw [hs2_def, cpuStep_i02]
      simp only [hne0, ↓reduceIte, cpuAdvance, hs1_pc, BitVec.add_assoc]; rfl
    -- Step 2: c.addi a2, -1 at 0x04
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_04 a.preset a.fork m2 s2 e.base hb2 hv2 hs2_pl hIm0 hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i04 := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
      rw [hs3_def, cpuStep_i04, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def, cpuStep_i04, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced a.preset a.fork e.base s3.mem := by rw [hs3_mem]; exact hPl0
    have hs3_12 : s3.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
      rw [hs3_def, cpuStep_i04, cpuPut_reg_eq _ (by decide), hs2_reg, hs1_12]
      apply BitVec.eq_of_toNat_eq
      rw [show (0x3f#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) from by decide,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 2 ^ 64 - 1 < 2 ^ 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : listCount m a.withdrawals - 1 < 2 ^ 64)]
      omega
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_reg, hs1_10]
    have hs3_11 : s3.reg 11#5 = addr a.withdrawals := by
      rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_reg, hs1_11]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_reg, hs1_1]
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_reg, hs1_2]
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne12, _, _⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg, hs2_reg]; exact hs1_pr r hr
    -- Step 3: addi a3, x0, 48 at 0x06
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_06 a.preset a.fork m3 s3 e.base hb3 hv3 hs3_pl hIm0 hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i06 := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs4_def, cpuStep_i06, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuStep_i06, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced a.preset a.fork e.base s4.mem := by rw [hs4_mem]; exact hPl0
    have hs4_13 : s4.reg 13#5 = 48#64 := by rw [hs4_def, cpuStep_i06, cpuPut_reg_eq _ (by decide)]
    have hs4_12 : s4.reg 12#5 = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
      rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_12]
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_11 : s4.reg 11#5 = addr a.withdrawals := by
      rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne13, _⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs3_pr r hr
    -- Step 4: mul a3, a2, a3 at 0x0a
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_0a a.preset a.fork m4 s4 e.base hb4 hv4 hs4_pl hIm0 hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i0a := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs5_def, cpuStep_i0a, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuStep_i0a, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced a.preset a.fork e.base s5.mem := by rw [hs5_mem]; exact hPl0
    have hLastFit := fits_last_index a m hWFit hPos
    have hStrideLt : (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64 := by
      unfold Fits at hLastFit; omega
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 ((listCount m a.withdrawals - 1) * withdrawalStride) := by
      rw [hs5_def, cpuStep_i0a, cpuPut_reg_eq _ (by decide), hs4_12, hs4_13,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : listCount m a.withdrawals - 1 < 2 ^ 64),
        show (48#64 : Addr).toNat = 48 from rfl]
      simp [withdrawalStride, Nat.mod_eq_of_lt (by simpa [withdrawalStride] using hStrideLt)]
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_11 : s5.reg 11#5 = addr a.withdrawals := by
      rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne13, _⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs4_pr r hr
    -- Step 5: c.add a3, a1 at 0x0e
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_0e a.preset a.fork m5 s5 e.base hb5 hv5 hs5_pl hIm0 hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 i0e := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs6_def, cpuStep_i0e, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuStep_i0e, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced a.preset a.fork e.base s6.mem := by rw [hs6_mem]; exact hPl0
    have hs6_13 : s6.reg 13#5 = addr (a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride) := by
      rw [hs6_def, cpuStep_i0e, cpuPut_reg_eq _ (by decide), hs5_13, hs5_11, BitVec.add_comm]
      unfold Fits at hLastFit
      apply BitVec.eq_of_toNat_eq
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : a.withdrawals < 2 ^ 64),
        Nat.mod_eq_of_lt hStrideLt,
        Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64)]
    have hs6_10 : s6.reg 10#5 = addr a.state := by
      rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne13, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: c.ld a3, 24(a3) at 0x10
    have hLastAl : (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) % 8 = 0 := by
      simp [withdrawalStride] at hWal ⊢; omega
    have hLastRead : ∀ j < 8, spec.readable m a
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + BitVec.ofNat 64 j) :=
      fun j hj => within_last_index a m hWFit hPos j hj
    have hLastCan : ∀ j < 8, e.canRead
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (hLastRead j hj)
    have hWinLast : RAMWindow
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)) 8 :=
      ramWindow_8_of_pointwise hRamAll _ hLastFit hLastCan
    have hSpanLast : canReadSpan e.canRead
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)) 8 = true :=
      canReadSpan_of_all _ 8 hLastCan
    obtain ⟨m7, hs6, hb7, hv7⟩ :=
      step_10 a.preset a.fork m6 s6 e.base a m hb6 hv6 hs6_pl hIm0 hs6_pc hs6_13 hLastFit hLastAl hWinLast hSpanLast
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 i10 := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs7_def, cpuStep_i10, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def, cpuStep_i10, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced a.preset a.fork e.base s7.mem := by rw [hs7_mem]; exact hPl0
    let lastIdxNat := u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)
    have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 lastIdxNat := by
      have hEa : s6.reg 13#5 + 24#64 =
          addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) := by
        rw [hs6_13]
        unfold Fits at hLastFit
        apply BitVec.eq_of_toNat_eq
        simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride + 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64)]
        omega
      rw [hs7_def, cpuStep_i10, cpuPut_reg_eq _ (by decide), hs6_mem, hEa, hMem0]
      exact read64Mem_eq_ofNat_u64At m _ hLastFit
    have hs7_10 : s7.reg 10#5 = addr a.state := by
      rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_10]
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_1]
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_2]
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne13, _⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: c.addi a3, 1 at 0x12
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_12 a.preset a.fork m7 s7 e.base hb7 hv7 hs7_pl hIm0 hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 i12 := ⟨_, rfl⟩
    rw [← hs8_def] at hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs8_def, cpuStep_i12, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_def, cpuStep_i12, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced a.preset a.fork e.base s8.mem := by rw [hs8_mem]; exact hPl0
    have hNoOvPos : lastIdxNat + 1 < 2 ^ 64 := hNoOv hPos
    let nextIdx : Addr := BitVec.ofNat 64 (lastIdxNat + 1)
    have hs8_13 : s8.reg 13#5 = nextIdx := by
      rw [hs8_def, cpuStep_i12, cpuPut_reg_eq _ (by decide), hs7_13]
      have hltL : lastIdxNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltL,
        show (1#64 : Addr).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hNoOvPos]
    have hs8_10 : s8.reg 10#5 = addr a.state := by
      rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_10]
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_1]
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_2]
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne13, _⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs7_pr r hr
    have hSlotFit := fits_state_slot a hSFit
    have hSlotAl : (a.state + nextWithdrawalIndexOffset a.preset a.fork) % 8 = 0 := by
      have := offset_aligned a.preset a.fork; omega
    have hSlotW : ∀ j < 8, spec.writable m a
        (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) :=
      fun j hj => within_state_slot a hSFit j hj
    have hSlotCan : ∀ j < 8, e.canRead
        (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => (hadm.writePerm _ (hSlotW j hj)).1
    have hWinSlot : RAMWindow (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) 8 :=
      ramWindow_8_of_pointwise hRamAll _ hSlotFit hSlotCan
    let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i04, none⟩
    let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i06, none⟩
    let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i0a, none⟩
    let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i0e, none⟩
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i10, none⟩
    let ev7 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i12, none⟩
    have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev2, dataAccessesAt, hs2_reg, hs1_2]
    have hev3 : ev3 = ⟨s3.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev3, dataAccessesAt, hs3_2]
    have hev4 : ev4 = ⟨s4.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev4, dataAccessesAt, hs4_2]
    have hev5 : ev5 = ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev5, dataAccessesAt, hs5_2]
    have hev6 : ev6 = ⟨s6.pc, e.cpu.reg 2#5,
        [⟨false, addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride), 8⟩], none⟩ := by
      unfold Fits at hLastFit
      have hEa6 : s6.reg 13#5 + 24#64 =
          addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) := by
        rw [hs6_13]
        apply BitVec.eq_of_toNat_eq
        simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride + 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64)]
        omega
      simp [ev6, dataAccessesAt, hEa6, hs6_2]
    have hev7 : ev7 = ⟨s7.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev7, dataAccessesAt, hs7_2]
    -- Materialize a17 = nextWithdrawalIndexOffset a.preset a.fork at tailOff via preset split
    have hOffsetSteps : ∃ mMid sMid pfxEvs,
        (∀ mf f tailEvs,
          SailWalk e.canRead mMid sMid mf f tailEvs →
          SailWalk e.canRead e.sail e.cpu mf f (pfxEvs ++ tailEvs)) ∧
        ScalarBoard mMid ∧
        StateAgrees e.canRead mMid sMid ∧
        sMid.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
        sMid.mem = e.cpu.mem ∧
        sMid.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalIndexOffset a.preset a.fork) ∧
        sMid.reg 10#5 = addr a.state ∧
        sMid.reg 13#5 = nextIdx ∧
        sMid.reg 1#5 = e.cpu.reg 1#5 ∧
        sMid.reg 2#5 = e.cpu.reg 2#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        pfxEvs.length = 10 ∧
        (∀ ev ∈ pfxEvs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
        dataBytes e false pfxEvs =
          (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
               BitVec.ofNat 64 j)).filter (pubFilter e) ∧
        dataBytes e true pfxEvs = [] ∧
        calls e pfxEvs = [] := by
      cases hPre : a.preset
      · -- Mainnet: im14 (lui) at 20, im18 (addi) at 24
        have hs8_plM : CodePlaced .mainnet a.fork e.base s8.mem := hPre ▸ hs8_pl
        have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hPre ▸ hIm0
        obtain ⟨m9, hs8, hb9, hv9⟩ := step_m14 a.fork m8 s8 e.base hb8 hv8 hs8_plM hImM hs8_pc
        obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 im14 := ⟨_, rfl⟩
        rw [← hs9_def] at hv9
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 24 := by
          rw [hs9_def, cpuStep_im14, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_def, cpuStep_im14, cpuPut_mem, cpuAdvance_mem, hs8_mem]
        have hs9_plM : CodePlaced .mainnet a.fork e.base s9.mem := by rw [hs9_mem]; exact hPre ▸ hPl0
        have hs9_17 : s9.reg 17#5 = 0x29c000#64 := by rw [hs9_def, cpuStep_im14, cpuPut_reg_eq _ (by decide)]
        have hs9_10 : s9.reg 10#5 = addr a.state := by
          rw [hs9_def, cpuStep_im14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_10]
        have hs9_13 : s9.reg 13#5 = nextIdx := by
          rw [hs9_def, cpuStep_im14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_13]
        have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs9_def, cpuStep_im14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_1]
        have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs9_def, cpuStep_im14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_2]
        have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; have ⟨h0, _, _, _, hne17⟩ := lp64d_preserved_ne hr
          rw [hs9_def, cpuStep_im14, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs8_pr r hr
        obtain ⟨m10, hs9, hb10, hv10⟩ := step_m18 a.fork m9 s9 e.base hb9 hv9 hs9_plM hImM hs9_pc
        obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 (im18 a.fork) := ⟨_, rfl⟩
        rw [← hs10_def] at hv10
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
          rw [hs10_def, cpuStep_im18, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, hPre, tailOff, BitVec.add_assoc]; rfl
        have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_def, cpuStep_im18, cpuPut_mem, cpuAdvance_mem, hs9_mem]
        have hs10_17 : s10.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalIndexOffset a.preset a.fork) := by
          rw [hs10_def, cpuStep_im18, cpuPut_reg_eq _ (by decide), hs9_17, hPre]
          cases a.fork <;> decide
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_def, cpuStep_im18, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_10]
        have hs10_13 : s10.reg 13#5 = nextIdx := by
          rw [hs10_def, cpuStep_im18, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_13]
        have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs10_def, cpuStep_im18, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_1]
        have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs10_def, cpuStep_im18, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_2]
        have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; have ⟨h0, _, _, _, hne17⟩ := lp64d_preserved_ne hr
          rw [hs10_def, cpuStep_im18, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs9_pr r hr
        let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 im14, none⟩
        let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (im18 a.fork), none⟩
        have hev8 : ev8 = ⟨s8.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev8, dataAccessesAt, hs8_2]
        have hev9 : ev9 = ⟨s9.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev9, dataAccessesAt, hs9_2]
        refine ⟨m10, s10, [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9], ?_,
          hb10, hv10, hPre ▸ hs10_pc, hs10_mem, hPre ▸ hs10_17, hs10_10, hs10_13, hs10_1, hs10_2, hs10_pr,
          rfl, ?_, ?_, ?_, ?_⟩
        · intro mf f tailEvs hT
          exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
            (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
              (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6
                (.step rfl hs6 hs7_def hv7 (.step rfl hs7 hs8_def hv8
                  (.step rfl hs8 hs9_def hv9 (.step rfl hs9 hs10_def hv10 hT)))))))))
        · intro ev hev
          have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by rw [BitVec.sub_self]; rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hev0]; exact hsp0
          · rw [hev1]; exact hsp0
          · rw [hev2]; exact hsp0
          · rw [hev3]; exact hsp0
          · rw [hev4]; exact hsp0
          · rw [hev5]; exact hsp0
          · rw [hev6]; exact hsp0
          · rw [hev7]; exact hsp0
          · rw [hev8]; exact hsp0
          · rw [hev9]; exact hsp0
        · simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
            List.filter_append]
          rfl
        · simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
        · simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
      · -- Minimal: in14 (c.lui) at 20, in16 (addi) at 22
        have hs8_plN : CodePlaced .minimal a.fork e.base s8.mem := hPre ▸ hs8_pl
        have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hPre ▸ hIm0
        obtain ⟨m9, hs8, hb9, hv9⟩ := step_n14 a.fork m8 s8 e.base hb8 hv8 hs8_plN hImN hs8_pc
        obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 in14 := ⟨_, rfl⟩
        rw [← hs9_def] at hv9
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22 := by
          rw [hs9_def, cpuStep_in14, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_def, cpuStep_in14, cpuPut_mem, cpuAdvance_mem, hs8_mem]
        have hs9_plN : CodePlaced .minimal a.fork e.base s9.mem := by rw [hs9_mem]; exact hPre ▸ hPl0
        have hs9_17 : s9.reg 17#5 = 0x3000#64 := by rw [hs9_def, cpuStep_in14, cpuPut_reg_eq _ (by decide)]
        have hs9_10 : s9.reg 10#5 = addr a.state := by
          rw [hs9_def, cpuStep_in14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_10]
        have hs9_13 : s9.reg 13#5 = nextIdx := by
          rw [hs9_def, cpuStep_in14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_13]
        have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs9_def, cpuStep_in14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_1]
        have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs9_def, cpuStep_in14, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_2]
        have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; have ⟨h0, _, _, _, hne17⟩ := lp64d_preserved_ne hr
          rw [hs9_def, cpuStep_in14, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs8_pr r hr
        obtain ⟨m10, hs9, hb10, hv10⟩ := step_n16 a.fork m9 s9 e.base hb9 hv9 hs9_plN hImN hs9_pc
        obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 (in16 a.fork) := ⟨_, rfl⟩
        rw [← hs10_def] at hv10
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
          rw [hs10_def, cpuStep_in16, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, hPre, tailOff, BitVec.add_assoc]; rfl
        have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_def, cpuStep_in16, cpuPut_mem, cpuAdvance_mem, hs9_mem]
        have hs10_17 : s10.reg 17#5 = BitVec.ofNat 64 (nextWithdrawalIndexOffset a.preset a.fork) := by
          rw [hs10_def, cpuStep_in16, cpuPut_reg_eq _ (by decide), hs9_17, hPre]
          cases a.fork <;> decide
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_def, cpuStep_in16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_10]
        have hs10_13 : s10.reg 13#5 = nextIdx := by
          rw [hs10_def, cpuStep_in16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_13]
        have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs10_def, cpuStep_in16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_1]
        have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs10_def, cpuStep_in16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_2]
        have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr; have ⟨h0, _, _, _, hne17⟩ := lp64d_preserved_ne hr
          rw [hs10_def, cpuStep_in16, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs9_pr r hr
        let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 in14, none⟩
        let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (in16 a.fork), none⟩
        have hev8 : ev8 = ⟨s8.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev8, dataAccessesAt, hs8_2]
        have hev9 : ev9 = ⟨s9.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev9, dataAccessesAt, hs9_2]
        refine ⟨m10, s10, [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9], ?_,
          hb10, hv10, hPre ▸ hs10_pc, hs10_mem, hPre ▸ hs10_17, hs10_10, hs10_13, hs10_1, hs10_2, hs10_pr,
          rfl, ?_, ?_, ?_, ?_⟩
        · intro mf f tailEvs hT
          exact .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2
            (.step rfl hs2 hs3_def hv3 (.step rfl hs3 hs4_def hv4
              (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6
                (.step rfl hs6 hs7_def hv7 (.step rfl hs7 hs8_def hv8
                  (.step rfl hs8 hs9_def hv9 (.step rfl hs9 hs10_def hv10 hT)))))))))
        · intro ev hev
          have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by rw [BitVec.sub_self]; rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hev0]; exact hsp0
          · rw [hev1]; exact hsp0
          · rw [hev2]; exact hsp0
          · rw [hev3]; exact hsp0
          · rw [hev4]; exact hsp0
          · rw [hev5]; exact hsp0
          · rw [hev6]; exact hsp0
          · rw [hev7]; exact hsp0
          · rw [hev8]; exact hsp0
          · rw [hev9]; exact hsp0
        · simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
            List.filter_append]
          rfl
        · simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
        · simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    obtain ⟨m10, s10, pfxEvs, hPfxWalk, hb10, hv10, hs10_pc, hs10_mem, hs10_17, hs10_10,
        hs10_13, hs10_1, hs10_2, hs10_pr, hPfxLen, hPfxSp, hPfxRds, hPfxWrs, hPfxCalls⟩ := hOffsetSteps
    have hs10_pl : CodePlaced a.preset a.fork e.base s10.mem := by rw [hs10_mem]; exact hPl0
    -- Step 10: c.add a7, a0 at tailOff
    obtain ⟨m11, hs10, hb11, hv11⟩ :=
      step_addA7 a.preset a.fork m10 s10 e.base hb10 hv10 hs10_pl hIm0 hs10_pc
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 iAddA7 := ⟨_, rfl⟩
    rw [← hs11_def] at hv11
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 2) := by
      rw [hs11_def, cpuStep_iAddA7, cpuPut_pc]; dsimp only [cpuAdvance]
      rw [hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_def, cpuStep_iAddA7, cpuPut_mem, cpuAdvance_mem, hs10_mem]
    have hs11_pl : CodePlaced a.preset a.fork e.base s11.mem := by rw [hs11_mem]; exact hPl0
    have hs11_17 : s11.reg 17#5 = addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) := by
      rw [hs11_def, cpuStep_iAddA7, cpuPut_reg_eq _ (by decide), hs10_17, hs10_10, BitVec.add_comm]
      exact addr_add_nat a.state (nextWithdrawalIndexOffset a.preset a.fork)
        (by unfold Fits at hSlotFit; omega)
    have hs11_13 : s11.reg 13#5 = nextIdx := by
      rw [hs11_def, cpuStep_iAddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_13]
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs11_def, cpuStep_iAddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_1]
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs11_def, cpuStep_iAddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_2]
    have hs11_pr : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs11_def, cpuStep_iAddA7, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs10_pr r hr
    -- Step 11: sd a3, 0(a7) at tailOff + 2
    obtain ⟨m12, hs11, hb12, hv12⟩ :=
      step_sd a.preset a.fork m11 s11 e.base a hb11 hv11 hs11_pl hIm0 hs11_pc hs11_17 hSlotFit hSlotAl hWinSlot
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 iSd := ⟨_, rfl⟩
    rw [← hs12_def] at hv12
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (retOff a.preset) := by
      rw [hs12_def, cpuStep_iSd]; dsimp only [cpuAdvance]; rw [hs11_pc, BitVec.add_assoc]
      cases a.preset <;> rfl
    have hs12_mem : s12.mem =
        store64Mem m (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx := by
      rw [hs12_def, cpuStep_iSd, hs11_17, hs11_13, hs11_mem, hMem0]
    have hs12_pl : CodePlaced a.preset a.fork e.base s12.mem := by
      refine ⟨hPl0.1, hPl0.2.1, fun i hi => ?_⟩
      rw [hs12_mem]
      have hImg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        unfold Contract.image
        rw [hText]
        have hno := hPl0.1.noWrap
        have hfb : presetTextBytes a.preset ≤ fetchTextBytes a.preset := by cases a.preset <;> decide
        have hi64 : i < 2 ^ 64 := by omega
        have hsum : e.base.toNat + i < 2 ^ 64 := by omega
        simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt hsum]
        omega
      have hNotWr : ¬spec.writable m a (e.base + BitVec.ofNat 64 i) :=
        fun hw => hadm.dataApart _ hw hImg
      have hNotIn : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8
          (e.base + BitVec.ofNat 64 i) := by
        intro hin; apply hNotWr
        change Within a.state (beaconStateMinBytes a.preset a.fork) (e.base + BitVec.ofNat 64 i)
        unfold Within at hin ⊢
        have := offset_fits a.preset a.fork; omega
      rw [store64Mem_outside m _ nextIdx hSlotFit _ hNotIn, ← hMem0]
      exact hPl0.2.2 i hi
    have hs12_1 : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12_def, cpuStep_iSd]; exact hs11_1
    have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12_def, cpuStep_iSd]; exact hs11_2
    have hs12_pr : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs12_def, cpuStep_iSd]; exact hs11_pr r hr
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iAddA7, none⟩
    let ev11 : Event := ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iSd, none⟩
    have hev10 : ev10 = ⟨s10.pc, e.cpu.reg 2#5, [], none⟩ := by simp [ev10, dataAccessesAt, hs10_2]
    have hev11 : ev11 = ⟨s11.pc, e.cpu.reg 2#5,
        [⟨true, addr (a.state + nextWithdrawalIndexOffset a.preset a.fork), 8⟩], none⟩ := by
      simp [ev11, dataAccessesAt, hs11_17, hs11_2]
    -- Return tail: c.li a0, 0 -> c.jr ra
    obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet,
        hTailSp, hTailRd, hTailWr, hTailCalls⟩ :=
      ret_tail_exec a.preset a.fork m12 s12 e hb12 hv12 hs12_pl hIm0 hs12_pc
        hs12_2 hs12_1 hRaEven hs12_pr
    let allEvs := pfxEvs ++ [ev10, ev11] ++ tailEvs
    have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
      dsimp only [allEvs]
      rw [List.append_assoc]
      exact hPfxWalk fSail fCpu ([ev10, ev11] ++ tailEvs)
        (.step rfl hs10 hs11_def hv11 (.step rfl hs11 hs12_def hv12 hTailWalk))
    have hRds : (project e fCpu allEvs).reads =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
             BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change dataBytes e false ((pfxEvs ++ [ev10, ev11]) ++ tailEvs) = _
      rw [dataBytes_append, dataBytes_append, hTailRd, List.append_nil, hPfxRds]
      simp [dataBytes, hev10, hev11, List.filter_append]
    have hWrs : (project e fCpu allEvs).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e true ((pfxEvs ++ [ev10, ev11]) ++ tailEvs) = _
      rw [dataBytes_append, dataBytes_append, hTailWr, List.append_nil, hPfxWrs, List.nil_append]
      simp [dataBytes, hev10, hev11]; rfl
    have hCls : (project e fCpu allEvs).calls = [] := by
      change calls e ((pfxEvs ++ [ev10, ev11]) ++ tailEvs) = []
      rw [calls_append, calls_append, hPfxCalls, hTailCalls]
      simp [calls, hev10, hev11]
    refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
    · refine
        { result := ?_
          writes := fun p hp => by
            change p ∈ (project e fCpu allEvs).writes at hp
            rw [hWrs] at hp
            simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
            exact Or.inl (hSlotW j hj)
          reads := fun p hp => by
            change p ∈ (project e fCpu allEvs).reads at hp
            rw [hRds] at hp
            simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, _⟩
            · exact Or.inl (hCntRead j hj)
            · exact Or.inl (within_last_index a m hWFit hPos j hj)
          unchanged := fun p hnw _ _ => by
            change fCpu.mem p = m p
            rw [hTailMem, hs12_mem]
            have hNotIn : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 p := by
              intro hw; apply hnw
              change Within a.state (beaconStateMinBytes a.preset a.fork) p
              unfold Within at hw ⊢
              have := offset_fits a.preset a.fork; omega
            exact store64Mem_outside m _ nextIdx hSlotFit p hNotIn
          rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu allEvs).status = 0) hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by rw [hCls] at hc; simp at hc
          stack := by
            dsimp only [project, spec, UpdateNextWithdrawalIndex.spec]
            exact stackUse_le_of_all e allEvs 0 fun ev hev => by
              have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat ≤ 0 := by rw [BitVec.sub_self]; decide
              simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (hev | (rfl | rfl)) | hev
              · exact Nat.le_of_eq (hPfxSp ev hev)
              · rw [hev10]; exact hsp0
              · rw [hev11]; exact hsp0
              · exact Nat.le_of_eq (hTailSp ev hev)
          steps := by
            change allEvs.length ≤ stepBound m a
            simp [allEvs, hPfxLen, hTailLen, stepBound]
          effects := rfl }
      · refine ⟨by simp [project, hTail10]; rfl, ?_, ?_⟩
        · refine ⟨lastIdxNat + 1, expectedNextWithdrawalIndex_pos hPos hNoOvPos, hNoOvPos, ?_⟩
          change u64At fCpu.mem (a.state + nextWithdrawalIndexOffset a.preset a.fork) = lastIdxNat + 1
          rw [hTailMem, hs12_mem, u64At_store64Mem m _ nextIdx hSlotFit]
          simp [nextIdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOvPos]
        · intro i hi hnot
          change fCpu.mem _ = m _
          rw [hTailMem, hs12_mem]
          have hNotIn : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8
              (addr (a.state + i)) := by
            intro hw
            unfold Within at hw
            have hlt : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
            simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw
            omega
          exact store64Mem_outside m _ nextIdx hSlotFit _ hNotIn
    · simp [hZero, hRds]
    · simp [hZero, hWrs]
    · dsimp only [allEvs, project]; simp [hZero, hPfxLen, hTailLen]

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
    have hw := within_count a m₁ hent1.2.2.2.2.2.1 j hj
    have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
      addr_add_nat _ j (by have := fits_count a m₁ hent1.2.2.2.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ hw (by dsimp [spec]; exact not_false)
  have hpfEq : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [← hcpu1, ← hcpu2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrds1, hrds2, hcntEq, hpfEq]
  · rw [hwrs1, hwrs2, hcntEq, hpfEq]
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
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 36 then
    linkedByte .minimal .capella (p.toNat - 0x80001000)
  else 0#8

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
  insertZeros (insertZeros (insertCode ∅ 0x80001000 36)
    0x80020000 (beaconStateMinBytes .minimal .capella)) 0x80040000 24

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

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
  ((0x80001000 ≤ p.toNat && p.toNat < 0x80001000 + 36) ||
   (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + beaconStateMinBytes .minimal .capella) ||
   (0x80040000 ≤ p.toNat && p.toNat < 0x80040000 + 24))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
  (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + beaconStateMinBytes .minimal .capella)

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hS) | hW
  · have hRef : wRefMem p = linkedByte .minimal .capella (p.toNat - 0x80001000) := by
      dsimp only [wRefMem]; simp [hCode]
    rw [hRef]
    have hS' : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + beaconStateMinBytes .minimal .capella) := by
      dsimp only [beaconStateMinBytes]; omega
    have hW' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 24) := by omega
    simp only [hCode.1, hCode.2, hS', hW', and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 36) := by omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    have hW' : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 24) := by
      simp only [beaconStateMinBytes, nextWithdrawalIndexOffset] at hS; omega
    simp only [hS.1, hS.2, hW', and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 36) := by omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    simp only [hW.1, hW.2, and_self, ↓reduceIte]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := 36
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := CodePlaced .minimal .capella wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat 36 q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

private theorem wListCount_zero : listCount wRefMem wArgs.withdrawals = 0 := by
  have hzero : ∀ j < 8, byteAt wRefMem (wArgs.withdrawals + 16 + j) = (0 : UInt8) := by
    intro j hj
    have had : (addr (wArgs.withdrawals + 16 + j)).toNat = 0x80040010 + j := by
      simp [addr, Lantern.Reference.addr, wArgs, BitVec.toNat_ofNat]
      omega
    have hb : wRefMem (addr (wArgs.withdrawals + 16 + j)) = 0#8 := by
      dsimp only [wRefMem]
      rw [ite_eq_right (by rw [had]; omega)]
    change (⟨wRefMem (addr (wArgs.withdrawals + 16 + j))⟩ : UInt8) = (0 : UInt8)
    rw [hb]; rfl
  have hread : ∀ n ≤ 8, ∀ off, (∀ j < n, byteAt wRefMem (wArgs.withdrawals + 16 + off + j) = (0 : UInt8)) →
      readLE wRefMem (wArgs.withdrawals + 16 + off) n = 0 := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      rw [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have h' := hsub (j + 1) (by omega)
        rwa [show wArgs.withdrawals + 16 + (off + 1) + j =
          wArgs.withdrawals + 16 + off + (j + 1) from by omega])
      simp only [readLE, h0]
      rw [show wArgs.withdrawals + 16 + off + 1 = wArgs.withdrawals + 16 + (off + 1) from by omega, hrest]
      rfl
  exact hread 8 (Nat.le_refl 8) 0 (by simpa using hzero)

private theorem wWithdrawalsBytes : withdrawalsBytes wRefMem wArgs.withdrawals = 24 := by
  simp [withdrawalsBytes, wListCount_zero]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨_, (hq | hq) | hq⟩
    · exact ⟨by omega, by omega⟩
    · simp only [beaconStateMinBytes, nextWithdrawalIndexOffset] at hq
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced .minimal .capella wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi36 : i < 36 := hi
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 36 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat 36 q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hq.1, by omega⟩)
  have hHasImW : HasImage wEnv ⟨none, .minimal, some .capella, 2⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hvMem : ⟨none, .minimal, some .capella, 2⟩ ∈ variants := by decide
  have hFixW : fixEnv wEnv := ⟨⟨none, .minimal, some .capella, 2⟩, hvMem, hHasImW⟩
  have hVMW : VariantMatch wEnv wArgs.preset wArgs.fork :=
    ⟨⟨none, .minimal, some .capella, 2⟩, hvMem, rfl, rfl, hHasImW⟩
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [isSupportedFork, wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs, beaconStateMinBytes, nextWithdrawalIndexOffset]
    · simp [wArgs]
    · rw [wListCount_zero]; decide
    · unfold Fits; rw [wWithdrawalsBytes]; simp [wArgs]
    · unfold Apart; simp [wArgs, beaconStateMinBytes, nextWithdrawalIndexOffset]
    · intro hpos; rw [wListCount_zero] at hpos; omega
  refine ⟨wEnv, wRefMem, wArgs, hEntry, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, UpdateNextWithdrawalIndex.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, UpdateNextWithdrawalIndex.argsList, wArgs]
  · intro x hx
    simp only [argsList, UpdateNextWithdrawalIndex.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.state (beaconStateMinBytes wArgs.preset wArgs.fork) p at hp
    unfold Within at hp
    simp only [wArgs, beaconStateMinBytes, nextWithdrawalIndexOffset] at hp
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
    change Within wArgs.withdrawals (withdrawalsBytes wRefMem wArgs.withdrawals) p at hp
    unfold Within at hp
    rw [wWithdrawalsBytes] at hp
    simp only [wArgs] at hp
    exact Or.inr hp
  · intro p hp
    change Within wArgs.state (beaconStateMinBytes wArgs.preset wArgs.fork) p at hp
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

end Lantern.RISCV64.lantern_update_next_withdrawal_index

end
