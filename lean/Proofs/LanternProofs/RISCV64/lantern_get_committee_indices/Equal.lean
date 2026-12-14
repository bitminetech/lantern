import LanternReference.GetCommitteeIndices
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_committee_indicesImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_get_committee_indices` (`electra..gloas` × `mainnet`/`minimal`, 0-call leaf)
over the pinned `LeanRV64D` Sail model.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_get_committee_indices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_committee_indices
open Lantern.Reference
open Lantern.Reference.GetCommitteeIndices
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetCommitteeIndices.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetCommitteeIndices.argsList a

def stepBound (_m : Lantern.Reference.Memory) (a : Args) : Nat :=
  12 + 12 * maxCommitteesPerSlot a.preset

/-! ## Image Model & Relocation Linking -/

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes (p : Preset) : Nat :=
  (presetBytes p).size

/-- Fetch window: 2 extra bytes after text so 4-byte aligned fetch at trailing RVC instr stays in bounds. -/
def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

def loopOff : Preset → Nat
  | .mainnet => 0x0e
  | .minimal => 0x0c

def tailOff : Preset → Nat
  | .mainnet => 0x30
  | .minimal => 0x2e

/-- Linked byte at `i`, resolving the 3 relocations in `relocations0` / `relocations1`:
    - `loopOff p + 0..3`: `bgeu a3, t0, +34` (`0x0256f163` LE = `63 f1 56 02`)
    - `loopOff p + 24..25`: `c.beqz a4, +6` (`0xc319` LE = `19 c3`)
    - `loopOff p + 32..33`: `c.j -32` (`0xb7c5` LE = `c5 b7`). -/
def rawByte (p : Preset) (i : Nat) : BitVec 8 :=
  let bs := presetBytes p
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let lo := loopOff p
  let patched : UInt8 :=
    if i = lo then 0x63
    else if i = lo + 1 then 0xf1
    else if i = lo + 2 then 0x56
    else if i = lo + 3 then 0x02
    else if i = lo + 24 then 0x19
    else if i = lo + 25 then 0xc3
    else if i = lo + 32 then 0xc5
    else if i = lo + 33 then 0xb7
    else raw
  BitVec.ofNat 8 patched.toNat

private def rawHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawByte p (off + 1)).append (rawByte p off)

private def rawWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawByte p (off + 3)).append (rawByte p (off + 2))).append
    (rawByte p (off + 1))).append (rawByte p off)

private theorem relocs_check :
    relocations0 = [
      ⟨0xe, ".local+0x30", "R_RISCV_BRANCH"⟩,
      ⟨0x26, ".local+0x2c", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x2e, ".local+0xe", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    relocations1 = [
      ⟨0xc, ".local+0x2e", "R_RISCV_BRANCH"⟩,
      ⟨0x24, ".local+0x2a", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x2c, ".local+0xc", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    bytes0.size = 62 ∧ bytes1.size = 60 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

private theorem ph_00 (p : Preset) : rawHalf p 0x00 = 0x4661#16 := by cases p <;> decide
private theorem ph_02 (p : Preset) : rawHalf p 0x02 = 0xe590#16 := by cases p <;> decide
private theorem pw_04 (p : Preset) : rawWord p 0x04 = 0x01858613#32 := by cases p <;> decide
private theorem ph_08 (p : Preset) : rawHalf p 0x08 = 0x4681#16 := by cases p <;> decide
private theorem pw_m0a : rawWord .mainnet 0x0a = 0x04000293#32 := by decide
private theorem ph_n0a : rawHalf .minimal 0x0a = 0x4291#16 := by decide

private theorem lw_00 (p : Preset) : rawWord p (loopOff p + 0) = 0x0256f163#32 := by cases p <;> decide
private theorem lw_04 (p : Preset) : rawWord p (loopOff p + 4) = 0x0036d713#32 := by cases p <;> decide
private theorem lh_08 (p : Preset) : rawHalf p (loopOff p + 8) = 0x972a#16 := by cases p <;> decide
private theorem lw_10 (p : Preset) : rawWord p (loopOff p + 10) = 0x00074703#32 := by cases p <;> decide
private theorem lw_14 (p : Preset) : rawWord p (loopOff p + 14) = 0x0076f793#32 := by cases p <;> decide
private theorem lw_18 (p : Preset) : rawWord p (loopOff p + 18) = 0x00f75733#32 := by cases p <;> decide
private theorem lh_22 (p : Preset) : rawHalf p (loopOff p + 22) = 0x8b05#16 := by cases p <;> decide
private theorem lh_24 (p : Preset) : rawHalf p (loopOff p + 24) = 0xc319#16 := by cases p <;> decide
private theorem lh_26 (p : Preset) : rawHalf p (loopOff p + 26) = 0xe214#16 := by cases p <;> decide
private theorem lh_28 (p : Preset) : rawHalf p (loopOff p + 28) = 0x0621#16 := by cases p <;> decide
private theorem lh_30 (p : Preset) : rawHalf p (loopOff p + 30) = 0x0685#16 := by cases p <;> decide
private theorem lh_32 (p : Preset) : rawHalf p (loopOff p + 32) = 0xb7c5#16 := by cases p <;> decide

private theorem tw_00 (p : Preset) : rawWord p (tailOff p + 0) = 0x01858693#32 := by cases p <;> decide
private theorem th_04 (p : Preset) : rawHalf p (tailOff p + 4) = 0x8e15#16 := by cases p <;> decide
private theorem th_06 (p : Preset) : rawHalf p (tailOff p + 6) = 0x820d#16 := by cases p <;> decide
private theorem th_08 (p : Preset) : rawHalf p (tailOff p + 8) = 0xe990#16 := by cases p <;> decide
private theorem th_10 (p : Preset) : rawHalf p (tailOff p + 10) = 0x4501#16 := by cases p <;> decide
private theorem th_12 (p : Preset) : rawHalf p (tailOff p + 12) = 0x8082#16 := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iP0  : instruction := .Make_instruction_C (.C_LI (0x18#6, .Regidx 12#5))
private abbrev iP1  : instruction := .Make_instruction_C (.C_SD (1#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev iP2  : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 11#5, .Regidx 12#5, .ADDI))
private abbrev iP3  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 13#5))
private abbrev iPm4 : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
private abbrev iPn4 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 5#5))

private abbrev iL0  : instruction := .Make_instruction_B (.BTYPE (0x022#13, .Regidx 5#5, .Regidx 13#5, .BGEU))
private abbrev iL1  : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 13#5, .Regidx 14#5, .SRLI))
private abbrev iL2  : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))
private abbrev iL3  : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 14#5, .Regidx 14#5, true, 1))
private abbrev iL4  : instruction := .Make_instruction_I (.ITYPE (7#12, .Regidx 13#5, .Regidx 15#5, .ANDI))
private abbrev iL5  : instruction := .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 14#5, .Regidx 14#5, .SRL))
private abbrev iL6  : instruction := .Make_instruction_C (.C_ANDI (1#6, .Cregidx 6#3))
private abbrev iL7  : instruction := .Make_instruction_C (.C_BEQZ (3#8, .Cregidx 6#3))
private abbrev iL8  : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3))
private abbrev iL9  : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 12#5))
private abbrev iL10 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 13#5))
private abbrev iL11 : instruction := .Make_instruction_C (.C_J (0x7f0#11))

private abbrev iT0  : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 11#5, .Regidx 13#5, .ADDI))
private abbrev iT1  : instruction := .Make_instruction_C (.C_SUB (.Cregidx 4#3, .Cregidx 5#3))
private abbrev iT2  : instruction := .Make_instruction_C (.C_SRLI (3#6, .Cregidx 4#3))
private abbrev iT3  : instruction := .Make_instruction_C (.C_SD (2#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev iT4  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iT5  : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_iP0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4661#16).run m = .ok iP0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iP1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xe590#16).run m = .ok iP1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iP2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01858613#32).run m = .ok iP2 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iP3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4681#16).run m = .ok iP3 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iPm4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04000293#32).run m = .ok iPm4 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iPn4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4291#16).run m = .ok iPn4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iL0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0256f163#32).run m = .ok iL0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iL1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0036d713#32).run m = .ok iL1 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iL2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x972a#16).run m = .ok iL2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iL3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00074703#32).run m = .ok iL3 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iL4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0076f793#32).run m = .ok iL4 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iL5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00f75733#32).run m = .ok iL5 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iL6 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8b05#16).run m = .ok iL6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iL7 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xc319#16).run m = .ok iL7 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iL8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xe214#16).run m = .ok iL8 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iL9 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x0621#16).run m = .ok iL9 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iL10 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x0685#16).run m = .ok iL10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iL11 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xb7c5#16).run m = .ok iL11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iT0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01858693#32).run m = .ok iT0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iT1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8e15#16).run m = .ok iT1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iT2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x820d#16).run m = .ok iT2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iT3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xe990#16).run m = .ok iT3 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iT4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iT4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iT5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iT5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Semantics (`cpuStep`, `dataAccesses`, `SailWalk`) -/

private def cregReg : cregidx → Reg
  | .Cregidx c => 0b01#2 ++ c

private theorem creg2reg_eq (c : BitVec 3) :
    creg2reg_idx (.Cregidx c) = .Regidx (cregReg (.Cregidx c)) := rfl

private theorem c_sd_imm_eq (uimm : BitVec 5) :
    (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64 = uimm.setWidth 64 <<< 3 := by
  revert uimm; decide

private def instBytes : instruction → Nat
  | .Make_instruction_C _ => 2
  | _ => 4

private def isRetIns : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def cpuStep (s : CPU) (ins : instruction) : CPU :=
  let n := instBytes ins
  let fall := cpuAdvance s n
  match ins with
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut fall rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut fall rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut fall rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_C (.C_SUB (.Cregidx rsd, .Cregidx rs2)) =>
      let d := cregReg (.Cregidx rsd)
      let x := cregReg (.Cregidx rs2)
      cpuPut fall d (s.reg d - s.reg x)
  | .Make_instruction_C (.C_ANDI (imm, .Cregidx rsd)) =>
      let d := cregReg (.Cregidx rsd)
      cpuPut fall d (s.reg d &&& imm.signExtend 64)
  | .Make_instruction_C (.C_SRLI (sh, .Cregidx rsd)) =>
      let d := cregReg (.Cregidx rsd)
      cpuPut fall d (s.reg d >>> sh.toNat)
  | .Make_instruction_C (.C_SD (uimm, .Cregidx rs1, .Cregidx rs2)) =>
      let a := s.reg (cregReg (.Cregidx rs1)) + (uimm.setWidth 64 <<< 3)
      { fall with mem := store64Mem s.mem a (s.reg (cregReg (.Cregidx rs2))) }
  | .Make_instruction_C (.C_BEQZ (imm, .Cregidx rs1)) =>
      if s.reg (cregReg (.Cregidx rs1)) = 0#64 then
        { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
      else fall
  | .Make_instruction_C (.C_J imm) =>
      { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 &&& ~~~(1 : Addr) }
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut fall rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI)) =>
      cpuPut fall rd (s.reg rs1 &&& imm.signExtend 64)
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut fall rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SRL)) =>
      cpuPut fall rd (s.reg rs1 >>> ((s.reg rs2).toNat % 64))
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then
        { s with pc := s.pc + imm.signExtend 64 }
      else fall
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1)) =>
      cpuPut fall rd ((s.mem (s.reg rs1 + imm.signExtend 64)).zeroExtend 64)
  | _ => fall

private def dataAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, _, true, 1)) =>
      [{ write := false, address := s.reg rs1 + imm.signExtend 64, bytes := 1 }]
  | .Make_instruction_C (.C_SD (uimm, .Cregidx rs1, _)) =>
      [{ write := true, address := s.reg (cregReg (.Cregidx rs1)) + (uimm.setWidth 64 <<< 3), bytes := 8 }]
  | _ => []

abbrev SailWalk (canRead : Addr → Nat → Bool) :=
  GenericSailWalk isRetIns dataAccesses cpuStep canRead

private def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
    ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = rawByte p i

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = fetchTextBytes p ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced p e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes p) q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => False)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .riscv64 m a)
        (spec.readable m a) (spec.writable m a) e m }

/-! ## Address, Memory, Fetch, BitVec, and Loop Helpers -/

private theorem maxCommitteesPerSlot_le_mul (p : Preset) :
    maxCommitteesPerSlot p ≤ 8 * committeeBitsBytes p := by
  cases p <;> decide

private theorem maxCommitteesPerSlot_le_64 (p : Preset) :
    maxCommitteesPerSlot p ≤ 64 := by
  cases p <;> decide

private theorem outMinBytes_eq_calc (p : Preset) :
    outMinBytes p = 24 + 8 * maxCommitteesPerSlot p := by
  cases p <;> decide

private theorem addr_add_within {base off len : Nat} (hfit : Fits base len) (hoff : off < len) :
    Within base len (addr (base + off)) := by
  unfold Fits at hfit
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64)]
  omega

private theorem bitAt_eq_shift_and (b : BitVec 8) (k : Nat) (hk : k < 8) :
    (((b.zeroExtend 64 >>> k) &&& 1#64) = 0#64) ↔ b.toNat.testBit k = false := by
  have hk64 : k < 64 := by omega
  have h0 : (((b.zeroExtend 64 >>> k) &&& 1#64) = 0#64) ↔
      (((b.zeroExtend 64 >>> k) &&& 1#64).toNat = 0) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  rw [h0]
  have hze : (b.zeroExtend 64).toNat = b.toNat := by
    change (b.setWidth 64).toNat = b.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, hze,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hm : (b.toNat / 2 ^ k) % 2 = 0 ∨ (b.toNat / 2 ^ k) % 2 = 1 := by omega
  rcases hm with h | h <;> simp [h]

private theorem collectIndices_step_one (m : Lantern.Reference.Memory) (base idx rem : Nat) :
    collectIndices m base idx (rem + 1) =
      (if bitAt m base idx then [idx] else []) ++ collectIndices m base (idx + 1) rem := by
  have h := collectIndices_append m base idx 1 rem
  rw [Nat.add_comm 1 rem] at h
  rw [h]
  simp [collectIndices]

private theorem collectIndices_zero (m : Lantern.Reference.Memory) (base idx : Nat) :
    collectIndices m base idx 0 = [] := rfl

private theorem collectIndices_eq_of_bits_eq (m₁ m₂ : Lantern.Reference.Memory) (cb n : Nat)
    (hbits : ∀ i < n, bitAt m₁ cb i = bitAt m₂ cb i) :
    ∀ rem idx, idx + rem ≤ n →
      collectIndices m₁ cb idx rem = collectIndices m₂ cb idx rem := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro idx hle
    simp only [collectIndices, hbits idx (by omega), ih (idx + 1) (by omega)]

/-- Write a list of 64-bit natural words starting at `base`. -/
private def writeList (m0 : Lantern.Reference.Memory) (base : Nat) : List Nat → Lantern.Reference.Memory
  | [] => m0
  | x :: xs => writeList (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) (base + 8) xs

private theorem writeList_append_one (m0 : Lantern.Reference.Memory) (base : Nat) (xs : List Nat) (v : Nat) :
    writeList m0 base (xs ++ [v]) =
      store64Mem (writeList m0 base xs) (addr (base + 8 * xs.length)) (BitVec.ofNat 64 v) := by
  induction xs generalizing m0 base with
  | nil => simp [writeList]
  | cons x xs ih =>
    simp only [List.cons_append, writeList, List.length_cons]
    rw [ih (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) (base + 8)]
    have ha : base + 8 + 8 * xs.length = base + 8 * (xs.length + 1) := by omega
    rw [ha]

private theorem writeList_outside (m0 : Lantern.Reference.Memory) (base : Nat) (xs : List Nat)
    (hfit : Fits base (8 * xs.length)) (p : Address) (hnot : ¬Within base (8 * xs.length) p) :
    writeList m0 base xs p = m0 p := by
  induction xs generalizing m0 base with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeList]
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, Nat.mul_add, Nat.mul_one] at hfit hnot
    have hfit0 : Fits base 8 := by unfold Fits at hfit ⊢; omega
    have hfit1 : Fits (base + 8) (8 * xs.length) := by unfold Fits at hfit ⊢; omega
    have hnot0 : ¬Within base 8 p := by
      intro h; apply hnot; unfold Within at h ⊢; omega
    have hnot1 : ¬Within (base + 8) (8 * xs.length) p := by
      intro h; apply hnot; unfold Within at h ⊢; omega
    rw [ih _ (base + 8) hfit1 hnot1, store64Mem_outside m0 base (BitVec.ofNat 64 x) hfit0 p hnot0]

private theorem u64At_writeList (m0 : Lantern.Reference.Memory) (base : Nat) (xs : List Nat)
    (hfit : Fits base (8 * xs.length)) (hlt : ∀ x ∈ xs, x < 2 ^ 64)
    (j : Nat) (hj : j < xs.length) :
    u64At (writeList m0 base xs) (base + 8 * j) = xs[j] := by
  induction xs generalizing m0 base j with
  | nil => cases hj
  | cons x xs ih =>
    simp only [writeList]
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, Nat.mul_add, Nat.mul_one] at hfit
    have hfit0 : Fits base 8 := by unfold Fits at hfit ⊢; omega
    have hfit1 : Fits (base + 8) (8 * xs.length) := by unfold Fits at hfit ⊢; omega
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      have hnw : ∀ k < 8, ¬Within (base + 8) (8 * xs.length) (addr (base + k)) := fun k hk hw => by
        unfold Within addr at hw
        have hlt64 : base + k < 2 ^ 64 := by unfold Fits at hfit0; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
      have hagree : ∀ k < 8,
          byteAt (writeList (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) (base + 8) xs) (base + k) =
          byteAt (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) (base + k) := fun k hk => by
        unfold byteAt
        rw [writeList_outside _ (base + 8) xs hfit1 (addr (base + k)) (hnw k hk)]
      have hu : u64At (writeList (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) (base + 8) xs) base =
          u64At (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) base := by
        unfold u64At
        have b0 := hagree 0 (by omega); simp only [Nat.add_zero] at b0
        have b1 := hagree 1 (by omega); have b2 := hagree 2 (by omega); have b3 := hagree 3 (by omega)
        have b4 := hagree 4 (by omega); have b5 := hagree 5 (by omega); have b6 := hagree 6 (by omega)
        have b7 := hagree 7 (by omega)
        simp only [readLE, b0, b1, b2, b3, b4, b5, b6, b7]
      rw [hu, u64At_store64Mem m0 base (BitVec.ofNat 64 x) hfit0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (hlt x List.mem_cons_self)]
    | succ j =>
      have hj' : j < xs.length := by rw [hlen] at hj; omega
      have hlt' : ∀ y ∈ xs, y < 2 ^ 64 := fun y hy => hlt y (List.mem_cons_of_mem x hy)
      have ha : base + 8 * (j + 1) = (base + 8) + 8 * j := by omega
      rw [ha]
      exact ih (store64Mem m0 (addr base) (BitVec.ofNat 64 x)) (base + 8) hfit1 hlt' j hj'

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = rawHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]; rfl

private theorem code_readValue_4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = rawWord p off := by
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

private theorem rawHalf_eq_rawWord_lo (p : Preset) (off : Nat) :
    rawHalf p off = (rawWord p off).extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [rawHalf, rawWord, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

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

private theorem pc_mod2_zero {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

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

/-! ## Public Filter & Preserved Register Helpers -/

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
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem dataBytes_append (e : Env) (write : Bool) (xs ys : List Event) :
    Contract.dataBytes e write (xs ++ ys) =
      Contract.dataBytes e write xs ++ Contract.dataBytes e write ys := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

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

/-! ## Fetch Precondition Helpers -/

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
    cases p <;> simp [presetTextBytes, fetchTextBytes, presetBytes] at hoff ⊢ <;> omega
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

/-! ## Generic Step Lemmas -/

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx 0#5, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) 0#5 rd .ADDI
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, h0, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADDI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) rd rd .ADDI
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd (s.reg rd + imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rsd (s.reg rsd + s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_sub {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (crsd crs2 : BitVec 3)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SUB (.Cregidx crsd, .Cregidx crs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_SUB (.Cregidx crsd, .Cregidx crs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let rsd := cregReg (.Cregidx crsd)
  let rs2 := cregReg (.Cregidx crs2)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .SUB))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins]
    simp [creg2reg_eq crsd, creg2reg_eq crs2, exp, rsd, rs2]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd - s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .SUB
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rsd (s.reg rsd - s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_andi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (crsd : BitVec 3)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ANDI (imm, .Cregidx crsd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ANDI (imm, .Cregidx crsd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let rsd := cregReg (.Cregidx crsd)
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx rsd, .Regidx rsd, .ANDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins]
    simp [creg2reg_eq crsd, exp, rsd, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd &&& imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) rsd rsd .ANDI
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 ins exp rsd (s.reg rsd &&& imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_srli {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (sh : BitVec 6) (crsd : BitVec 3)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SRLI (sh, .Cregidx crsd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_SRLI (sh, .Cregidx crsd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let rsd := cregReg (.Cregidx crsd)
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx rsd, .Regidx rsd, .SRLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins]
    simp [creg2reg_eq crsd, exp, rsd]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd >>> sh.toNat)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') sh rsd rsd .SRLI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 ins exp rsd (s.reg rsd >>> sh.toNat) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (uimm : BitVec 5) (crs1 crs2 : BitVec 3)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_d : RAMWindow (s.reg (cregReg (.Cregidx crs1)) + (uimm.setWidth 64 <<< 3)) 8)
    (hal_d : (s.reg (cregReg (.Cregidx crs1)) + (uimm.setWidth 64 <<< 3)).toNat % 8 = 0) :
    let ins := instruction.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let imm12 : BitVec 12 := zero_extend (m := 12) (uimm +++ 0b000#3)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_C_SD_off m s hagree hboard uimm crs1 crs2 (cregReg (.Cregidx crs1)) (cregReg (.Cregidx crs2))
      imm12 (creg2reg_eq crs1) (creg2reg_eq crs2) rfl (c_sd_imm_eq uimm) hwin_d hal_d
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_beqz {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 8) (crs1 : BitVec 3)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_BEQZ (imm, .Cregidx crs1))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_BEQZ (imm, .Cregidx crs1))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let imm13 : BitVec 13 := (imm +++ 0#1).signExtend 13
  let rs1 : Reg := cregReg (.Cregidx crs1)
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs1, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins]
    simp [creg2reg_eq crs1, exp, rs1, imm13, zreg, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm : imm13.signExtend 64 = (imm +++ 0#1).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) (imm +++ 0#1)
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by
    rw [himm]; exact append0_signExtend_even imm
  have hexec0 := run_BTYPE_BEQ next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 0#5 imm13 himm2 hm2
  dsimp only [next, pc'] at hexec0
  have hzero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  rw [hzero, himm] at hexec0
  have hexec1 : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg rs1 = 0#64) = true then setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.pc + (imm +++ 0#1).signExtend 64)
        else setNextPC m (cpuAdvance s 2).pc) := by
    simpa [decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 ins exp (decide (s.reg rs1 = 0#64))
      (s.pc + (imm +++ 0#1).signExtend 64) hexp hexec1
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    by_cases hcmp : s.reg rs1 = 0#64
    · simpa [ins, cpuStep, instBytes, rs1, hcmp, cpuAdvance] using hag'
    · simpa [ins, cpuStep, instBytes, rs1, hcmp, cpuAdvance] using hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag''⟩

private theorem step_c_j {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 11)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_J imm)) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_J imm)
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let imm21 : BitVec 21 := (imm +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (imm +++ 0#1).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) (imm +++ 0#1)
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by
    rw [himm]; exact append0_signExtend_even imm
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 ins exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_c_jr_ra {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf p off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_JR (.Regidx 1#5))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iT5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iT5) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexp : (executeSupported iT5).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iT5, exp, zreg, zeros]; rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 iT5 exp (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc iT5 hdec hret, hb', hag'⟩

private theorem step_i_itype {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord p off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (rs1 rd : Reg) (op : iop) (hop : op = .ADDI ∨ op = .ANDI)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  rcases hop with rfl | rfl
  · have hexec : (executeSupported ins).run next =
        .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm.signExtend 64)) := by
      simpa [ins] using exec_ITYPE next s (hagree.regs.next pc') imm rs1 rd .ADDI
    obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
    exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩
  · have hexec : (executeSupported ins).run next =
        .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 &&& imm.signExtend 64)) := by
      simpa [ins] using exec_ITYPE next s (hagree.regs.next pc') imm rs1 rd .ANDI
    obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
    exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_bgeu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord p off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec0 := run_BTYPE_BGEU next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 imm himm2 hm2
  dsimp only [next, pc'] at hexec0
  have hexec : (executeSupported ins).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true then
          setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + imm.signExtend 64)
        else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat))
      (s.pc + imm.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    by_cases hcmp : (s.reg rs2).toNat ≤ (s.reg rs1).toNat
    · simpa [ins, cpuStep, instBytes, hcmp, cpuAdvance] using hag'
    · simpa [ins, cpuStep, instBytes, hcmp, cpuAdvance] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_srli {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord p off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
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
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 >>> sh.toNat)) := by
    simpa [ins] using exec_SHIFTIOP next s (hagree.regs.next pc') sh rs1 rd .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, instBytes] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_srl {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord p off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (rs2 rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SRL))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SRL))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 >>> ((s.reg rs2).toNat % 64))) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .SRL
    have hsh : ((s.reg rs2).setWidth 6).toNat = (s.reg rs2).toNat % 64 := by
      simp [BitVec.toNat_setWidth]
    simpa [ins, hsh] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, instBytes] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_lbu0 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord p off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_L (.LOAD (0#12, .Regidx rs1, .Regidx rd, true, 1))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_b : RAMWindow (s.reg rs1) 1)
    (hspan_b : canReadSpan canRead (s.reg rs1) 1 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (0#12, .Regidx rs1, .Regidx rd, true, 1))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hadd : s.reg rs1 + (0#12 : BitVec 12).signExtend 64 = s.reg rs1 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hexec0 := execute_LOAD1_RAM next s rs1 rd 0#12 true
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
    (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
  rw [hadd] at hexec0
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd ((s.mem (s.reg rs1)).zeroExtend 64)) := by
    simpa [ins] using hexec0 hwin_b hspan_b
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 ins rd ((s.mem (s.reg rs1)).zeroExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, instBytes, hadd] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

/-! ## Prologue Execution -/

private theorem addrList8_eq (a : Nat) :
    DataAccess.addresses { write := true, address := addr a, bytes := 8 } =
      (List.range 8).map fun j => addr a + BitVec.ofNat 64 j := by
  simp [DataAccess.addresses, List.range_succ]

private theorem addrList1_eq (a : Nat) :
    DataAccess.addresses { write := false, address := addr a, bytes := 1 } = [addr a] := by
  simp [DataAccess.addresses]

set_option maxHeartbeats 800000 in
private theorem eval_prologue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ m1 s1 pfxEvs,
      (∀ mf f restEvs,
        SailWalk e.canRead m1 s1 mf f restEvs →
        SailWalk e.canRead e.sail e.cpu mf f (pfxEvs ++ restEvs)) ∧
      ScalarBoard m1 ∧
      StateAgrees e.canRead m1 s1 ∧
      CodePlaced a.preset e.base s1.mem ∧
      s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      s1.mem = store64Mem m (addr (a.out + 8)) 24#64 ∧
      s1.reg 1#5 = e.cpu.reg 1#5 ∧
      s1.reg 5#5 = BitVec.ofNat 64 (maxCommitteesPerSlot a.preset) ∧
      s1.reg 10#5 = addr a.committeeBits ∧
      s1.reg 11#5 = addr a.out ∧
      s1.reg 12#5 = addr (a.out + 24) ∧
      s1.reg 13#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ pfxEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false pfxEvs = [] ∧
      Contract.dataBytes e true pfxEvs =
        ((List.range 8).map fun j => addr (a.out + 8) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      Contract.calls e pfxEvs = [] ∧
      pfxEvs.length = 5 := by
  have hbd : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    hImg.2.2.2.1 ▸ hAdm.board
  have hboard0 := hbd.1
  have hram0 := hbd.2
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := hImg.2.2.1 ▸ hAdm.view
  have hpl0 : CodePlaced a.preset e.base e.cpu.mem := hImg.2.2.2.2.1 ▸ hAdm.placed
  have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImg.2.2.2.2.2.1 ▸ hAdm.imageRead
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hImg.2.1]
  have ha10 : e.cpu.reg 10#5 = addr a.committeeBits :=
    hAdm.argRegs 0 (by simp [argsList, Lantern.Reference.GetCommitteeIndices.argsList])
  have ha11 : e.cpu.reg 11#5 = addr a.out :=
    hAdm.argRegs 1 (by simp [argsList, Lantern.Reference.GetCommitteeIndices.argsList])
  have hout_eq := outMinBytes_eq_calc a.preset
  have hmax_pos : 0 < maxCommitteesPerSlot a.preset := by cases a.preset <;> decide
  have hal_out : a.out % 8 = 0 := hEnt.1
  have hfit_out : Fits a.out (outMinBytes a.preset) := hEnt.2.2.1
  have hfit_out' : a.out + (24 + 8 * maxCommitteesPerSlot a.preset) ≤ 2 ^ 64 := by
    have hf : a.out + outMinBytes a.preset ≤ 2 ^ 64 := hfit_out
    rw [hout_eq] at hf; exact hf
  have hfit_out8 : Fits (a.out + 8) 8 := by unfold Fits; omega
  have hal_out8 : (a.out + 8) % 8 = 0 := by omega
  have hspan_out8 : ∀ j < 8, e.canRead (addr (a.out + 8) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hAdm.writePerm _ (by
      change Within a.out (outMinBytes a.preset) _
      rw [hout_eq]
      exact addr_within_sub (by omega) (off := 8) (by omega) hj)).1
  have hwin_out8 : RAMWindow (addr (a.out + 8)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.out + 8) hfit_out8 hspan_out8
  have hpl_m : CodePlaced a.preset e.base m :=
    ⟨hpl0.1, hpl0.2.1, fun i hi => (hAdm.memory _).symm.trans (hpl0.2.2 i hi)⟩
  -- Step 0: c.li a2, 0x18
  obtain ⟨m1, hs1, hb1, hag1⟩ :=
    step_c_li a.preset e.sail e.cpu e.base 0 (by cases a.preset <;> decide) (by decide)
      0x4661#16 (ph_00 a.preset) (by decide) 0x18#6 12#5 (dec_iP0 e.sail hboard0.bare)
      hboard0 hagree0 hpl0 him0 hpc0
  let s1 := cpuStep e.cpu iP0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    dsimp only [s1, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by
    dsimp only [s1, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1_mem]; exact hpl0
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance e.cpu 2) 12#5 _).reg 1#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_10 : s1.reg 10#5 = addr a.committeeBits := by
    change (cpuPut (cpuAdvance e.cpu 2) 12#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha10]
  have hs1_11 : s1.reg 11#5 = addr a.out := by
    change (cpuPut (cpuAdvance e.cpu 2) 12#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha11]
  have hs1_12 : s1.reg 12#5 = 24#64 := by
    change (cpuPut (cpuAdvance e.cpu 2) 12#5 ((0x18#6 : BitVec 6).signExtend 64)).reg 12#5 = _
    rw [cpuPut_reg_eq _ (by decide)]; decide
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance e.cpu 2) 12#5 _).reg 2#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, h12, _, _, _⟩ := lp64d_preserved_ne hr
    change (cpuPut (cpuAdvance e.cpu 2) 12#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_ne _ h0 h12, cpuAdvance_reg]
  -- Step 1: c.sd a2, 8(a1)
  have htarg_p1 : s1.reg (cregReg (.Cregidx 3#3)) + ((1#5 : BitVec 5).setWidth 64 <<< 3) = addr (a.out + 8) := by
    have hcr3 : cregReg (.Cregidx 3#3) = 11#5 := rfl
    rw [hcr3, hs1_11, show ((1#5 : BitVec 5).setWidth 64 <<< 3) = BitVec.ofNat 64 8 from by decide,
      addr_add_nat a.out 8 (by omega)]
  have hal_p1 : (s1.reg (cregReg (.Cregidx 3#3)) + ((1#5 : BitVec 5).setWidth 64 <<< 3)).toNat % 8 = 0 := by
    rw [htarg_p1]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out + 8 < 2 ^ 64), hal_out8]
  obtain ⟨m2, hs2, hb2, hag2⟩ :=
    step_c_sd a.preset m1 s1 e.base 2 (by cases a.preset <;> decide) (by decide)
      0xe590#16 (ph_02 a.preset) (by decide) 1#5 3#3 4#3 (dec_iP1 m1 hb1.bare)
      hb1 hag1 hs1_pl him0 hs1_pc (htarg_p1 ▸ hwin_out8) hal_p1
  let s2 := cpuStep s1 iP1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    dsimp only [s2, cpuStep, instBytes]; rw [cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = store64Mem m (addr (a.out + 8)) 24#64 := by
    have hcr4 : cregReg (.Cregidx 4#3) = 12#5 := rfl
    change store64Mem s1.mem (s1.reg (cregReg (.Cregidx 3#3)) + ((1#5 : BitVec 5).setWidth 64 <<< 3))
      (s1.reg (cregReg (.Cregidx 4#3))) = _
    rw [htarg_p1, hcr4, hs1_12, hs1_mem]
    exact congrArg (fun mem => store64Mem mem (addr (a.out + 8)) 24#64) (funext hAdm.memory)
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by
    rw [hs2_mem]
    refine codePlaced_store64 hpl_m (a.out + 8) 24#64 (fun q hq hwi => ?_) hfit_out8
    have hw : spec.writable m a q := by
      change Within a.out (outMinBytes a.preset) q
      rw [hout_eq]; unfold Within at hwi ⊢; omega
    exact hAdm.dataApart q hw (by
      change Within e.base.toNat (fetchTextBytes a.preset) q at hq
      change Within e.base.toNat e.textBytes q
      rw [hImg.1]; exact hq)
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := hs1_1
  have hs2_10 : s2.reg 10#5 = addr a.committeeBits := hs1_10
  have hs2_11 : s2.reg 11#5 = addr a.out := hs1_11
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := hs1_2
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hs1_pres
  -- Step 2: addi a2, a1, 24
  obtain ⟨m3, hs3, hb3, hag3⟩ :=
    step_i_itype a.preset m2 s2 e.base 4 (by cases a.preset <;> decide) (by decide)
      0x01858613#32 (pw_04 a.preset) (by decide) 0x018#12 11#5 12#5 .ADDI (Or.inl rfl)
      (dec_iP2 m2 hb2.bare) hb2 hag2 hs2_pl him0 hs2_pc
  let s3 := cpuStep s2 iP2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
    dsimp only [s3, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by
    dsimp only [s3, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s2 4) 12#5 _).reg 1#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
  have hs3_10 : s3.reg 10#5 = addr a.committeeBits := by
    change (cpuPut (cpuAdvance s2 4) 12#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
  have hs3_11 : s3.reg 11#5 = addr a.out := by
    change (cpuPut (cpuAdvance s2 4) 12#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_11]
  have hs3_12 : s3.reg 12#5 = addr (a.out + 24) := by
    change (cpuPut (cpuAdvance s2 4) 12#5 (s2.reg 11#5 + (0x018#12 : BitVec 12).signExtend 64)).reg 12#5 = _
    rw [cpuPut_reg_eq _ (by decide), hs2_11, show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl,
      addr_add_nat a.out 24 (by omega)]
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s2 4) 12#5 _).reg 2#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, h12, _, _, _⟩ := lp64d_preserved_ne hr
    change (cpuPut (cpuAdvance s2 4) 12#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_ne _ h0 h12, cpuAdvance_reg, hs2_pres r hr]
  -- Step 3: c.li a3, 0
  obtain ⟨m4, hs4, hb4, hag4⟩ :=
    step_c_li a.preset m3 s3 e.base 8 (by cases a.preset <;> decide) (by decide)
      0x4681#16 (ph_08 a.preset) (by decide) 0#6 13#5 (dec_iP3 m3 hb3.bare)
      hb3 hag3 (hs3_mem ▸ hs2_pl) him0 hs3_pc
  let s4 := cpuStep s3 iP3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
    dsimp only [s4, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = s2.mem := by
    dsimp only [s4, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s3 2) 13#5 _).reg 1#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
  have hs4_10 : s4.reg 10#5 = addr a.committeeBits := by
    change (cpuPut (cpuAdvance s3 2) 13#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
  have hs4_11 : s4.reg 11#5 = addr a.out := by
    change (cpuPut (cpuAdvance s3 2) 13#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
  have hs4_12 : s4.reg 12#5 = addr (a.out + 24) := by
    change (cpuPut (cpuAdvance s3 2) 13#5 _).reg 12#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_12]
  have hs4_13 : s4.reg 13#5 = 0#64 := by
    change (cpuPut (cpuAdvance s3 2) 13#5 ((0#6 : BitVec 6).signExtend 64)).reg 13#5 = _
    rw [cpuPut_reg_eq _ (by decide)]; rfl
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s3 2) 13#5 _).reg 2#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, h13, _, _⟩ := lp64d_preserved_ne hr
    change (cpuPut (cpuAdvance s3 2) 13#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_ne _ h0 h13, cpuAdvance_reg, hs3_pres r hr]
  -- Step 4: preset-dependent bound into t0 (x5)
  have hstep4 : ∃ m5 i4,
      stepScalar.run m4 = .ok (some i4) m5 ∧
      isRetIns i4 = false ∧
      ScalarBoard m5 ∧
      StateAgrees e.canRead m5 (cpuStep s4 i4) ∧
      (cpuStep s4 i4).pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      (cpuStep s4 i4).mem = store64Mem m (addr (a.out + 8)) 24#64 ∧
      (cpuStep s4 i4).reg 1#5 = e.cpu.reg 1#5 ∧
      (cpuStep s4 i4).reg 5#5 = BitVec.ofNat 64 (maxCommitteesPerSlot a.preset) ∧
      (cpuStep s4 i4).reg 10#5 = addr a.committeeBits ∧
      (cpuStep s4 i4).reg 11#5 = addr a.out ∧
      (cpuStep s4 i4).reg 12#5 = addr (a.out + 24) ∧
      (cpuStep s4 i4).reg 13#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, (cpuStep s4 i4).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      dataAccesses s4 i4 = [] := by
    cases hp : a.preset
    · obtain ⟨m5, hs5, hb5, hag5⟩ :=
        step_i_itype .mainnet m4 s4 e.base 10 (by decide) (by decide)
          0x04000293#32 pw_m0a (by decide) 0x040#12 0#5 5#5 .ADDI (Or.inl rfl)
          (dec_iPm4 m4 hb4.bare) hb4 hag4 (hp ▸ hs4_mem ▸ hs2_pl) (hp ▸ him0) hs4_pc
      refine ⟨m5, iPm4, hs5, rfl, hb5, hag5, ?_, hs2_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · dsimp only [cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      · change (cpuPut (cpuAdvance s4 4) 5#5 _).reg 1#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
      · change (cpuPut (cpuAdvance s4 4) 5#5 (s4.reg 0#5 + (0x040#12 : BitVec 12).signExtend 64)).reg 5#5 = _
        rw [cpuPut_reg_eq _ (by decide), show s4.reg 0#5 = 0#64 from by simp [CPU.reg]]
        decide
      · change (cpuPut (cpuAdvance s4 4) 5#5 _).reg 10#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
      · change (cpuPut (cpuAdvance s4 4) 5#5 _).reg 11#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
      · change (cpuPut (cpuAdvance s4 4) 5#5 _).reg 12#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
      · change (cpuPut (cpuAdvance s4 4) 5#5 _).reg 13#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
      · intro r hr; obtain ⟨h0, _, h5, _, _, _, _, _⟩ := lp64d_preserved_ne hr
        change (cpuPut (cpuAdvance s4 4) 5#5 _).reg (BitVec.ofNat 5 r) = _
        rw [cpuPut_reg_ne _ h0 h5, cpuAdvance_reg, hs4_pres r hr]
    · obtain ⟨m5, hs5, hb5, hag5⟩ :=
        step_c_li .minimal m4 s4 e.base 10 (by decide) (by decide)
          0x4291#16 ph_n0a (by decide) 4#6 5#5 (dec_iPn4 m4 hb4.bare)
          hb4 hag4 (hp ▸ hs4_mem ▸ hs2_pl) (hp ▸ him0) hs4_pc
      refine ⟨m5, iPn4, hs5, rfl, hb5, hag5, ?_, hs2_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · dsimp only [cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      · change (cpuPut (cpuAdvance s4 2) 5#5 _).reg 1#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
      · change (cpuPut (cpuAdvance s4 2) 5#5 ((4#6 : BitVec 6).signExtend 64)).reg 5#5 = _
        rw [cpuPut_reg_eq _ (by decide)]
        decide
      · change (cpuPut (cpuAdvance s4 2) 5#5 _).reg 10#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
      · change (cpuPut (cpuAdvance s4 2) 5#5 _).reg 11#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
      · change (cpuPut (cpuAdvance s4 2) 5#5 _).reg 12#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
      · change (cpuPut (cpuAdvance s4 2) 5#5 _).reg 13#5 = _
        rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
      · intro r hr; obtain ⟨h0, _, h5, _, _, _, _, _⟩ := lp64d_preserved_ne hr
        change (cpuPut (cpuAdvance s4 2) 5#5 _).reg (BitVec.ofNat 5 r) = _
        rw [cpuPut_reg_ne _ h0 h5, cpuAdvance_reg, hs4_pres r hr]
  obtain ⟨m5, i4, hs5, hnr4, hb5, hag5, hs5_pc, hs5_mem, hs5_1, hs5_5, hs5_10, hs5_11, hs5_12, hs5_13, hs5_pres, hda4⟩ := hstep4
  let s5 := cpuStep s4 i4
  have hda1 : dataAccesses s1 iP1 = [{ write := true, address := addr (a.out + 8), bytes := 8 }] := by
    dsimp only [dataAccesses]; rw [htarg_p1]
  have hs5_pl : CodePlaced a.preset e.base s5.mem := by rw [hs5_mem, ← hs2_mem]; exact hs2_pl
  let pfxEvs : List Event := [
    { pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := [], target := none },
    { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 iP1, target := none },
    { pc := s2.pc, sp := s2.reg 2#5, accesses := [], target := none },
    { pc := s3.pc, sp := s3.reg 2#5, accesses := [], target := none },
    { pc := s4.pc, sp := s4.reg 2#5, accesses := [], target := none }
  ]
  refine ⟨m5, s5, pfxEvs, ?_, hb5, hag5, hs5_pl, hs5_pc, hs5_mem,
    hs5_1, hs5_5, hs5_10, hs5_11, hs5_12, hs5_13, hs5_pres, ?_, ?_, ?_, rfl, rfl⟩
  · intro mf f restEvs hrest
    have hstep4' : SailWalk e.canRead m4 s4 mf f
        ({ pc := s4.pc, sp := s4.reg 2#5, accesses := [], target := none } :: restEvs) := by
      rw [← hda4]; exact .step hnr4 hs5 rfl hag5 hrest
    exact .step rfl hs1 rfl hag1
      (.step rfl hs2 rfl hag2
        (.step rfl hs3 rfl hag3
          (.step rfl hs4 rfl hag4 hstep4')))
  · intro ev hev
    simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hs1_2 | exact hs2_2 | exact hs3_2 | exact hs4_2
  · simp [pfxEvs, dataBytes_eq_filter, hda1]
  · simp [pfxEvs, dataBytes_eq_filter, hda1, addrList8_eq]

/-! ## Loop Trace Helpers & Inductive Execution -/

private def loopReads (a : Args) : Nat → Nat → List Lantern.Reference.Address
  | 0, _ => []
  | n + 1, idx => addr (a.committeeBits + idx / 8) :: loopReads a n (idx + 1)

private def loopWrites (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Lantern.Reference.Address
  | 0, _, _ => []
  | n + 1, idx, accLen =>
    if bitAt m a.committeeBits idx then
      ((List.range 8).map fun j => addr (a.out + 24 + 8 * accLen) + BitVec.ofNat 64 j) ++
        loopWrites m a n (idx + 1) (accLen + 1)
    else
      loopWrites m a n (idx + 1) accLen

set_option maxHeartbeats 800000 in
private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ rem idx m0 s0 (acc : List Nat),
      idx + rem = maxCommitteesPerSlot a.preset →
      acc.length ≤ idx →
      ScalarBoard m0 →
      StateAgrees e.canRead m0 s0 →
      CodePlaced a.preset e.base s0.mem →
      s0.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      s0.mem = writeList (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 24) acc →
      s0.reg 1#5 = e.cpu.reg 1#5 →
      s0.reg 5#5 = BitVec.ofNat 64 (maxCommitteesPerSlot a.preset) →
      s0.reg 10#5 = addr a.committeeBits →
      s0.reg 11#5 = addr a.out →
      s0.reg 12#5 = addr (a.out + 24 + 8 * acc.length) →
      s0.reg 13#5 = BitVec.ofNat 64 idx →
      (∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ m1 s1 loopEvs,
        (∀ mf f restEvs,
          SailWalk e.canRead m1 s1 mf f restEvs →
          SailWalk e.canRead m0 s0 mf f (loopEvs ++ restEvs)) ∧
        ScalarBoard m1 ∧
        StateAgrees e.canRead m1 s1 ∧
        CodePlaced a.preset e.base s1.mem ∧
        s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
        s1.mem = writeList (store64Mem m (addr (a.out + 8)) 24#64)
          (a.out + 24) (acc ++ collectIndices m a.committeeBits idx rem) ∧
        s1.reg 1#5 = e.cpu.reg 1#5 ∧
        s1.reg 11#5 = addr a.out ∧
        s1.reg 12#5 = addr (a.out + 24 + 8 * (acc ++ collectIndices m a.committeeBits idx rem).length) ∧
        (∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ ev ∈ loopEvs, ev.sp = e.cpu.reg 2#5) ∧
        Contract.dataBytes e false loopEvs = (loopReads a rem idx).filter (pubFilter e) ∧
        Contract.dataBytes e true loopEvs = (loopWrites m a rem idx acc.length).filter (pubFilter e) ∧
        Contract.calls e loopEvs = [] ∧
        loopEvs.length = 1 + 10 * rem + 2 * (collectIndices m a.committeeBits idx rem).length
  | 0, idx, m0, s0, acc, hrem, hacc_le, hb0, hag0, hpl0, hpc0, hmem0, hr1, hr5, _, hr11, hr12, hr13, hpres => by
    have hhi : idx = maxCommitteesPerSlot a.preset := by omega
    subst hhi
    have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
      hImg.2.2.2.2.2.1 ▸ hAdm.imageRead
    have hlt64 : maxCommitteesPerSlot a.preset < 2 ^ 64 := by cases a.preset <;> decide
    have hge_cond : (s0.reg 5#5).toNat ≤ (s0.reg 13#5).toNat := by
      rw [hr5, hr13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Nat.le_refl _
    obtain ⟨m1, hs1, hb1, hag1⟩ :=
      step_i_bgeu a.preset m0 s0 e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x0256f163#32 (lw_00 a.preset) (by decide) 0x022#13 5#5 13#5 (by decide)
        (dec_iL0 m0 hb0.bare) hb0 hag0 hpl0 him0 hpc0
    let s1 := cpuStep s0 iL0
    have hs1_def : s1 = { s0 with pc := s0.pc + (0x022#13 : BitVec 13).signExtend 64 } := by
      dsimp only [s1, cpuStep]; simp only [hge_cond, ↓reduceIte]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs1_def]; dsimp only
      rw [hpc0, show (0x022#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 34 from by decide,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      cases a.preset <;> rfl
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]
    let ev0 : Event := { pc := s0.pc, sp := s0.reg 2#5, accesses := dataAccesses s0 iL0, target := none }
    refine ⟨m1, s1, [ev0], ?_, hb1, hag1, hs1_mem ▸ hpl0, hs1_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · intro mf f restEvs hrest
      exact .step rfl hs1 rfl hag1 hrest
    · rw [collectIndices_zero, List.append_nil, hs1_mem, hmem0]
    · rw [hs1_def]; exact hr1
    · rw [hs1_def]; exact hr11
    · rw [collectIndices_zero, List.append_nil, hs1_def]; exact hr12
    · intro r hr; rw [hs1_def]; exact hpres r hr
    · intro ev hev; simp only [ev0, List.mem_singleton] at hev; subst hev
      exact hpres 2 (by decide)
    · simp [ev0, dataBytes_eq_filter, dataAccesses, loopReads]
    · simp [ev0, dataBytes_eq_filter, dataAccesses, loopWrites]
    · rw [collectIndices_zero]; simp
  | rem + 1, idx, m0, s0, acc, hrem, hacc_le, hb0, hag0, hpl0, hpc0, hmem0, hr1, hr5, hr10, hr11, hr12, hr13, hpres => by
    have hbd : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
      hImg.2.2.2.1 ▸ hAdm.board
    have hram0 := hbd.2
    have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
      hImg.2.2.2.2.2.1 ▸ hAdm.imageRead
    have hlt_max : idx < maxCommitteesPerSlot a.preset := by omega
    have hmax_lt64 : maxCommitteesPerSlot a.preset < 2 ^ 64 := by cases a.preset <;> decide
    have hidx_lt64 : idx < 2 ^ 64 := by omega
    have hmax_pos : 0 < maxCommitteesPerSlot a.preset := by cases a.preset <;> decide
    have hal_out : a.out % 8 = 0 := hEnt.1
    have hfit_cb : Fits a.committeeBits (committeeBitsBytes a.preset) := hEnt.2.1
    have hout_eq := outMinBytes_eq_calc a.preset
    have hfit_out : Fits a.out (outMinBytes a.preset) := hEnt.2.2.1
    have hfit_out' : a.out + (24 + 8 * maxCommitteesPerSlot a.preset) ≤ 2 ^ 64 := by
      have hf : a.out + outMinBytes a.preset ≤ 2 ^ 64 := hfit_out
      rw [hout_eq] at hf; exact hf
    have hmul_le := maxCommitteesPerSlot_le_mul a.preset
    have hdiv_lt : idx / 8 < committeeBitsBytes a.preset :=
      Nat.div_lt_of_lt_mul (by omega)
    -- Step 0 (loop): bgeu a3, t0, +34 (NOT taken)
    have hnot_ge : ¬((s0.reg 5#5).toNat ≤ (s0.reg 13#5).toNat) := by
      rw [hr5, hr13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmax_lt64, Nat.mod_eq_of_lt hidx_lt64]
      omega
    obtain ⟨m1, hs1, hb1, hag1⟩ :=
      step_i_bgeu a.preset m0 s0 e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x0256f163#32 (lw_00 a.preset) (by decide) 0x022#13 5#5 13#5 (by decide)
        (dec_iL0 m0 hb0.bare) hb0 hag0 hpl0 him0 hpc0
    let s1 := cpuStep s0 iL0
    have hs1_def : s1 = cpuAdvance s0 4 := by
      dsimp only [s1, cpuStep, instBytes]; simp only [hnot_ge, ↓reduceIte]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 4) := by
      rw [hs1_def, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuAdvance_mem]
    have hs1_reg (r : Reg) : s1.reg r = s0.reg r := by rw [hs1_def, cpuAdvance_reg]
    -- Step 1 (loop): srli a4, a3, 3
    obtain ⟨m2, hs2, hb2, hag2⟩ :=
      step_i_srli a.preset m1 s1 e.base (loopOff a.preset + 4) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x0036d713#32 (lw_04 a.preset) (by decide) 3#6 13#5 14#5
        (dec_iL1 m1 hb1.bare) hb1 hag1 (hs1_mem ▸ hpl0) him0 hs1_pc
    let s2 := cpuStep s1 iL1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 8) := by
      dsimp only [s2, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_mem : s2.mem = s0.mem := by
      dsimp only [s2, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (idx / 8) := by
      change (cpuPut (cpuAdvance s1 4) 14#5 (s1.reg 13#5 >>> (3#6 : BitVec 6).toNat)).reg 14#5 = _
      rw [cpuPut_reg_eq _ (by decide), hs1_reg, hr13]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hidx_lt64, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hs2_ne14 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 14#5) : s2.reg r = s0.reg r := by
      change (cpuPut (cpuAdvance s1 4) 14#5 _).reg r = _
      rw [cpuPut_reg_ne _ h0 hne, cpuAdvance_reg, hs1_reg]
    -- Step 2 (loop): c.add a4, a0
    obtain ⟨m3, hs3, hb3, hag3⟩ :=
      step_c_add a.preset m2 s2 e.base (loopOff a.preset + 8) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x972a#16 (lh_08 a.preset) (by decide) 14#5 10#5
        (dec_iL2 m2 hb2.bare) hb2 hag2 (hs2_mem ▸ hpl0) him0 hs2_pc
    let s3 := cpuStep s2 iL2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 10) := by
      dsimp only [s3, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by
      dsimp only [s3, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_14 : s3.reg 14#5 = addr (a.committeeBits + idx / 8) := by
      change (cpuPut (cpuAdvance s2 2) 14#5 (s2.reg 14#5 + s2.reg 10#5)).reg 14#5 = _
      rw [cpuPut_reg_eq _ (by decide), hs2_14, hs2_ne14 10#5 (by decide) (by decide), hr10,
        BitVec.add_comm, addr_add_nat a.committeeBits (idx / 8) (by unfold Fits at hfit_cb; omega)]
    have hs3_ne14 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 14#5) : s3.reg r = s0.reg r := by
      change (cpuPut (cpuAdvance s2 2) 14#5 _).reg r = _
      rw [cpuPut_reg_ne _ h0 hne, cpuAdvance_reg, hs2_ne14 r h0 hne]
    -- Step 3 (loop): lbu a4, 0(a4)
    have hread_cb : e.canRead (addr (a.committeeBits + idx / 8)) 1 = true := by
      apply hAdm.readPerm
      exact addr_add_within hfit_cb hdiv_lt
    have hwin_cb : RAMWindow (s3.reg 14#5) 1 := hs3_14 ▸ hram0 _ hread_cb
    have hspan_cb : canReadSpan e.canRead (s3.reg 14#5) 1 = true := by
      rw [hs3_14]; simp [canReadSpan, hread_cb]
    obtain ⟨m4, hs4, hb4, hag4⟩ :=
      step_i_lbu0 a.preset m3 s3 e.base (loopOff a.preset + 10) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x00074703#32 (lw_10 a.preset) (by decide) 14#5 14#5
        (dec_iL3 m3 hb3.bare) hb3 hag3 (hs3_mem ▸ hpl0) him0 hs3_pc hwin_cb hspan_cb
    let s4 := cpuStep s3 iL3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 14) := by
      simp only [s4, cpuStep, instBytes, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by
      simp only [s4, cpuStep, instBytes, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hmem_cb_eq : s0.mem (addr (a.committeeBits + idx / 8)) = m (addr (a.committeeBits + idx / 8)) := by
      rw [hmem0]
      have hfit_acc : Fits (a.out + 24) (8 * acc.length) := by unfold Fits; omega
      have hfit_8 : Fits (a.out + 8) 8 := by unfold Fits; omega
      have hap : a.committeeBits + committeeBitsBytes a.preset ≤ a.out ∨
          a.out + (24 + 8 * maxCommitteesPerSlot a.preset) ≤ a.committeeBits := by
        have ha := hEnt.2.2.2; rw [hout_eq] at ha; exact ha
      have hcb_nat : (addr (a.committeeBits + idx / 8)).toNat = a.committeeBits + idx / 8 := by
        unfold Fits at hfit_cb
        simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.committeeBits + idx / 8 < 2 ^ 64)]
      have hnw_acc : ¬Within (a.out + 24) (8 * acc.length) (addr (a.committeeBits + idx / 8)) := by
        intro hw; unfold Within at hw; rw [hcb_nat] at hw; omega
      have hnw_8 : ¬Within (a.out + 8) 8 (addr (a.committeeBits + idx / 8)) := by
        intro hw; unfold Within at hw; rw [hcb_nat] at hw; omega
      rw [writeList_outside _ (a.out + 24) acc hfit_acc _ hnw_acc,
        store64Mem_outside m (a.out + 8) 24#64 hfit_8 _ hnw_8]
    have hs4_14 : s4.reg 14#5 = (m (addr (a.committeeBits + idx / 8))).zeroExtend 64 := by
      change (cpuPut (cpuAdvance s3 4) 14#5 ((s3.mem (s3.reg 14#5 + (0#12 : BitVec 12).signExtend 64)).zeroExtend 64)).reg 14#5 = _
      rw [cpuPut_reg_eq _ (by decide), show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero,
        hs3_14, hs3_mem, hmem_cb_eq]
    have hs4_ne14 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 14#5) : s4.reg r = s0.reg r := by
      change (cpuPut (cpuAdvance s3 4) 14#5 _).reg r = _
      rw [cpuPut_reg_ne _ h0 hne, cpuAdvance_reg, hs3_ne14 r h0 hne]
    -- Step 4 (loop): andi a5, a3, 7
    obtain ⟨m5, hs5, hb5, hag5⟩ :=
      step_i_itype a.preset m4 s4 e.base (loopOff a.preset + 14) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x0076f793#32 (lw_14 a.preset) (by decide) 7#12 13#5 15#5 .ANDI (Or.inr rfl)
        (dec_iL4 m4 hb4.bare) hb4 hag4 (hs4_mem ▸ hpl0) him0 hs4_pc
    let s5 := cpuStep s4 iL4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) := by
      dsimp only [s5, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = s0.mem := by
      dsimp only [s5, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_15 : s5.reg 15#5 = BitVec.ofNat 64 (idx % 8) := by
      change (cpuPut (cpuAdvance s4 4) 15#5 (s4.reg 13#5 &&& (7#12 : BitVec 12).signExtend 64)).reg 15#5 = _
      rw [cpuPut_reg_eq _ (by decide), hs4_ne14 13#5 (by decide) (by decide), hr13]
      apply BitVec.eq_of_toNat_eq
      have hand7 : idx &&& 7 = idx % 8 := by simpa using Nat.and_two_pow_sub_one_eq_mod idx 3
      simp [BitVec.toNat_and, Nat.mod_eq_of_lt hidx_lt64, hand7, Nat.mod_eq_of_lt (by omega : idx % 8 < 2 ^ 64)]
    have hs5_14 : s5.reg 14#5 = (m (addr (a.committeeBits + idx / 8))).zeroExtend 64 := by
      change (cpuPut (cpuAdvance s4 4) 15#5 _).reg 14#5 = _
      rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
    have hs5_ne145 (r : Reg) (h0 : r ≠ 0#5) (h14 : r ≠ 14#5) (h15 : r ≠ 15#5) : s5.reg r = s0.reg r := by
      change (cpuPut (cpuAdvance s4 4) 15#5 _).reg r = _
      rw [cpuPut_reg_ne _ h0 h15, cpuAdvance_reg, hs4_ne14 r h0 h14]
    -- Step 5 (loop): srl a4, a4, a5
    obtain ⟨m6, hs6, hb6, hag6⟩ :=
      step_i_srl a.preset m5 s5 e.base (loopOff a.preset + 18) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x00f75733#32 (lw_18 a.preset) (by decide) 15#5 14#5 14#5
        (dec_iL5 m5 hb5.bare) hb5 hag5 (hs5_mem ▸ hpl0) him0 hs5_pc
    let s6 := cpuStep s5 iL5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 22) := by
      dsimp only [s6, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_mem : s6.mem = s0.mem := by
      dsimp only [s6, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_14 : s6.reg 14#5 = (m (addr (a.committeeBits + idx / 8))).zeroExtend 64 >>> (idx % 8) := by
      change (cpuPut (cpuAdvance s5 4) 14#5 (s5.reg 14#5 >>> ((s5.reg 15#5).toNat % 64))).reg 14#5 = _
      rw [cpuPut_reg_eq _ (by decide), hs5_14, hs5_15, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx % 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx % 8 < 64)]
    have hs6_ne145 (r : Reg) (h0 : r ≠ 0#5) (h14 : r ≠ 14#5) (h15 : r ≠ 15#5) : s6.reg r = s0.reg r := by
      change (cpuPut (cpuAdvance s5 4) 14#5 _).reg r = _
      rw [cpuPut_reg_ne _ h0 h14, cpuAdvance_reg, hs5_ne145 r h0 h14 h15]
    -- Step 6 (loop): c.andi a4, 1
    obtain ⟨m7, hs7, hb7, hag7⟩ :=
      step_c_andi a.preset m6 s6 e.base (loopOff a.preset + 22) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0x8b05#16 (lh_22 a.preset) (by decide) 1#6 6#3
        (dec_iL6 m6 hb6.bare) hb6 hag6 (hs6_mem ▸ hpl0) him0 hs6_pc
    let s7 := cpuStep s6 iL6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 24) := by
      dsimp only [s7, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs7_mem : s7.mem = s0.mem := by
      dsimp only [s7, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_14 : s7.reg 14#5 = ((m (addr (a.committeeBits + idx / 8))).zeroExtend 64 >>> (idx % 8)) &&& 1#64 := by
      change (cpuPut (cpuAdvance s6 2) (cregReg (.Cregidx 6#3)) _).reg 14#5 = _
      rw [show cregReg (.Cregidx 6#3) = 14#5 from rfl, cpuPut_reg_eq _ (by decide), hs6_14]
      rfl
    have hs7_ne145 (r : Reg) (h0 : r ≠ 0#5) (h14 : r ≠ 14#5) (h15 : r ≠ 15#5) : s7.reg r = s0.reg r := by
      change (cpuPut (cpuAdvance s6 2) (cregReg (.Cregidx 6#3)) _).reg r = _
      rw [show cregReg (.Cregidx 6#3) = 14#5 from rfl, cpuPut_reg_ne _ h0 h14, cpuAdvance_reg,
        hs6_ne145 r h0 h14 h15]
    -- Step 7 (loop): c.beqz a4, +6
    obtain ⟨m8, hs8, hb8, hag8⟩ :=
      step_c_beqz a.preset m7 s7 e.base (loopOff a.preset + 24) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide)
        0xc319#16 (lh_24 a.preset) (by decide) 3#8 6#3
        (dec_iL7 m7 hb7.bare) hb7 hag7 (hs7_mem ▸ hpl0) him0 hs7_pc
    let s8 := cpuStep s7 iL7
    have hbit_iff : (s7.reg 14#5 = 0#64) ↔ bitAt m a.committeeBits idx = false := by
      rw [hs7_14, bitAt_eq_shift_and _ _ (Nat.mod_lt _ (by decide))]
      unfold bitAt
      simp [BitVec.getElem_eq_testBit_toNat, show (idx % 8 < 8) from Nat.mod_lt _ (by decide)]
    have hbeqz_imm : ((3#8 : BitVec 8) +++ 0#1).signExtend 64 = BitVec.ofNat 64 6 := by decide
    have hda0 : dataAccesses s0 iL0 = [] := rfl
    have hda1 : dataAccesses s1 iL1 = [] := rfl
    have hda2 : dataAccesses s2 iL2 = [] := rfl
    have hda3 : dataAccesses s3 iL3 = [{ write := false, address := addr (a.committeeBits + idx / 8), bytes := 1 }] := by
      simp [dataAccesses, hs3_14]
    have hda4 : dataAccesses s4 iL4 = [] := rfl
    have hda5 : dataAccesses s5 iL5 = [] := rfl
    have hda6 : dataAccesses s6 iL6 = [] := rfl
    have hda7 : dataAccesses s7 iL7 = [] := rfl
    have hstep_tail : ∀ (ma : SailMachine) (sa : CPU) (acc' : List Nat) (bodyEvs : List Event),
        (∀ mf f restEvs, SailWalk e.canRead ma sa mf f restEvs → SailWalk e.canRead m0 s0 mf f (bodyEvs ++ restEvs)) →
        ScalarBoard ma →
        StateAgrees e.canRead ma sa →
        CodePlaced a.preset e.base sa.mem →
        sa.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 30) →
        sa.mem = writeList (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 24) acc' →
        sa.reg 1#5 = e.cpu.reg 1#5 →
        sa.reg 5#5 = BitVec.ofNat 64 (maxCommitteesPerSlot a.preset) →
        sa.reg 10#5 = addr a.committeeBits →
        sa.reg 11#5 = addr a.out →
        sa.reg 12#5 = addr (a.out + 24 + 8 * acc'.length) →
        sa.reg 13#5 = BitVec.ofNat 64 idx →
        (∀ r ∈ lp64dPreservedRegs, sa.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
        (∀ ev ∈ bodyEvs, ev.sp = e.cpu.reg 2#5) →
        acc'.length ≤ idx + 1 →
        acc' = acc ++ (if bitAt m a.committeeBits idx then [idx] else []) →
        Contract.dataBytes e false bodyEvs = [addr (a.committeeBits + idx / 8)].filter (pubFilter e) →
        Contract.dataBytes e true bodyEvs =
          (if bitAt m a.committeeBits idx then
            ((List.range 8).map fun j => addr (a.out + 24 + 8 * acc.length) + BitVec.ofNat 64 j)
          else []).filter (pubFilter e) →
        Contract.calls e bodyEvs = [] →
        bodyEvs.length = 8 + (if bitAt m a.committeeBits idx then 2 else 0) →
        ∃ mf sf loopEvs,
          (∀ mff ff restEvs, SailWalk e.canRead mf sf mff ff restEvs → SailWalk e.canRead m0 s0 mff ff (loopEvs ++ restEvs)) ∧
          ScalarBoard mf ∧
          StateAgrees e.canRead mf sf ∧
          CodePlaced a.preset e.base sf.mem ∧
          sf.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
          sf.mem = writeList (store64Mem m (addr (a.out + 8)) 24#64)
            (a.out + 24) (acc ++ collectIndices m a.committeeBits idx (rem + 1)) ∧
          sf.reg 1#5 = e.cpu.reg 1#5 ∧
          sf.reg 11#5 = addr a.out ∧
          sf.reg 12#5 = addr (a.out + 24 + 8 * (acc ++ collectIndices m a.committeeBits idx (rem + 1)).length) ∧
          (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
          (∀ ev ∈ loopEvs, ev.sp = e.cpu.reg 2#5) ∧
          Contract.dataBytes e false loopEvs = (loopReads a (rem + 1) idx).filter (pubFilter e) ∧
          Contract.dataBytes e true loopEvs = (loopWrites m a (rem + 1) idx acc.length).filter (pubFilter e) ∧
          Contract.calls e loopEvs = [] ∧
          loopEvs.length = 1 + 10 * (rem + 1) + 2 * (collectIndices m a.committeeBits idx (rem + 1)).length := by
      intro ma sa acc' bodyEvs hwalk_b hba haga hpla hpca hmema hra1 hra5 hra10 hra11 hra12 hra13 hpresa hspa hacc'le hacc'eq hbrdb hbwrb hbcl hblen
      -- Step +30: c.addi a3, 1
      obtain ⟨mb, hsb, hbb, hagb⟩ :=
        step_c_addi a.preset ma sa e.base (loopOff a.preset + 30) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide)
          0x0685#16 (lh_30 a.preset) (by decide) 1#6 13#5 (dec_iL10 ma hba.bare)
          hba haga hpla him0 hpca
      let sb := cpuStep sa iL10
      have hsb_pc : sb.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 32) := by
        dsimp only [sb, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hpca, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsb_mem : sb.mem = sa.mem := by
        dsimp only [sb, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
      have hsb_13 : sb.reg 13#5 = BitVec.ofNat 64 (idx + 1) := by
        change (cpuPut (cpuAdvance sa 2) 13#5 (sa.reg 13#5 + (1#6 : BitVec 6).signExtend 64)).reg 13#5 = _
        rw [cpuPut_reg_eq _ (by decide), hra13, show (1#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add]
      have hsb_ne13 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 13#5) : sb.reg r = sa.reg r := by
        change (cpuPut (cpuAdvance sa 2) 13#5 _).reg r = _
        rw [cpuPut_reg_ne _ h0 hne, cpuAdvance_reg]
      -- Step +32: c.j -32
      obtain ⟨mc, hsc, hbc, hagc⟩ :=
        step_c_j a.preset mb sb e.base (loopOff a.preset + 32) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide)
          0xb7c5#16 (lh_32 a.preset) (by decide) 0x7f0#11 (dec_iL11 mb hbb.bare)
          hbb hagb (hsb_mem ▸ hpla) him0 hsb_pc
      let sc := cpuStep sb iL11
      have hsc_pc : sc.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
        dsimp only [sc, cpuStep, iL11]
        rw [hsb_pc, BitVec.add_assoc]
        have hstep_off : BitVec.ofNat 64 (loopOff a.preset + 32) +
            ((0x7f0#11 : BitVec 11) +++ 0#1).signExtend 64 = BitVec.ofNat 64 (loopOff a.preset) := by
          cases a.preset <;> decide
        rw [hstep_off]
      have hsc_mem : sc.mem = sa.mem := by
        dsimp only [sc, cpuStep, instBytes, iL11]; exact hsb_mem
      have hsc_reg (r : Reg) : sc.reg r = sb.reg r := by
        dsimp only [sc, cpuStep, instBytes, iL11]; simp only [CPU.reg]
      have hsc_pres : ∀ r ∈ lp64dPreservedRegs, sc.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; obtain ⟨h0, _, _, _, _, h13, _, _⟩ := lp64d_preserved_ne hr
        rw [hsc_reg, hsb_ne13 _ h0 h13]; exact hpresa r hr
      obtain ⟨mf, sf, tailLoopEvs, hwalk_t, hbf, hagf, hplf, hpcf, hmemf, hrf1, hrf11, hrf12, hpresf, hspf, hrdf, hwrf, hclf, hlenf⟩ :=
        eval_loop e m a hEnt hImg hAdm rem (idx + 1) mc sc acc' (by omega) hacc'le hbc hagc
          (by rw [hsc_mem]; exact hpla) hsc_pc (by rw [hsc_mem]; exact hmema)
          (by rw [hsc_reg, hsb_ne13 _ (by decide) (by decide), hra1])
          (by rw [hsc_reg, hsb_ne13 _ (by decide) (by decide), hra5])
          (by rw [hsc_reg, hsb_ne13 _ (by decide) (by decide), hra10])
          (by rw [hsc_reg, hsb_ne13 _ (by decide) (by decide), hra11])
          (by rw [hsc_reg, hsb_ne13 _ (by decide) (by decide), hra12])
          (by rw [hsc_reg, hsb_13]) hsc_pres
      let stepEvs : List Event := [
        { pc := sa.pc, sp := sa.reg 2#5, accesses := [], target := none },
        { pc := sb.pc, sp := sb.reg 2#5, accesses := [], target := none }
      ]
      refine ⟨mf, sf, bodyEvs ++ stepEvs ++ tailLoopEvs, ?_, hbf, hagf, hplf, hpcf, ?_, hrf1, hrf11, ?_, hpresf, ?_, ?_, ?_, ?_, ?_⟩
      · intro mff ff restEvs hrest
        rw [List.append_assoc, List.append_assoc]
        apply hwalk_b
        exact .step rfl hsb rfl hagb (.step rfl hsc rfl hagc (hwalk_t mff ff restEvs hrest))
      · rw [collectIndices_step_one, ← List.append_assoc, ← hacc'eq, hmemf]
      · rw [collectIndices_step_one, ← List.append_assoc, ← hacc'eq, hrf12]
      · intro ev hev
        simp only [List.mem_append, stepEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (hb | (rfl | rfl)) | ht
        · exact hspa ev hb
        · exact hpresa 2 (by decide)
        · obtain ⟨h0, _, _, _, _, h13, _, _⟩ := lp64d_preserved_ne (show 2 ∈ lp64dPreservedRegs by decide)
          rw [hsb_ne13 _ h0 h13]; exact hpresa 2 (by decide)
        · exact hspf ev ht
      · rw [dataBytes_append, dataBytes_append, hbrdb,
          show Contract.dataBytes e false stepEvs = [] from by simp [stepEvs, dataBytes_eq_filter],
          List.append_nil, hrdf, loopReads, List.filter_cons]
        split <;> simp_all
      · rw [dataBytes_append, dataBytes_append, hbwrb,
          show Contract.dataBytes e true stepEvs = [] from by simp [stepEvs, dataBytes_eq_filter],
          List.append_nil, hwrf, loopWrites, hacc'eq]
        cases bitAt m a.committeeBits idx <;> simp [List.filter_append]
      · rw [calls_append, calls_append, hbcl, hclf]; simp [stepEvs, Contract.calls]
      · rw [collectIndices_step_one, List.length_append, List.length_append, hblen, hlenf]
        have hstepLen : stepEvs.length = 2 := rfl
        rw [hstepLen]
        cases bitAt m a.committeeBits idx <;> simp <;> omega
    -- Split on whether bitAt m a.committeeBits idx is false (skip) or true (store + increment a2)
    by_cases hbit : bitAt m a.committeeBits idx = false
    · have hcond : s7.reg 14#5 = 0#64 := hbit_iff.mpr hbit
      have hs8_def : s8 = { s7 with pc := s7.pc + ((3#8 : BitVec 8) +++ 0#1).signExtend 64 } := by
        dsimp only [s8, cpuStep]; rw [show cregReg (.Cregidx 6#3) = 14#5 from rfl]; simp only [hcond, ↓reduceIte]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 30) := by
        rw [hs8_def]; dsimp only
        rw [hs7_pc, hbeqz_imm, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs8_mem : s8.mem = s0.mem := by rw [hs8_def]; exact hs7_mem
      have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_def]; simp only [CPU.reg]
      let bodyEvs : List Event := [
        { pc := s0.pc, sp := s0.reg 2#5, accesses := dataAccesses s0 iL0, target := none },
        { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 iL1, target := none },
        { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 iL2, target := none },
        { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 iL3, target := none },
        { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 iL4, target := none },
        { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccesses s5 iL5, target := none },
        { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccesses s6 iL6, target := none },
        { pc := s7.pc, sp := s7.reg 2#5, accesses := dataAccesses s7 iL7, target := none }
      ]
      apply hstep_tail m8 s8 acc bodyEvs
      · intro mf f restEvs hrest
        exact .step rfl hs1 rfl hag1 (.step rfl hs2 rfl hag2 (.step rfl hs3 rfl hag3
          (.step rfl hs4 rfl hag4 (.step rfl hs5 rfl hag5 (.step rfl hs6 rfl hag6
            (.step rfl hs7 rfl hag7 (.step rfl hs8 rfl hag8 hrest)))))))
      · exact hb8
      · exact hag8
      · exact hs8_mem ▸ hpl0
      · exact hs8_pc
      · exact hs8_mem ▸ hmem0
      · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide), hr1]
      · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide), hr5]
      · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide), hr10]
      · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide), hr11]
      · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide), hr12]
      · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide), hr13]
      · intro r hr; obtain ⟨h0, _, _, _, _, _, h14, h15⟩ := lp64d_preserved_ne hr
        rw [hs8_reg, hs7_ne145 _ h0 h14 h15, hpres r hr]
      · intro ev hev
        simp only [bodyEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpres 2 (by decide)
        · rw [hs1_reg]; exact hpres 2 (by decide)
        · rw [hs2_ne14 _ (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs3_ne14 _ (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs4_ne14 _ (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs5_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs6_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs7_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
      · omega
      · simp [hbit]
      · simp [bodyEvs, dataBytes_eq_filter, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, addrList1_eq]
      · simp [bodyEvs, dataBytes_eq_filter, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hbit]
      · simp [bodyEvs, Contract.calls]
      · simp [bodyEvs, hbit]
    · have hbit_t : bitAt m a.committeeBits idx = true := by cases hb : bitAt m a.committeeBits idx <;> simp_all
      have hcond : s7.reg 14#5 ≠ 0#64 := fun h => by
        have := hbit_iff.mp h; rw [hbit_t] at this; cases this
      have hs8_def : s8 = cpuAdvance s7 2 := by
        dsimp only [s8, cpuStep, instBytes]; rw [show cregReg (.Cregidx 6#3) = 14#5 from rfl]; simp only [hcond, ↓reduceIte]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 26) := by
        rw [hs8_def, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs8_mem : s8.mem = s0.mem := by rw [hs8_def, cpuAdvance_mem]; exact hs7_mem
      have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_def, cpuAdvance_reg]
      -- Step +26: c.sd a3, 0(a2)
      have hacc_lt : acc.length < maxCommitteesPerSlot a.preset := by omega
      have hfit_slot : Fits (a.out + 24 + 8 * acc.length) 8 := by unfold Fits; omega
      have hal_slot : (a.out + 24 + 8 * acc.length) % 8 = 0 := by omega
      have hspan_slot : ∀ j < 8, e.canRead (addr (a.out + 24 + 8 * acc.length) + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => (hAdm.writePerm _ (by
          change Within a.out (outMinBytes a.preset) _
          rw [hout_eq]
          simpa only [Nat.add_assoc] using addr_within_sub (by omega) (off := 24 + 8 * acc.length) (by omega) hj)).1
      have hwin_slot : RAMWindow (addr (a.out + 24 + 8 * acc.length)) 8 :=
        ramWindow_8_of_pointwise hram0 (a.out + 24 + 8 * acc.length) hfit_slot hspan_slot
      have htarg_l8 : s8.reg (cregReg (.Cregidx 4#3)) + ((0#5 : BitVec 5).setWidth 64 <<< 3) =
          addr (a.out + 24 + 8 * acc.length) := by
        rw [show cregReg (.Cregidx 4#3) = 12#5 from rfl, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr12,
          show ((0#5 : BitVec 5).setWidth 64 <<< 3) = 0#64 from rfl, BitVec.add_zero]
      have hal_l8 : (s8.reg (cregReg (.Cregidx 4#3)) + ((0#5 : BitVec 5).setWidth 64 <<< 3)).toNat % 8 = 0 := by
        rw [htarg_l8]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hfit_slot; omega : a.out + 24 + 8 * acc.length < 2 ^ 64), hal_slot]
      obtain ⟨m9, hs9, hb9, hag9⟩ :=
        step_c_sd a.preset m8 s8 e.base (loopOff a.preset + 26) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide)
          0xe214#16 (lh_26 a.preset) (by decide) 0#5 4#3 5#3 (dec_iL8 m8 hb8.bare)
          hb8 hag8 (hs8_mem ▸ hpl0) him0 hs8_pc (htarg_l8 ▸ hwin_slot) hal_l8
      let s9 := cpuStep s8 iL8
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 28) := by
        dsimp only [s9, cpuStep, instBytes, iL8]; rw [cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_mem : s9.mem = writeList (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 24) (acc ++ [idx]) := by
        change store64Mem s8.mem (s8.reg (cregReg (.Cregidx 4#3)) + ((0#5 : BitVec 5).setWidth 64 <<< 3))
          (s8.reg (cregReg (.Cregidx 5#3))) = _
        rw [htarg_l8, show cregReg (.Cregidx 5#3) = 13#5 from rfl, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr13, hs8_mem, hmem0, writeList_append_one]
      have hs9_pl : CodePlaced a.preset e.base s9.mem := by
        change CodePlaced a.preset e.base (store64Mem s8.mem _ _)
        rw [htarg_l8]
        refine codePlaced_store64 (hs8_mem ▸ hpl0) (a.out + 24 + 8 * acc.length) _ (fun q hq hwi => ?_) hfit_slot
        have hw : spec.writable m a q := by
          change Within a.out (outMinBytes a.preset) q
          rw [hout_eq]; unfold Within at hwi ⊢; omega
        exact hAdm.dataApart q hw (by
          change Within e.base.toNat (fetchTextBytes a.preset) q at hq
          change Within e.base.toNat e.textBytes q
          rw [hImg.1]; exact hq)
      have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by
        simp only [s9, cpuStep, instBytes, CPU.reg, cpuAdvance]
      -- Step +28: c.addi a2, 8
      obtain ⟨m10, hs10, hb10, hag10⟩ :=
        step_c_addi a.preset m9 s9 e.base (loopOff a.preset + 28) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide)
          0x0621#16 (lh_28 a.preset) (by decide) 8#6 12#5 (dec_iL9 m9 hb9.bare)
          hb9 hag9 hs9_pl him0 hs9_pc
      let s10 := cpuStep s9 iL9
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 30) := by
        dsimp only [s10, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs10_mem : s10.mem = s9.mem := by
        dsimp only [s10, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
      have hs10_12 : s10.reg 12#5 = addr (a.out + 24 + 8 * (acc ++ [idx]).length) := by
        change (cpuPut (cpuAdvance s9 2) 12#5 (s9.reg 12#5 + (8#6 : BitVec 6).signExtend 64)).reg 12#5 = _
        rw [cpuPut_reg_eq _ (by decide), hs9_reg, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr12,
          show (8#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 8 from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          List.length_append, List.length_cons, List.length_nil]
        rw [Nat.mod_add_mod, show a.out + 24 + 8 * acc.length + 8 = a.out + 24 + 8 * (acc.length + 1) by omega]
      have hs10_ne12 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 12#5) : s10.reg r = s9.reg r := by
        change (cpuPut (cpuAdvance s9 2) 12#5 _).reg r = _
        rw [cpuPut_reg_ne _ h0 hne, cpuAdvance_reg]
      have hda8 : dataAccesses s8 iL8 = [{ write := true, address := addr (a.out + 24 + 8 * acc.length), bytes := 8 }] := by
        dsimp only [dataAccesses, iL8]; rw [htarg_l8]
      have hda9 : dataAccesses s9 iL9 = [] := rfl
      let bodyEvs : List Event := [
        { pc := s0.pc, sp := s0.reg 2#5, accesses := dataAccesses s0 iL0, target := none },
        { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 iL1, target := none },
        { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 iL2, target := none },
        { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 iL3, target := none },
        { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 iL4, target := none },
        { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccesses s5 iL5, target := none },
        { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccesses s6 iL6, target := none },
        { pc := s7.pc, sp := s7.reg 2#5, accesses := dataAccesses s7 iL7, target := none },
        { pc := s8.pc, sp := s8.reg 2#5, accesses := dataAccesses s8 iL8, target := none },
        { pc := s9.pc, sp := s9.reg 2#5, accesses := dataAccesses s9 iL9, target := none }
      ]
      apply hstep_tail m10 s10 (acc ++ [idx]) bodyEvs
      · intro mf f restEvs hrest
        exact .step rfl hs1 rfl hag1 (.step rfl hs2 rfl hag2 (.step rfl hs3 rfl hag3
          (.step rfl hs4 rfl hag4 (.step rfl hs5 rfl hag5 (.step rfl hs6 rfl hag6
            (.step rfl hs7 rfl hag7 (.step rfl hs8 rfl hag8 (.step rfl hs9 rfl hag9
              (.step rfl hs10 rfl hag10 hrest)))))))))
      · exact hb10
      · exact hag10
      · rw [hs10_mem]; exact hs9_pl
      · exact hs10_pc
      · rw [hs10_mem]; exact hs9_mem
      · rw [hs10_ne12 _ (by decide) (by decide), hs9_reg, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr1]
      · rw [hs10_ne12 _ (by decide) (by decide), hs9_reg, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr5]
      · rw [hs10_ne12 _ (by decide) (by decide), hs9_reg, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr10]
      · rw [hs10_ne12 _ (by decide) (by decide), hs9_reg, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr11]
      · exact hs10_12
      · rw [hs10_ne12 _ (by decide) (by decide), hs9_reg, hs8_reg,
          hs7_ne145 _ (by decide) (by decide) (by decide), hr13]
      · intro r hr; obtain ⟨h0, _, _, _, h12, _, h14, h15⟩ := lp64d_preserved_ne hr
        rw [hs10_ne12 _ h0 h12, hs9_reg, hs8_reg, hs7_ne145 _ h0 h14 h15, hpres r hr]
      · intro ev hev
        simp only [bodyEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpres 2 (by decide)
        · rw [hs1_reg]; exact hpres 2 (by decide)
        · rw [hs2_ne14 _ (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs3_ne14 _ (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs4_ne14 _ (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs5_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs6_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs7_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
        · rw [hs9_reg, hs8_reg, hs7_ne145 _ (by decide) (by decide) (by decide)]; exact hpres 2 (by decide)
      · simp; omega
      · simp [hbit_t]
      · simp [bodyEvs, dataBytes_eq_filter, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, addrList1_eq]
      · simp [bodyEvs, dataBytes_eq_filter, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hbit_t, addrList8_eq]
      · simp [bodyEvs, Contract.calls]
      · simp [bodyEvs, hbit_t]

/-! ## Epilogue & Full-Function Execution -/

set_option maxHeartbeats 800000 in
private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU) (cols : List Nat)
    (hcols : cols = collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset))
    (hb0 : ScalarBoard m0) (hag0 : StateAgrees e.canRead m0 s0)
    (hpl0 : CodePlaced a.preset e.base s0.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (_hmem0 : s0.mem = writeList (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 24) cols)
    (hr1 : s0.reg 1#5 = e.cpu.reg 1#5)
    (hr11 : s0.reg 11#5 = addr a.out)
    (hr12 : s0.reg 12#5 = addr (a.out + 24 + 8 * cols.length))
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf tailEvs,
      SailWalk e.canRead m0 s0 mf sf tailEvs ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = 0#64 ∧
      sf.mem = store64Mem s0.mem (addr (a.out + 16)) (BitVec.ofNat 64 cols.length) ∧
      (∀ ev ∈ tailEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false tailEvs = [] ∧
      Contract.dataBytes e true tailEvs =
        ((List.range 8).map fun j => addr (a.out + 16) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      Contract.calls e tailEvs = [] ∧
      tailEvs.length = 6 := by
  have hbd : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 :=
    hImg.2.2.2.1 ▸ hAdm.board
  have hram0 := hbd.2
  have him0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImg.2.2.2.2.2.1 ▸ hAdm.imageRead
  have hout_eq := outMinBytes_eq_calc a.preset
  have hmax_pos : 0 < maxCommitteesPerSlot a.preset := by cases a.preset <;> decide
  have hal_out : a.out % 8 = 0 := hEnt.1
  have hfit_out : Fits a.out (outMinBytes a.preset) := hEnt.2.2.1
  have hfit_out' : a.out + (24 + 8 * maxCommitteesPerSlot a.preset) ≤ 2 ^ 64 := by
    have hf : a.out + outMinBytes a.preset ≤ 2 ^ 64 := hfit_out
    rw [hout_eq] at hf; exact hf
  have hfit_out16 : Fits (a.out + 16) 8 := by unfold Fits; omega
  have hal_out16 : (a.out + 16) % 8 = 0 := by omega
  have hspan_out16 : ∀ j < 8, e.canRead (addr (a.out + 16) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hAdm.writePerm _ (by
      change Within a.out (outMinBytes a.preset) _
      rw [hout_eq]
      exact addr_within_sub (by omega) (off := 16) (by omega) hj)).1
  have hwin_out16 : RAMWindow (addr (a.out + 16)) 8 :=
    ramWindow_8_of_pointwise hram0 (a.out + 16) hfit_out16 hspan_out16
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset := by
    rw [hcols]; exact collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  -- Step 0 (epilogue): addi a3, a1, 24
  obtain ⟨m1, hs1, hb1, hag1⟩ :=
    step_i_itype a.preset m0 s0 e.base (tailOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide)
      0x01858693#32 (tw_00 a.preset) (by decide) 0x018#12 11#5 13#5 .ADDI (Or.inl rfl)
      (dec_iT0 m0 hb0.bare) hb0 hag0 hpl0 him0 hpc0
  let s1 := cpuStep s0 iT0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    dsimp only [s1, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = s0.mem := by
    dsimp only [s1, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s0 4) 13#5 _).reg 1#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hr1]
  have hs1_11 : s1.reg 11#5 = addr a.out := by
    change (cpuPut (cpuAdvance s0 4) 13#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hr11]
  have hs1_12 : s1.reg 12#5 = addr (a.out + 24 + 8 * cols.length) := by
    change (cpuPut (cpuAdvance s0 4) 13#5 _).reg 12#5 = _
    rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hr12]
  have hs1_13 : s1.reg 13#5 = addr (a.out + 24) := by
    change (cpuPut (cpuAdvance s0 4) 13#5 (s0.reg 11#5 + (0x018#12 : BitVec 12).signExtend 64)).reg 13#5 = _
    rw [cpuPut_reg_eq _ (by decide), hr11, show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl,
      addr_add_nat a.out 24 (by omega)]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, h13, _, _⟩ := lp64d_preserved_ne hr
    change (cpuPut (cpuAdvance s0 4) 13#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_ne _ h0 h13, cpuAdvance_reg, hpres r hr]
  -- Step 1 (epilogue): c.sub a2, a3
  obtain ⟨m2, hs2, hb2, hag2⟩ :=
    step_c_sub a.preset m1 s1 e.base (tailOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide)
      0x8e15#16 (th_04 a.preset) (by decide) 4#3 5#3 (dec_iT1 m1 hb1.bare)
      hb1 hag1 (hs1_mem ▸ hpl0) him0 hs1_pc
  let s2 := cpuStep s1 iT1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 6) := by
    dsimp only [s2, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s0.mem := by
    dsimp only [s2, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_12 : s2.reg 12#5 = BitVec.ofNat 64 (8 * cols.length) := by
    change (cpuPut (cpuAdvance s1 2) (cregReg (.Cregidx 4#3))
      (s1.reg (cregReg (.Cregidx 4#3)) - s1.reg (cregReg (.Cregidx 5#3)))).reg 12#5 = _
    rw [show cregReg (.Cregidx 4#3) = 12#5 from rfl, show cregReg (.Cregidx 5#3) = 13#5 from rfl,
      cpuPut_reg_eq _ (by decide), hs1_12, hs1_13]
    simp only [addr, Lantern.Reference.addr]
    rw [show a.out + 24 + 8 * cols.length = (a.out + 24) + 8 * cols.length by omega,
      BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hs2_ne12 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 12#5) : s2.reg r = s1.reg r := by
    change (cpuPut (cpuAdvance s1 2) (cregReg (.Cregidx 4#3)) _).reg r = _
    rw [show cregReg (.Cregidx 4#3) = 12#5 from rfl, cpuPut_reg_ne _ h0 hne, cpuAdvance_reg]
  -- Step 2 (epilogue): c.srli a2, 3
  obtain ⟨m3, hs3, hb3, hag3⟩ :=
    step_c_srli a.preset m2 s2 e.base (tailOff a.preset + 6) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide)
      0x820d#16 (th_06 a.preset) (by decide) 3#6 4#3 (dec_iT2 m2 hb2.bare)
      hb2 hag2 (hs2_mem ▸ hpl0) him0 hs2_pc
  let s3 := cpuStep s2 iT2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    dsimp only [s3, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s0.mem := by
    dsimp only [s3, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_12 : s3.reg 12#5 = BitVec.ofNat 64 cols.length := by
    change (cpuPut (cpuAdvance s2 2) (cregReg (.Cregidx 4#3))
      (s2.reg (cregReg (.Cregidx 4#3)) >>> (3#6 : BitVec 6).toNat)).reg 12#5 = _
    rw [show cregReg (.Cregidx 4#3) = 12#5 from rfl, cpuPut_reg_eq _ (by decide), hs2_12]
    apply BitVec.eq_of_toNat_eq
    have h8c : 8 * cols.length < 2 ^ 64 := by
      have := maxCommitteesPerSlot_le_64 a.preset; omega
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt h8c, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hs3_ne12 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 12#5) : s3.reg r = s1.reg r := by
    change (cpuPut (cpuAdvance s2 2) (cregReg (.Cregidx 4#3)) _).reg r = _
    rw [show cregReg (.Cregidx 4#3) = 12#5 from rfl, cpuPut_reg_ne _ h0 hne, cpuAdvance_reg,
      hs2_ne12 r h0 hne]
  -- Step 3 (epilogue): c.sd a2, 16(a1)
  have htarg_t3 : s3.reg (cregReg (.Cregidx 3#3)) + ((2#5 : BitVec 5).setWidth 64 <<< 3) = addr (a.out + 16) := by
    rw [show cregReg (.Cregidx 3#3) = 11#5 from rfl, hs3_ne12 _ (by decide) (by decide), hs1_11,
      show ((2#5 : BitVec 5).setWidth 64 <<< 3) = BitVec.ofNat 64 16 from by decide,
      addr_add_nat a.out 16 (by omega)]
  have hal_t3 : (s3.reg (cregReg (.Cregidx 3#3)) + ((2#5 : BitVec 5).setWidth 64 <<< 3)).toNat % 8 = 0 := by
    rw [htarg_t3]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out + 16 < 2 ^ 64), hal_out16]
  obtain ⟨m4, hs4, hb4, hag4⟩ :=
    step_c_sd a.preset m3 s3 e.base (tailOff a.preset + 8) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide)
      0xe990#16 (th_08 a.preset) (by decide) 2#5 3#3 4#3 (dec_iT3 m3 hb3.bare)
      hb3 hag3 (hs3_mem ▸ hpl0) him0 hs3_pc (htarg_t3 ▸ hwin_out16) hal_t3
  let s4 := cpuStep s3 iT3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 10) := by
    dsimp only [s4, cpuStep, instBytes, iT3]; rw [cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = store64Mem s0.mem (addr (a.out + 16)) (BitVec.ofNat 64 cols.length) := by
    change store64Mem s3.mem (s3.reg (cregReg (.Cregidx 3#3)) + ((2#5 : BitVec 5).setWidth 64 <<< 3))
      (s3.reg (cregReg (.Cregidx 4#3))) = _
    rw [htarg_t3, show cregReg (.Cregidx 4#3) = 12#5 from rfl, hs3_12, hs3_mem]
  have hs4_pl : CodePlaced a.preset e.base s4.mem := by
    rw [hs4_mem]
    refine codePlaced_store64 hpl0 (a.out + 16) (BitVec.ofNat 64 cols.length) (fun q hq hwi => ?_) hfit_out16
    have hw : spec.writable m a q := by
      change Within a.out (outMinBytes a.preset) q
      rw [hout_eq]; unfold Within at hwi ⊢; omega
    exact hAdm.dataApart q hw (by
      change Within e.base.toNat (fetchTextBytes a.preset) q at hq
      change Within e.base.toNat e.textBytes q
      rw [hImg.1]; exact hq)
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by
    simp only [s4, cpuStep, instBytes, CPU.reg, cpuAdvance]
  -- Step 4 (epilogue): c.li a0, 0
  obtain ⟨m5, hs5, hb5, hag5⟩ :=
    step_c_li a.preset m4 s4 e.base (tailOff a.preset + 10) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide)
      0x4501#16 (th_10 a.preset) (by decide) 0#6 10#5 (dec_iT4 m4 hb4.bare)
      hb4 hag4 hs4_pl him0 hs4_pc
  let s5 := cpuStep s4 iT4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
    dsimp only [s5, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = s4.mem := by
    dsimp only [s5, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
  have hs5_10 : s5.reg 10#5 = 0#64 := by
    change (cpuPut (cpuAdvance s4 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_eq _ (by decide)]; rfl
  have hs5_ne10 (r : Reg) (h0 : r ≠ 0#5) (hne : r ≠ 10#5) : s5.reg r = s4.reg r := by
    change (cpuPut (cpuAdvance s4 2) 10#5 _).reg r = _
    rw [cpuPut_reg_ne _ h0 hne, cpuAdvance_reg]
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_ne10 _ (by decide) (by decide), hs4_reg, hs3_ne12 _ (by decide) (by decide), hs1_1]
  -- Step 5 (epilogue): c.jr ra
  obtain ⟨m6, hs6, hb6, hag6⟩ :=
    step_c_jr_ra a.preset m5 s5 e.base (tailOff a.preset + 12) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide)
      0x8082#16 (th_12 a.preset) (by decide) (dec_iT5 m5 hb5.bare)
      hb5 hag5 (hs5_mem ▸ hs4_pl) him0 hs5_pc (hs5_1 ▸ hAdm.raEven)
  let s6 := cpuStep s5 iT5
  have hs6_pc : s6.pc = e.cpu.reg 1#5 := by
    dsimp only [s6, cpuStep, instBytes]
    change (s5.reg 1#5 &&& ~~~(1 : Addr)) = _
    rw [hs5_1]
    exact mask1_eq_of_even _ hAdm.raEven
  have hs6_mem : s6.mem = s4.mem := by
    dsimp only [s6, cpuStep, instBytes]; exact hs5_mem
  have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by
    dsimp only [s6, cpuStep, instBytes]; simp only [CPU.reg]
  have hda3 : dataAccesses s3 iT3 = [{ write := true, address := addr (a.out + 16), bytes := 8 }] := by
    dsimp only [dataAccesses, iT3]; rw [htarg_t3]
  let tailEvs : List Event := [
    { pc := s0.pc, sp := s0.reg 2#5, accesses := [], target := none },
    { pc := s1.pc, sp := s1.reg 2#5, accesses := [], target := none },
    { pc := s2.pc, sp := s2.reg 2#5, accesses := [], target := none },
    { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 iT3, target := none },
    { pc := s4.pc, sp := s4.reg 2#5, accesses := [], target := none },
    { pc := s5.pc, sp := s5.reg 2#5, accesses := [], target := none }
  ]
  refine ⟨m6, s6, tailEvs, ?_, hs6_pc, ?_, ?_, hs6_mem ▸ hs4_mem, ?_, ?_, ?_, rfl, rfl⟩
  · exact .step rfl hs1 rfl hag1 (.step rfl hs2 rfl hag2 (.step rfl hs3 rfl hag3
      (.step rfl hs4 rfl hag4 (.step rfl hs5 rfl hag5 (.last rfl hs6 rfl hag6)))))
  · intro r hr; obtain ⟨h0, _, _, h10, h12, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs6_reg, hs5_ne10 _ h0 h10, hs4_reg, hs3_ne12 _ h0 h12, hs1_pres r hr]
  · rw [hs6_reg, hs5_10]
  · intro ev hev
    simp only [tailEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpres 2 (by decide)
    · exact hs1_pres 2 (by decide)
    · rw [hs2_ne12 _ (by decide) (by decide)]; exact hs1_pres 2 (by decide)
    · rw [hs3_ne12 _ (by decide) (by decide)]; exact hs1_pres 2 (by decide)
    · rw [hs4_reg, hs3_ne12 _ (by decide) (by decide)]; exact hs1_pres 2 (by decide)
    · rw [hs5_ne10 _ (by decide) (by decide), hs4_reg, hs3_ne12 _ (by decide) (by decide)]; exact hs1_pres 2 (by decide)
  · simp [tailEvs, dataBytes_eq_filter, hda3]
  · simp [tailEvs, dataBytes_eq_filter, hda3, addrList8_eq]

private theorem stackUse_eq_zero_of_sp (e : Env) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) :
    Contract.stackUse e evs = 0 := by
  unfold Contract.stackUse
  suffices hzero : ∀ acc, acc = 0 →
      (evs.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max acc = 0 from hzero 0 rfl
  induction evs with
  | nil => intro acc ha; simp [ha]
  | cons ev rest ih =>
    intro acc ha
    have hev : ev.sp = e.cpu.reg 2#5 := h ev List.mem_cons_self
    have hdiff : (e.cpu.reg 2#5 - ev.sp).toNat = 0 := by rw [hev, BitVec.sub_self]; rfl
    simp only [List.map_cons, List.foldl_cons, hdiff, ha, Nat.max_zero]
    exact ih (fun ev' hev' => h ev' (List.mem_cons_of_mem ev hev')) 0 rfl

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs,
      SailWalk e.canRead e.sail e.cpu mf f evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e ⟨mf, f⟩ ∧
      (Contract.project e f evs).reads =
        (loopReads a (maxCommitteesPerSlot a.preset) 0).filter (pubFilter e) ∧
      (Contract.project e f evs).writes =
        (((List.range 8).map fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
          loopWrites m a (maxCommitteesPerSlot a.preset) 0 0 ++
          ((List.range 8).map fun j => addr (a.out + 16) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).effects = [] ∧
      (Contract.project e f evs).steps =
        12 + 10 * maxCommitteesPerSlot a.preset +
          2 * (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length := by
  obtain ⟨m1, s1, pfxEvs, hwalk1, hb1, hag1, hpl1, hpc1, hmem1, hr1, hr5, hr10, hr11, hr12, hr13, hpres1,
    hsp1, hrd1, hwr1, hcl1, hlen1⟩ := eval_prologue e m a hEnt hImg hAdm
  obtain ⟨m2, s2, loopEvs, hwalk2, hb2, hag2, hpl2, hpc2, hmem2, hr2_1, hr2_11, hr2_12, hpres2,
    hsp2, hrd2, hwr2, hcl2, hlen2⟩ :=
    eval_loop e m a hEnt hImg hAdm (maxCommitteesPerSlot a.preset) 0 m1 s1 [] (Nat.zero_add _) (Nat.zero_le _)
      hb1 hag1 hpl1 hpc1 (by simp [writeList, hmem1]) hr1 hr5 hr10 hr11 hr12 hr13 hpres1
  let cols := collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  simp only [List.nil_append] at hmem2 hr2_12
  obtain ⟨mf, f, tailEvs, hwalk3, hpc_ret, hpres_ret, hf10, hmem_ret,
    hsp3, hrd3, hwr3, hcl3, hlen3⟩ :=
    eval_epilogue e m a hEnt hImg hAdm m2 s2 cols rfl hb2 hag2 hpl2 hpc2 hmem2 hr2_1 hr2_11 hr2_12 hpres2
  let evs := pfxEvs ++ (loopEvs ++ tailEvs)
  have hWalk : SailWalk e.canRead e.sail e.cpu mf f evs :=
    hwalk1 mf f (loopEvs ++ tailEvs) (hwalk2 mf f tailEvs hwalk3)
  have hReadsEq : (Contract.project e f evs).reads =
      (loopReads a (maxCommitteesPerSlot a.preset) 0).filter (pubFilter e) := by
    change Contract.dataBytes e false (pfxEvs ++ (loopEvs ++ tailEvs)) = _
    rw [dataBytes_append, dataBytes_append, hrd1, hrd2, hrd3, List.nil_append, List.append_nil]
  have hWritesEq : (Contract.project e f evs).writes =
      (((List.range 8).map fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
        loopWrites m a (maxCommitteesPerSlot a.preset) 0 0 ++
        ((List.range 8).map fun j => addr (a.out + 16) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e true (pfxEvs ++ (loopEvs ++ tailEvs)) = _
    simp only [dataBytes_append, hwr1, hwr2, hwr3, List.length_nil, List.filter_append, List.append_assoc]
  have hCallsEq : (Contract.project e f evs).calls = [] := by
    change Contract.calls e (pfxEvs ++ (loopEvs ++ tailEvs)) = []
    rw [calls_append, calls_append, hcl1, hcl2, hcl3]; rfl
  have hStackEq : (Contract.project e f evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    rcases List.mem_append.mp hev with hp | hlt
    · exact hsp1 ev hp
    · rcases List.mem_append.mp hlt with hl | ht
      · exact hsp2 ev hl
      · exact hsp3 ev ht
  have hStepsEq : (Contract.project e f evs).steps =
      12 + 10 * maxCommitteesPerSlot a.preset + 2 * cols.length := by
    change evs.length = _
    dsimp only [evs]
    rw [List.length_append, List.length_append, hlen1, hlen2, hlen3]
    dsimp only [cols]
    omega
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset :=
    collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hfit_out : Fits a.out (outMinBytes a.preset) := hEnt.2.2.1
  have hout_eq := outMinBytes_eq_calc a.preset
  have hmax_pos : 0 < maxCommitteesPerSlot a.preset := by cases a.preset <;> decide
  have hfit_out' : a.out + (24 + 8 * maxCommitteesPerSlot a.preset) ≤ 2 ^ 64 := by
    have hf : a.out + outMinBytes a.preset ≤ 2 ^ 64 := hfit_out
    rw [hout_eq] at hf; exact hf
  have hfit_8 : Fits (a.out + 8) 8 := by unfold Fits; omega
  have hfit_16 : Fits (a.out + 16) 8 := by unfold Fits; omega
  have hfit_cols : Fits (a.out + 24) (8 * cols.length) := by unfold Fits; omega
  have hcols_lt64 : ∀ x ∈ cols, x < 2 ^ 64 := fun x hx => by
    have hbd := collectIndices_mem_bounds m a.committeeBits 0 (maxCommitteesPerSlot a.preset) x hx
    have hmax := maxCommitteesPerSlot_le_64 a.preset
    omega
  have hGuar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) := by
    refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := ?_
        noFailedEffects := fun _ => rfl
        calls := ?_
        stack := ?_
        steps := ?_
        effects := rfl }
    · -- result
      have hstatus : (Contract.project e f evs).status = 0 := by
        change (f.reg 10#5).toNat = 0; rw [hf10]; rfl
      have hout_sz : HoldsU64 f.mem a.out (u64At m a.out) := by
        refine ⟨u64At_lt m a.out, ?_⟩
        have hnw16 : ∀ k < 8, ¬Within (a.out + 16) 8 (addr (a.out + k)) := fun k hk hw => by
          unfold Within addr at hw; have hlt : a.out + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw; omega
        have hnw_c : ∀ k < 8, ¬Within (a.out + 24) (8 * cols.length) (addr (a.out + k)) := fun k hk hw => by
          unfold Within addr at hw; have hlt : a.out + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw; omega
        have hnw_8 : ∀ k < 8, ¬Within (a.out + 8) 8 (addr (a.out + k)) := fun k hk hw => by
          unfold Within addr at hw; have hlt : a.out + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw; omega
        have hag : ∀ k < 8, byteAt f.mem (a.out + k) = byteAt m (a.out + k) := fun k hk => by
          unfold byteAt
          rw [hmem_ret, store64Mem_outside _ (a.out + 16) _ hfit_16 _ (hnw16 k hk), hmem2,
            writeList_outside _ (a.out + 24) cols hfit_cols _ (hnw_c k hk),
            store64Mem_outside _ (a.out + 8) _ hfit_8 _ (hnw_8 k hk)]
        unfold u64At
        have b0 := hag 0 (by omega); simp only [Nat.add_zero] at b0
        have b1 := hag 1 (by omega); have b2 := hag 2 (by omega); have b3 := hag 3 (by omega)
        have b4 := hag 4 (by omega); have b5 := hag 5 (by omega); have b6 := hag 6 (by omega)
        have b7 := hag 7 (by omega)
        simp only [readLE, b0, b1, b2, b3, b4, b5, b6, b7]
      have hlistOff : listOffset f.mem a.out = 24 := by
        unfold listOffset
        have hnw16 : ∀ k < 8, ¬Within (a.out + 16) 8 (addr (a.out + 8 + k)) := fun k hk hw => by
          unfold Within addr at hw; have hlt : a.out + 8 + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw; omega
        have hnw_c : ∀ k < 8, ¬Within (a.out + 24) (8 * cols.length) (addr (a.out + 8 + k)) := fun k hk hw => by
          unfold Within addr at hw; have hlt : a.out + 8 + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw; omega
        have hag : ∀ k < 8, byteAt f.mem (a.out + 8 + k) = byteAt (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 8 + k) :=
          fun k hk => by
            unfold byteAt
            rw [hmem_ret, store64Mem_outside _ (a.out + 16) _ hfit_16 _ (hnw16 k hk), hmem2,
              writeList_outside _ (a.out + 24) cols hfit_cols _ (hnw_c k hk)]
        have hu : u64At f.mem (a.out + 8) = u64At (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 8) := by
          unfold u64At
          have b0 := hag 0 (by omega); simp only [Nat.add_zero] at b0
          have b1 := hag 1 (by omega); have b2 := hag 2 (by omega); have b3 := hag 3 (by omega)
          have b4 := hag 4 (by omega); have b5 := hag 5 (by omega); have b6 := hag 6 (by omega)
          have b7 := hag 7 (by omega)
          simp only [readLE, b0, b1, b2, b3, b4, b5, b6, b7]
        rw [hu, u64At_store64Mem m (a.out + 8) 24#64 hfit_8]; rfl
      have hlistCnt : listCount f.mem a.out = (ref a.preset m a.committeeBits).length := by
        unfold listCount
        have hmap := ref_toNat_eq_collectIndices a.preset m a.committeeBits
        have hlen_eq : (ref a.preset m a.committeeBits).length = cols.length := by
          rw [← List.length_map (f := UInt64.toNat), hmap]
        rw [hlen_eq, hmem_ret, u64At_store64Mem _ (a.out + 16) (BitVec.ofNat 64 cols.length) hfit_16,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := maxCommitteesPerSlot_le_64 a.preset; omega)]
      have hentries : ∀ i : Fin (ref a.preset m a.committeeBits).length,
          HoldsU64 f.mem (a.out + 24 + 8 * i.val) (ref a.preset m a.committeeBits)[i].toNat := by
        intro i
        have hmap := ref_toNat_eq_collectIndices a.preset m a.committeeBits
        have hlen_eq : (ref a.preset m a.committeeBits).length = cols.length := by
          rw [← List.length_map (f := UInt64.toNat), hmap]
        have hilt : i.val < cols.length := hlen_eq ▸ i.isLt
        have hget : (ref a.preset m a.committeeBits)[i].toNat = cols[i.val] := by
          have h1 := congrArg (fun l => l[i.val]?) hmap
          rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some] at h1
          dsimp only [cols] at hilt
          rw [List.getElem?_eq_getElem hilt] at h1
          exact Option.some.inj h1
        rw [hget]
        refine ⟨hcols_lt64 cols[i.val] (List.getElem_mem hilt), ?_⟩
        have hnw16 : ∀ k < 8, ¬Within (a.out + 16) 8 (addr (a.out + 24 + 8 * i.val + k)) := fun k hk hw => by
          unfold Within addr at hw
          have hlt : a.out + 24 + 8 * i.val + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw; omega
        have hag : ∀ k < 8, byteAt f.mem (a.out + 24 + 8 * i.val + k) =
            byteAt (writeList (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 24) cols)
              (a.out + 24 + 8 * i.val + k) := fun k hk => by
          unfold byteAt
          rw [hmem_ret, store64Mem_outside _ (a.out + 16) _ hfit_16 _ (hnw16 k hk), hmem2]
        have hu : u64At f.mem (a.out + 24 + 8 * i.val) =
            u64At (writeList (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 24) cols) (a.out + 24 + 8 * i.val) := by
          unfold u64At
          have b0 := hag 0 (by omega); simp only [Nat.add_zero] at b0
          have b1 := hag 1 (by omega); have b2 := hag 2 (by omega); have b3 := hag 3 (by omega)
          have b4 := hag 4 (by omega); have b5 := hag 5 (by omega); have b6 := hag 6 (by omega)
          have b7 := hag 7 (by omega)
          simp only [readLE, b0, b1, b2, b3, b4, b5, b6, b7]
        rw [hu, u64At_writeList _ (a.out + 24) cols hfit_cols hcols_lt64 i.val hilt]
      exact ⟨hstatus, hout_sz, hlistOff, hlistCnt, hentries⟩
    · -- writes
      intro p hp
      rw [hWritesEq] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨((⟨j, hj, rfl⟩ | hloop) | ⟨j, hj, rfl⟩), _⟩
      · left
        change Within a.out (outMinBytes a.preset) _; rw [hout_eq]
        exact addr_within_sub hfit_out' (off := 8) (by omega) hj
      · left
        suffices hsub : ∀ rem idx accLen p,
            p ∈ loopWrites m a rem idx accLen →
            accLen + (collectIndices m a.committeeBits idx rem).length ≤ maxCommitteesPerSlot a.preset →
            Within a.out (outMinBytes a.preset) p from
          hsub (maxCommitteesPerSlot a.preset) 0 0 p hloop (by simpa using hcols_le)
        intro rem
        induction rem with
        | zero => intro _ _ _ h; cases h
        | succ rem ih =>
          intro idx accLen p hp hbd
          unfold loopWrites at hp
          rw [collectIndices_step_one] at hbd
          by_cases hbt : bitAt m a.committeeBits idx = true
          · simp only [hbt, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp
            simp only [hbt, ↓reduceIte, List.length_cons, List.length_append, List.length_nil] at hbd
            rcases hp with ⟨j, hj, rfl⟩ | hp'
            · change Within a.out (outMinBytes a.preset) _; rw [hout_eq]
              simpa only [Nat.add_assoc] using addr_within_sub hfit_out' (off := 24 + 8 * accLen) (by omega) hj
            · exact ih (idx + 1) (accLen + 1) p hp' (by omega)
          · have hbf : bitAt m a.committeeBits idx = false := by cases h' : bitAt m a.committeeBits idx <;> simp_all
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp hbd
            exact ih (idx + 1) accLen p hp (by simpa using hbd)
      · left
        change Within a.out (outMinBytes a.preset) _; rw [hout_eq]
        exact addr_within_sub hfit_out' (off := 16) (by omega) hj
    · -- reads
      intro p hp
      rw [hReadsEq] at hp
      simp only [List.mem_filter] at hp
      rcases hp with ⟨hmem, _⟩
      suffices hsub : ∀ rem idx p,
          idx + rem = maxCommitteesPerSlot a.preset →
          p ∈ loopReads a rem idx →
          Within a.committeeBits (committeeBitsBytes a.preset) p from
        Or.inl (hsub (maxCommitteesPerSlot a.preset) 0 p (Nat.zero_add _) hmem)
      intro rem
      induction rem with
      | zero => intro _ _ _ h; cases h
      | succ rem ih =>
        intro idx p hsum hp
        simp only [loopReads, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · have hmul := maxCommitteesPerSlot_le_mul a.preset
          have hdiv : idx / 8 < committeeBitsBytes a.preset := Nat.div_lt_of_lt_mul (by omega)
          exact addr_add_within hEnt.2.1 hdiv
        · exact ih (idx + 1) p (by omega) hp'
    · -- unchanged
      intro p hnw _ _
      dsimp only [Contract.project]
      have hnw_16 : ¬Within (a.out + 16) 8 p := fun h =>
        hnw (by change Within a.out (outMinBytes a.preset) p; rw [hout_eq]; unfold Within at h ⊢; omega)
      have hnw_c : ¬Within (a.out + 24) (8 * cols.length) p := fun h =>
        hnw (by change Within a.out (outMinBytes a.preset) p; rw [hout_eq]; unfold Within at h ⊢; omega)
      have hnw_8 : ¬Within (a.out + 8) 8 p := fun h =>
        hnw (by change Within a.out (outMinBytes a.preset) p; rw [hout_eq]; unfold Within at h ⊢; omega)
      rw [hmem_ret, store64Mem_outside _ (a.out + 16) _ hfit_16 _ hnw_16, hmem2,
        writeList_outside _ (a.out + 24) cols hfit_cols _ hnw_c,
        store64Mem_outside _ (a.out + 8) _ hfit_8 _ hnw_8]
    · -- rollback
      intro hne
      exfalso
      apply hne
      change (f.reg 10#5).toNat = 0; rw [hf10]; rfl
    · -- calls
      intro c hc
      rw [hCallsEq] at hc
      cases hc
    · -- stack
      change (Contract.project e f evs).stack ≤ _
      rw [hStackEq]; exact Nat.zero_le _
    · -- steps
      change (Contract.project e f evs).steps ≤ stepBound m a
      rw [hStepsEq]
      dsimp only [stepBound, cols] at hcols_le ⊢
      omega
  refine ⟨mf, f, evs, hWalk, hGuar, ⟨hpc_ret, hpres_ret⟩, hReadsEq, hWritesEq, hCallsEq, rfl, hStepsEq⟩

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hImg, hAdm⟩
  obtain ⟨mf, f, evs, hExec, hGuar, hRet, _⟩ := eval_fn e m a hent hImg hAdm
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, ?_, rfl⟩⟩, ?_⟩
  · change e.execRun e.sail e.cpu mf f evs
    rw [hImg.2.2.2.2.2.2]
    exact hExec
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  change e.execRun e.sail e.cpu mf' f' evs' at hExec'
  rw [hImg.2.2.2.2.2.2] at hExec'
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hExec hExec'
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 _ ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub hsame hex1 hex2
  obtain ⟨mf1, f1', evs1', hEx1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hImg1 hAdm1
  have hent2 : spec.entry m₂ a := by
    refine ⟨hent1.1, hent1.2.1, hent1.2.2.1, hent1.2.2.2⟩
  obtain ⟨mf2, f2', evs2', hEx2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hImg2 hAdm2
  rcases hex1 with ⟨evs1, hEx1, rfl⟩
  rcases hex2 with ⟨evs2, hEx2, rfl⟩
  change e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 at hEx1
  change e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 at hEx2
  rw [hImg1.2.2.2.2.2.2] at hEx1
  rw [hImg2.2.2.2.2.2.2] at hEx2
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hEx1' hEx1
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hEx2' hEx2
  have hpf := pubFilter_eq hpub
  have hbits : ∀ i < maxCommitteesPerSlot a.preset,
      bitAt m₁ a.committeeBits i = bitAt m₂ a.committeeBits i := fun i hi => by
    have hmul := maxCommitteesPerSlot_le_mul a.preset
    have hdiv : i / 8 < committeeBitsBytes a.preset := Nat.div_lt_of_lt_mul (by omega)
    have hpub_cb : spec.readable m₁ a (addr (a.committeeBits + i / 8)) :=
      addr_add_within hent1.2.1 hdiv
    have hm := hsame _ hpub_cb id
    unfold bitAt
    rw [hm]
  have hlw : loopWrites m₁ a (maxCommitteesPerSlot a.preset) 0 0 =
      loopWrites m₂ a (maxCommitteesPerSlot a.preset) 0 0 := by
    suffices hgen : ∀ rem idx accLen,
        idx + rem ≤ maxCommitteesPerSlot a.preset →
        loopWrites m₁ a rem idx accLen = loopWrites m₂ a rem idx accLen from
      hgen (maxCommitteesPerSlot a.preset) 0 0 (by simp : 0 + maxCommitteesPerSlot a.preset ≤ maxCommitteesPerSlot a.preset)
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro idx accLen hle
      simp only [loopWrites, hbits idx (by omega), ih (idx + 1) (accLen + 1) (by omega),
        ih (idx + 1) accLen (by omega)]
  have hcol : collectIndices m₁ a.committeeBits 0 (maxCommitteesPerSlot a.preset) =
      collectIndices m₂ a.committeeBits 0 (maxCommitteesPerSlot a.preset) :=
    collectIndices_eq_of_bits_eq m₁ m₂ a.committeeBits (maxCommitteesPerSlot a.preset) hbits
      (maxCommitteesPerSlot a.preset) 0 (by simp : 0 + maxCommitteesPerSlot a.preset ≤ maxCommitteesPerSlot a.preset)
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrds1, hrds2, hpf]
  · rw [hwrs1, hwrs2, hpf, hlw]
  · rw [hstp1, hstp2, hcol]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80020000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103e) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010001) ||
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020038)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020038)
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c then
    rawByte .minimal (p.toNat - 0x80001000)
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (rawByte .minimal n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertCode {} 0x80001000 60) 0x8000103c 2)
    0x80010000 1) 0x80020000 56

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (rawByte .minimal (k - base)) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    rw [insertCode, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n = k
    · subst heq
      simp [show base ≤ base + n ∧ base + n < base + (n + 1) by omega]
    · have hne : (base + n == k) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [insertCode_get m base n k]
      by_cases hk : base ≤ k ∧ k < base + n
      · simp [hk, show base ≤ k ∧ k < base + (n + 1) by omega]
      · simp [hk, show ¬(base ≤ k ∧ k < base + (n + 1)) by omega]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    rw [insertZeros, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n = k
    · subst heq
      simp [show base ≤ base + n ∧ base + n < base + (n + 1) by omega]
    · have hne : (base + n == k) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [insertZeros_get m base n k]
      by_cases hk : base ≤ k ∧ k < base + n
      · simp [hk, show base ≤ k ∧ k < base + (n + 1) by omega]
      · simp [hk, show ¬(base ≤ k ∧ k < base + (n + 1)) by omega]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem[p.toNat]? = some (wRefMem p) := by
  dsimp only [wInitMem]
  rw [insertZeros_get, insertZeros_get, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hc | hb) | ho
  · by_cases h60 : p.toNat < 0x8000103c
    · have h1 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020038) := by omega
      have h2 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010001) := by omega
      have h3 : ¬(0x8000103c ≤ p.toNat ∧ p.toNat < 0x8000103e) := by omega
      have h4 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c := by omega
      simp [h1, h2, h3, h4, wRefMem]
    · have h1 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020038) := by omega
      have h2 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010001) := by omega
      have h3 : 0x8000103c ≤ p.toNat ∧ p.toNat < 0x8000103e := by omega
      have h4 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c) := by omega
      simp [h1, h2, h3, h4, wRefMem]
  · have h1 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020038) := by omega
    have h2 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010001 := by omega
    have h3 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c) := by omega
    simp [h1, h2, h3, wRefMem]
  · have h1 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020038 := by omega
    have h3 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c) := by omega
    simp [h1, h3, wRefMem]

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.committeeBits
  | 11#5 => addr wArgs.out
  | _    => 0#64

private def wCpu : CPU :=
  { pc := wBase, regs := wRegs, mem := wRefMem }

private def wSail : SailMachine :=
  scalarStateInit wCpu.pc wCpu.reg wInitMem

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCpu.pc wCpu.reg wInitMem

private theorem wSail_regs : RegistersAgree wSail wCpu :=
  scalarStateInit_regsAgree wCpu wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCpu
    base := wBase
    textBytes := 62
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
    placed := CodePlaced .minimal wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · simp only [Fits, Witness.wArgs]; rw [committeeBitsBytes_eq]; decide
    · simp only [Fits, Witness.wArgs]; rw [outMinBytes_eq]; decide
    · simp only [Apart, Witness.wArgs]; rw [committeeBitsBytes_eq, outMinBytes_eq]; decide
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨Witness.wSail_board, fun q hq => by
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow
          omega⟩
        view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = rawByte .minimal i
          have hhi : i < 60 := hi
          have hnat : (Witness.wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
            simp only [Witness.wBase, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 0x80001000 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
          dsimp only [Witness.wRefMem]
          rw [hnat]
          split
          · simp
          · omega⟩
        imageRead := fun q hq => by
          have hsz : fetchTextBytes .minimal = 62 := by decide
          rw [hsz] at hq
          simp only [Within, Witness.wBase,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hq
          simp [Witness.wCanRead]; omega
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | n + 2 => exfalso; revert hi; simp [argsList, Lantern.Reference.GetCommitteeIndices.argsList]
        argFit := fun x hx => by
          simp only [argsList, Lantern.Reference.GetCommitteeIndices.argsList, Witness.wArgs,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, Witness.wSp,
            CPU.reg, spec, Lantern.Reference.GetCommitteeIndices.spec, readable, writable,
            Within, Witness.wArgs, Contract.image, Witness.wBase] at hp ⊢
          rw [committeeBitsBytes_eq, outMinBytes_eq]
          have : (0x80008000#64 : Addr).toNat = 0x80008000 := by decide
          have : (0x80001000#64 : Addr).toNat = 0x80001000 := by decide
          omega
        dataApart := fun p hp => by
          simp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable, Within,
            Witness.wArgs, Contract.image, Witness.wEnv, Witness.wBase] at hp ⊢
          rw [outMinBytes_eq] at hp
          have : (0x80001000#64 : Addr).toNat = 0x80001000 := by decide
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, Witness.wSp,
            CPU.reg] at hp
          have : (0x80008000#64 : Addr).toNat = 0x80008000 := by decide
          omega
        readPerm := fun p hp => by
          simp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable, Within,
            Witness.wArgs, Witness.wEnv, Witness.wCanRead,
            Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
          rw [committeeBitsBytes_eq] at hp
          dsimp only at hp
          omega
        writePerm := fun p hp => by
          simp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable, Within,
            Witness.wArgs, Witness.wEnv, Witness.wCanRead, Witness.wCanWrite,
            Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
          rw [outMinBytes_eq] at hp
          dsimp only at hp
          exact ⟨by omega, by omega⟩ }

end Lantern.RISCV64.lantern_get_committee_indices
