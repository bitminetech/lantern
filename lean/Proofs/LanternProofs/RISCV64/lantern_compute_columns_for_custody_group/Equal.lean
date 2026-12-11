import LanternReference.ComputeColumnsForCustodyGroup
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_columns_for_custody_groupImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_compute_columns_for_custody_group` (`fulu..gloas` × `mainnet`/`minimal`, 0-call leaf)
over the pinned `LeanRV64D` Sail model (`stepScalar`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_columns_for_custody_group
open Lantern.Reference
open Lantern.Reference.ComputeColumnsForCustodyGroup
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeColumnsForCustodyGroup.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.ComputeColumnsForCustodyGroup.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  17 + 5 * (128 / custodyGroups m a)

/-! ### Image Model & Relocation Linking -/

def presetTextBytes : Nat := bytes0.size

/-- Fetch window: 2 extra bytes after text so 4-byte aligned fetch at trailing RVC instr stays in bounds. -/
def fetchTextBytes : Nat := presetTextBytes + 2

/-- Linked byte at `i`, resolving the 4 `R_RISCV_BRANCH` relocations in `relocations0`:
    - `0x08`: `bgeu t1, t0, +68` (`0x04537263` LE = `63 72 53 04`) -> `.local+0x4c`
    - `0x1a`: `bltu t3, t4, +56` (`0x03de6c63` LE = `63 6c de 03`) -> `.local+0x52`
    - `0x26`: `bltu t3, t2, +44` (`0x027e6663` LE = `63 66 7e 02`) -> `.local+0x52`
    - `0x36`: `beqz t2, +18`     (`0x00038963` LE = `63 89 03 00`) -> `.local+0x48`. -/
def rawByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if i = 0x09 then 0x72
    else if i = 0x0b then 0x04
    else if i = 0x1b then 0x6c
    else if i = 0x1d then 0x03
    else if i = 0x27 then 0x66
    else if i = 0x29 then 0x02
    else if i = 0x37 then 0x89
    else raw
  BitVec.ofNat 8 patched.toNat

private def rawHalf (off : Nat) : BitVec 16 :=
  (rawByte (off + 1)).append (rawByte off)

private def rawWord (off : Nat) : BitVec 32 :=
  (((rawByte (off + 3)).append (rawByte (off + 2))).append
    (rawByte (off + 1))).append (rawByte off)

private theorem relocs_check :
    relocations0 = [
      ⟨0x8, ".local+0x4c", "R_RISCV_BRANCH"⟩,
      ⟨0x1a, ".local+0x52", "R_RISCV_BRANCH"⟩,
      ⟨0x26, ".local+0x52", "R_RISCV_BRANCH"⟩,
      ⟨0x36, ".local+0x48", "R_RISCV_BRANCH"⟩
    ] ∧ bytes0.size = 86 := by
  exact ⟨rfl, by decide⟩

private theorem bytes0_size_eq : presetTextBytes = 86 := by decide
private theorem fetchTextBytes_eq : fetchTextBytes = 88 := by decide

private theorem rw_00 : rawWord 0x00 = 0x1285b283#32 := by decide
private theorem rw_04 : rawWord 0x04 = 0x00053303#32 := by decide
private theorem rw_08 : rawWord 0x08 = 0x04537263#32 := by decide
private theorem rw_0c : rawWord 0x0c = 0x08000393#32 := by decide
private theorem rw_10 : rawWord 0x10 = 0x0253d3b3#32 := by decide
private theorem rw_14 : rawWord 0x14 = 0x00063e03#32 := by decide
private theorem rh_18 : rawHalf 0x18 = 0x4ee1#16 := by decide
private theorem rw_1a : rawWord 0x1a = 0x03de6c63#32 := by decide
private theorem rw_1e : rawWord 0x1e = 0x41de0e33#32 := by decide
private theorem rw_22 : rawWord 0x22 = 0x003e5e13#32 := by decide
private theorem rw_26 : rawWord 0x26 = 0x027e6663#32 := by decide
private theorem rw_2a : rawWord 0x2a = 0x01d63423#32 := by decide
private theorem rw_2e : rawWord 0x2e = 0x00763823#32 := by decide
private theorem rw_32 : rawWord 0x32 = 0x01860e13#32 := by decide
private theorem rw_36 : rawWord 0x36 = 0x00038963#32 := by decide
private theorem rw_3a : rawWord 0x3a = 0x006e3023#32 := by decide
private theorem rh_3e : rawHalf 0x3e = 0x0e21#16 := by decide
private theorem rh_40 : rawHalf 0x40 = 0x9316#16 := by decide
private theorem rh_42 : rawHalf 0x42 = 0x13fd#16 := by decide
private theorem rw_44 : rawWord 0x44 = 0xfe039be3#32 := by decide
private theorem rh_48 : rawHalf 0x48 = 0x4501#16 := by decide
private theorem rh_4a : rawHalf 0x4a = 0x8082#16 := by decide
private theorem rw_4c : rawWord 0x4c = 0x02a00513#32 := by decide
private theorem rh_50 : rawHalf 0x50 = 0x8082#16 := by decide
private theorem rh_52 : rawHalf 0x52 = 0x4505#16 := by decide
private theorem rh_54 : rawHalf 0x54 = 0x8082#16 := by decide

private theorem rawHalf_eq_rawWord_lo (off : Nat) :
    (rawWord off).extractLsb' 0 16 = rawHalf off := by
  simp only [rawWord, rawHalf]
  exact extract15_0_append _ _ _ _

/-! ### Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_L (.LOAD (0x128#12, .Regidx 11#5, .Regidx 5#5, false, 8))
private abbrev i04 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 6#5, false, 8))
private abbrev i08 : instruction := .Make_instruction_B (.BTYPE (68#13, .Regidx 5#5, .Regidx 6#5, .BGEU))
private abbrev i0c : instruction := .Make_instruction_I (.ITYPE (0x080#12, .Regidx 0#5, .Regidx 7#5, .ADDI))
private abbrev i10 : instruction := .Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 7#5, .Regidx 7#5, true))
private abbrev i14 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 12#5, .Regidx 28#5, false, 8))
private abbrev i18 : instruction := .Make_instruction_C (.C_LI (0x18#6, .Regidx 29#5))
private abbrev i1a : instruction := .Make_instruction_B (.BTYPE (56#13, .Regidx 29#5, .Regidx 28#5, .BLTU))
private abbrev i1e : instruction := .Make_instruction_R (.RTYPE (.Regidx 29#5, .Regidx 28#5, .Regidx 28#5, .SUB))
private abbrev i22 : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 28#5, .Regidx 28#5, .SRLI))
private abbrev i26 : instruction := .Make_instruction_B (.BTYPE (44#13, .Regidx 7#5, .Regidx 28#5, .BLTU))
private abbrev i2a : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 29#5, .Regidx 12#5, 8))
private abbrev i2e : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 7#5, .Regidx 12#5, 8))
private abbrev i32 : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 12#5, .Regidx 28#5, .ADDI))
private abbrev i36 : instruction := .Make_instruction_B (.BTYPE (18#13, .Regidx 0#5, .Regidx 7#5, .BEQ))
private abbrev i3a : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 28#5, 8))
private abbrev i3e : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 28#5))
private abbrev i40 : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 5#5))
private abbrev i42 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 7#5))
private abbrev i44 : instruction := .Make_instruction_B (.BTYPE (0x1ff6#13, .Regidx 0#5, .Regidx 7#5, .BNE))
private abbrev i48 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i4a : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i4c : instruction := .Make_instruction_I (.ITYPE (0x02a#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
private abbrev i50 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i52 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))
private abbrev i54 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x1285b283#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00053303#32).run m = .ok i04 m := by
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04537263#32).run m = .ok i08 m := by
  unfold ext_decode encdec_backwards i08
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x08000393#32).run m = .ok i0c m := by
  unfold ext_decode encdec_backwards i0c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0253d3b3#32).run m = .ok i10 m := by
  unfold ext_decode encdec_backwards i10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00063e03#32).run m = .ok i14 m := by
  unfold ext_decode encdec_backwards i14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_18 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4ee1#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x03de6c63#32).run m = .ok i1a m := by
  unfold ext_decode encdec_backwards i1a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1e (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x41de0e33#32).run m = .ok i1e m := by
  unfold ext_decode encdec_backwards i1e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_22 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x003e5e13#32).run m = .ok i22 m := by
  unfold ext_decode encdec_backwards i22
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_26 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x027e6663#32).run m = .ok i26 m := by
  unfold ext_decode encdec_backwards i26
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01d63423#32).run m = .ok i2a m := by
  unfold ext_decode encdec_backwards i2a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2e (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00763823#32).run m = .ok i2e m := by
  unfold ext_decode encdec_backwards i2e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_32 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01860e13#32).run m = .ok i32 m := by
  unfold ext_decode encdec_backwards i32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_36 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00038963#32).run m = .ok i36 m := by
  unfold ext_decode encdec_backwards i36
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_3a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x006e3023#32).run m = .ok i3a m := by
  unfold ext_decode encdec_backwards i3a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3e (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x0e21#16).run m = .ok i3e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i3e
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_40 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x9316#16).run m = .ok i40 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i40
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_42 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x13fd#16).run m = .ok i42 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i42
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_44 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0xfe039be3#32).run m = .ok i44 m := by
  unfold ext_decode encdec_backwards i44
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_48 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i48 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i48
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_4a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i4a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i4a
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_4c (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x02a00513#32).run m = .ok i4c m := by
  unfold ext_decode encdec_backwards i4c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_52 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4505#16).run m = .ok i52 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i52
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

/-! ### Symbolic Semantics (`cpuStep`, `dataAccesses`, `SailWalk`) -/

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
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut fall rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)) =>
      { fall with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg src) }
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut fall rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut fall rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)) =>
      let v : Addr := if s.reg rs2 = 0#64 then ~~~0#64
        else BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
      cpuPut fall rd v
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut fall rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then
        { s with pc := s.pc + imm.signExtend 64 }
      else fall
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then
        { s with pc := s.pc + imm.signExtend 64 }
      else fall
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      if s.reg rs1 = s.reg rs2 then
        { s with pc := s.pc + imm.signExtend 64 }
      else fall
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)) =>
      if s.reg rs1 ≠ s.reg rs2 then
        { s with pc := s.pc + imm.signExtend 64 }
      else fall
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut fall rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut fall rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut fall rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 &&& ~~~(1 : Addr) }
  | _ => fall

private def dataAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, 8)) =>
      [{ write := true, address := s.reg base + imm.signExtend 64, bytes := 8 }]
  | _ => []

abbrev SailWalk (canRead : Addr → Nat → Bool) :=
  GenericSailWalk isRetIns dataAccesses cpuStep canRead

private def CodePlaced (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base fetchTextBytes ∧ base.toNat % 4 = 0 ∧
    ∀ i < presetTextBytes, mem (base + BitVec.ofNat 64 i) = rawByte i

def HasImage (e : Env) : Prop :=
  e.textBytes = fetchTextBytes ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => False)
  { base with
    admissible := fun e m a =>
      HasImage e ∧
      Admissible (argsList a) (spec.stackBound .riscv64 m a)
        (spec.readable m a) (spec.writable m a) e m }

/-! ### Fetch, Address, Register, & Memory Helpers -/

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem addr_add_within {base off len : Nat} (hfit : Fits base len) (hoff : off < len) :
    Within base len (addr (base + off)) := by
  unfold Fits at hfit
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64)]
  omega

private theorem codePlaced_store64 {base : Addr} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced base m) (dst : Nat) (v : BitVec 64)
    (hApart : ∀ q, Within base.toNat fetchTextBytes q → ¬Within dst 8 q)
    (hfit : Fits dst 8) :
    CodePlaced base (store64Mem m (addr dst) v) := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  have hno := hpl.1.noWrap
  have hwin : Within base.toNat fetchTextBytes (base + BitVec.ofNat 64 i) := by
    have hlt : i < fetchTextBytes := by rw [fetchTextBytes_eq]; rw [bytes0_size_eq] at hi; omega
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + i < 2 ^ 64)]
    omega
  rw [store64Mem_outside m dst v hfit _ (hApart _ hwin)]
  exact hpl.2.2 i hi

private theorem ramWindow_of_canRead8 {canRead : Addr → Nat → Bool}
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

private theorem canReadSpan_8 {canRead : Addr → Nat → Bool}
    (a : Addr) (h : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a 8 = true := by
  have step : ∀ k, k ≤ 8 → (∀ j < k, canRead (a + BitVec.ofNat 64 (8 - k + j)) 1 = true) →
      canReadSpan canRead (a + BitVec.ofNat 64 (8 - k)) k = true := by
    intro k hk hsub
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [canReadSpan, Bool.and_eq_true]
      refine ⟨by simpa using hsub 0 (by omega), ?_⟩
      have hadd : a + BitVec.ofNat 64 (8 - (k + 1)) + 1#64 = a + BitVec.ofNat 64 (8 - k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 - (k + 1) + 1 = 8 - k by omega]
      rw [hadd]
      exact ih (by omega) (fun j hj => by
        have := hsub (j + 1) (by omega)
        rwa [show 8 - (k + 1) + (j + 1) = 8 - k + j by omega] at this)
  simpa using step 8 (Nat.le_refl 8) (fun j hj => by simpa using h j hj)

private theorem code_canReadSpan {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hWin : RAMWindow base fetchTextBytes) {off n : Nat} (hoff : off + n ≤ fetchTextBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    have hno := hWin.noWrap
    have hlt : off < fetchTextBytes := by omega
    rw [fetchTextBytes_eq] at hno hlt
    refine ⟨him _ (by
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
      omega), ?_⟩
    have hadd : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    exact ih (by omega)

private theorem code_readValue_2 {base : Addr} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced base m) {off : Nat} (hoff : off + 2 ≤ presetTextBytes) :
    readValue m (base + BitVec.ofNat 64 off) 2 = rawHalf off := by
  exact (readValue_code_2 { pc := base, regs := fun _ => 0#64, mem := m } base presetTextBytes rawByte off hoff hpl.2.2)

private theorem code_readValue_4 {base : Addr} {m : Lantern.Reference.Memory}
    (hpl : CodePlaced base m) {off : Nat} (hoff : off + 4 ≤ presetTextBytes) :
    readValue m (base + BitVec.ofNat 64 off) 4 = rawWord off := by
  exact (readValue_code_4 { pc := base, regs := fun _ => 0#64, mem := m } base presetTextBytes rawByte off hoff hpl.2.2)

private theorem pc_mod2_zero {base : Addr} {off len : Nat}
    (hbase : base.toNat % 4 = 0) (hoff_even : off % 2 = 0)
    (hWin : RAMWindow base len) (hoff : off < len) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hWin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem pc_step (base : Addr) (off k : Nat) :
    (cpuAdvance { pc := base + BitVec.ofNat 64 off, regs := default, mem := default } k).pc =
      base + BitVec.ofNat 64 (off + k) := by
  simp [cpuAdvance, BitVec.add_assoc, ← BitVec.ofNat_add]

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
      rw [hw]; simp [show w1 - 1 < w2 by omega, show w1 - 1 < w1 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [hsub, hlt]

private theorem readLE_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a n : Nat)
    (h : ∀ k < n, m1 (addr (a + k)) = m2 (addr (a + k))) :
    readLE m1 a n = readLE m2 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold readLE byteAt
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hrest := ih (a + 1) (fun k hk => by
      have h1 := h (k + 1) (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega] at h1)
    rw [h0, hrest]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem store64Mem_eq_ite (m : Lantern.Reference.Memory) (a v : BitVec 64) :
    store64Mem m a v = fun p =>
      if p = a + 7#64 then v.extractLsb' 56 8
      else if p = a + 6#64 then v.extractLsb' 48 8
      else if p = a + 5#64 then v.extractLsb' 40 8
      else if p = a + 4#64 then v.extractLsb' 32 8
      else if p = a + 3#64 then v.extractLsb' 24 8
      else if p = a + 2#64 then v.extractLsb' 16 8
      else if p = a + 1#64 then v.extractLsb' 8 8
      else if p = a then v.extractLsb' 0 8
      else m p := rfl

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 28#5 ∧ BitVec.ofNat 5 r ≠ 29#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

/-! ### Fetch Precondition & Execution Lemmas (`exec_DIVU` + Generic Steps) -/

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0; apply hnz; apply BitVec.eq_of_toNat_eq; exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) %
        ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 65))
    rw [hmod65, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hbeq : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := beq_false_of_ne hnz_int
  dsimp only [executeSupported, executeScalar, execute_DIV, LeanRV64D.Functions.execute,
    LeanRV64D.Functions.execute_Make_instruction_D, Option.getD, Functions.not]
  simp only [run_bind, run_readGpr m s hagree, run_writeGpr, run_pure,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbeq, htrunc, RETIRE_SUCCESS]

private theorem rvc_pre {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ presetTextBytes) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hfetch4 : off + 4 ≤ fetchTextBytes := by
    rw [fetchTextBytes_eq]; rw [bytes0_size_eq] at hoff; omega
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (by omega),
    fun _ => hpc ▸ hpl.1.offset hfetch4,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 hfetch4⟩

private theorem base_pre {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hoff_f : off + 4 ≤ fetchTextBytes := by
    rw [fetchTextBytes_eq]; rw [bytes0_size_eq] at hoff; omega
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset hoff_f,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 hoff_f,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by omega)⟩

private theorem cpu_reg_zero (s : CPU) : s.reg 0#5 = 0#64 := by
  simp [CPU.reg]

private theorem cpuAdvance_mem (s : CPU) (n : Nat) : (cpuAdvance s n).mem = s.mem := rfl
private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) : (cpuAdvance s n).reg r = s.reg r := rfl
private theorem cpuPut_mem (s : CPU) (rd : Reg) (v : Addr) : (cpuPut s rd v).mem = s.mem := by unfold cpuPut writeRegCpu; split <;> rfl
private theorem cpuPut_pc (s : CPU) (rd : Reg) (v : Addr) : (cpuPut s rd v).pc = s.pc := by unfold cpuPut writeRegCpu; split <;> rfl
private theorem cpuWithPc_reg (s : CPU) (p : Addr) (r : Reg) : ({ s with pc := p } : CPU).reg r = s.reg r := rfl
private theorem cpuWithPc_mem (s : CPU) (p : Addr) : ({ s with pc := p } : CPU).mem = s.mem := rfl
private theorem cpuAdvance_withMem_pc (s : CPU) (n : Nat) (mem' : Lantern.Reference.Memory) :
    ({ pc := (cpuAdvance s n).pc, regs := (cpuAdvance s n).regs, mem := mem' } : CPU).pc = (cpuAdvance s n).pc := rfl
private theorem cpuAdvance_withMem_reg (s : CPU) (n : Nat) (mem' : Lantern.Reference.Memory) (r : Reg) :
    ({ pc := (cpuAdvance s n).pc, regs := (cpuAdvance s n).regs, mem := mem' } : CPU).reg r = s.reg r := rfl

private theorem cpuPut_cpuAdvance_reg_ne (s : CPU) (n : Nat) {rd r : Reg}
    (h0 : r ≠ 0#5) (hne : r ≠ rd) (v : Addr) :
    (cpuPut (cpuAdvance s n) rd v).reg r = s.reg r :=
  cpuPut_reg_ne (cpuAdvance s n) h0 hne v

private theorem step_i_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_d : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal_d : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0)
    (hspan_d : canReadSpan canRead (s.reg rs1 + imm.signExtend 64) 8 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec0 := execute_LOAD8_RAM next s rs1 rd imm
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
    (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))) := by
    simpa [ins] using hexec0 hwin_d hal_d hspan_d
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 ins rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, instBytes] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_store8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (src rbase : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx rbase, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_d : RAMWindow (s.reg rbase + imm.signExtend 64) 8)
    (hal_d : (s.reg rbase + imm.signExtend 64).toNat % 8 = 0) :
    let ins := instruction.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx rbase, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src rbase imm hwin_d hal_d
  have hcpu : { s with
      pc := (cpuAdvance s 4).pc
      mem := fun p =>
        if p = s.reg rbase + imm.signExtend 64 + 7#64 then (s.reg src).extractLsb' 56 8
        else if p = s.reg rbase + imm.signExtend 64 + 6#64 then (s.reg src).extractLsb' 48 8
        else if p = s.reg rbase + imm.signExtend 64 + 5#64 then (s.reg src).extractLsb' 40 8
        else if p = s.reg rbase + imm.signExtend 64 + 4#64 then (s.reg src).extractLsb' 32 8
        else if p = s.reg rbase + imm.signExtend 64 + 3#64 then (s.reg src).extractLsb' 24 8
        else if p = s.reg rbase + imm.signExtend 64 + 2#64 then (s.reg src).extractLsb' 16 8
        else if p = s.reg rbase + imm.signExtend 64 + 1#64 then (s.reg src).extractLsb' 8 8
        else if p = s.reg rbase + imm.signExtend 64 then (s.reg src).extractLsb' 0 8
        else s.mem p } = cpuStep s ins := by
    rw [← store64Mem_eq_ite s.mem (s.reg rbase + imm.signExtend 64) (s.reg src)]; rfl
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm.signExtend 64)) := by
    simpa [ins] using exec_ITYPE next s (hagree.regs.next pc') imm rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_sub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (rs2 rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 - s.reg rs2)) := by
    simpa [ins] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .SUB
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, instBytes] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_srli {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (sh : BitVec 6) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 >>> sh.toNat)) := by
    simpa [ins] using exec_SHIFTIOP next s (hagree.regs.next pc') sh rs1 rd .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    simpa [ins, cpuStep, instBytes] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_divu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
  have hexec : (executeSupported ins).run next = .ok (.Retire_Success ()) (writeGpr next rd v) :=
    exec_DIVU next s (hagree.regs.next pc') rs2 rs1 rd hnz
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd v hexec
  have hcpu : cpuPut (cpuAdvance s 4) rd v = cpuStep s ins := by
    simp [ins, cpuStep, instBytes, hnz, v]
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_i_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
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
    by_cases hcmp : (s.reg rs2).toNat ≤ (s.reg rs1).toNat <;>
      simpa [ins, cpuStep, instBytes, hcmp, cpuAdvance] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hal : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1 :=
    access0_of_mod2 (mod2_add_even hm2 himm2)
  have hexec0 := exec_BLTU next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')).bare imm rs2 rs1 hal
  dsimp only [next, pc'] at hexec0
  have hexec : (executeSupported ins).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs1).toNat < (s.reg rs2).toNat) = true then
          setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + imm.signExtend 64)
        else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide ((s.reg rs1).toNat < (s.reg rs2).toNat))
      (s.pc + imm.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    by_cases hcmp : (s.reg rs1).toNat < (s.reg rs2).toNat <;>
      simpa [ins, cpuStep, instBytes, hcmp, cpuAdvance] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_beq {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec0 := run_BTYPE_BEQ next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 imm himm2 hm2
  dsimp only [next, pc'] at hexec0
  have hexec : (executeSupported ins).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg rs1 = s.reg rs2) = true then
          setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + imm.signExtend 64)
        else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide (s.reg rs1 = s.reg rs2))
      (s.pc + imm.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    by_cases hcmp : s.reg rs1 = s.reg rs2 <;>
      simpa [ins, cpuStep, instBytes, hcmp, cpuAdvance] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_i_bne {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes) (hev : off % 2 = 0)
    (word : BitVec 32) (hrw : rawWord off = word) (hnrvc : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hrw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), ← rawHalf_eq_rawWord_lo, hrw]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec0 := run_BTYPE_BNE next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 imm himm2 hm2
  dsimp only [next, pc'] at hexec0
  have hexec : (executeSupported ins).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg rs1 ≠ s.reg rs2) = true then
          setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + imm.signExtend 64)
        else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [ins, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide (s.reg rs1 ≠ s.reg rs2))
      (s.pc + imm.signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s ins) := by
    by_cases hcmp : s.reg rs1 ≠ s.reg rs2 <;>
      simpa [ins, cpuStep, instBytes, hcmp, cpuAdvance] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag''⟩

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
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
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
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
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf off = hw) (hrvc : isRVC hw = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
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

private theorem step_c_jr_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes) (hev : off % 2 = 0)
    (hw : BitVec 16) (hrw : rawHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_JR (.Regidx 1#5))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    let ins := instruction.Make_instruction_C (.C_JR (.Regidx 1#5))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hrw
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins, exp, zreg, zeros]; rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 ins exp (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc ins hdec hret, hb', hag'⟩

/-! ### Expected Trace Accesses & Public Filter -/

private noncomputable def expectedLoopAccesses (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
      ⟨true, addr (a.out + 24 + 8 * idx), 8⟩ :: expectedLoopAccesses a (idx + 1) rem

private noncomputable def expectedReads (a : Args) (groups group : Nat) : List DataAccess :=
  if groups ≤ group then
    [⟨false, addr (a.config + 296), 8⟩, ⟨false, addr a.custodyGroup, 8⟩]
  else
    [⟨false, addr (a.config + 296), 8⟩, ⟨false, addr a.custodyGroup, 8⟩, ⟨false, addr a.out, 8⟩]

private noncomputable def expectedWrites (a : Args) (groups group outSz : Nat) : List DataAccess :=
  if groups ≤ group then []
  else if outSz < 24 + 8 * (128 / groups) then []
  else
    [⟨true, addr (a.out + 8), 8⟩, ⟨true, addr (a.out + 16), 8⟩] ++
    expectedLoopAccesses a 0 (128 / groups)

private def expectedSteps (groups group outSz : Nat) : Nat :=
  if groups ≤ group then 5
  else if outSz < 24 then 10
  else if outSz < 24 + 8 * (128 / groups) then 13
  else 17 + 5 * (128 / groups)

private theorem expectedLoopAccesses_writes_subset (a : Args) (m : Lantern.Reference.Memory)
    (_hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hout_fit : Fits a.out (listSize m a.out)) :
    ∀ idx rem acc,
      idx + rem = 128 / custodyGroups m a →
      acc ∈ expectedLoopAccesses a idx rem →
      ∀ p ∈ DataAccess.addresses acc, spec.writable m a p := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro acc _ ha; simp [expectedLoopAccesses] at ha
  | succ rem ih =>
    intro acc hsum ha p hp
    simp only [expectedLoopAccesses, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]
      unfold Within addr; unfold Fits at hout_fit
      have h1 : a.out + 24 + 8 * idx < 2 ^ 64 := by omega
      have h2 : a.out + 24 + 8 * idx + j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt h2]
      omega
    · exact ih (idx + 1) acc (by omega) hrest p hp

private def pubFilter (e : Env) (p : Address) : Bool :=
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

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

/-! ### Loop Execution (`run_loop`: `0x3a .. 0x44` then `0x48 .. 0x4a`) -/

private theorem run_loop_step5 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hout_fit : Fits a.out (listSize m a.out))
    (hout_al : a.out % 8 = 0)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (him : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hdata_apart : ∀ p, spec.writable m a p → ¬Within e.base.toNat fetchTextBytes p)
    (hwr_perm : ∀ p, spec.writable m a p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (rem idx : Nat) (ms : SailMachine) (s : CPU)
    (hsum : idx + (rem + 1) = 128 / custodyGroups m a)
    (hbd : ScalarBoard ms) (hag : StateAgrees e.canRead ms s)
    (hpl : CodePlaced e.base s.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 0x3a)
    (hr1 : s.reg 1#5 = e.cpu.reg 1#5)
    (hr2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hr5 : s.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a))
    (hr6 : s.reg 6#5 = BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a))
    (hr7 : s.reg 7#5 = BitVec.ofNat 64 (rem + 1))
    (hr28 : s.reg 28#5 = addr (a.out + 24 + 8 * idx))
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (m5 : SailMachine) (s5 : CPU) (evs5 : List Event),
      (∀ mf f tail, SailWalk e.canRead m5 s5 mf f tail → SailWalk e.canRead ms s mf f (evs5 ++ tail)) ∧
      evs5.length = 5 ∧
      evs5.flatMap Event.accesses = [⟨true, addr (a.out + 24 + 8 * idx), 8⟩] ∧
      Contract.calls e evs5 = [] ∧
      (∀ ev ∈ evs5, ev.sp = e.cpu.reg 2#5) ∧
      ScalarBoard m5 ∧ StateAgrees e.canRead m5 s5 ∧ CodePlaced e.base s5.mem ∧
      s5.pc = (if rem = 0 then e.base + BitVec.ofNat 64 0x48 else e.base + BitVec.ofNat 64 0x3a) ∧
      s5.mem = store64Mem s.mem (addr (a.out + 24 + 8 * idx)) (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a)) ∧
      s5.reg 1#5 = e.cpu.reg 1#5 ∧
      s5.reg 2#5 = e.cpu.reg 2#5 ∧
      s5.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a) ∧
      s5.reg 6#5 = BitVec.ofNat 64 (custodyGroups m a * (idx + 1) + custodyGroupVal m a) ∧
      s5.reg 7#5 = BitVec.ofNat 64 rem ∧
      s5.reg 28#5 = addr (a.out + 24 + 8 * (idx + 1)) ∧
      (∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hfit_slot : Fits (a.out + 24 + 8 * idx) 8 := by unfold Fits at hout_fit ⊢; omega
  have hal_slot : (a.out + 24 + 8 * idx) % 8 = 0 := by omega
  have hwithin_slot : ∀ p, Within (a.out + 24 + 8 * idx) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]
    unfold Within at hp ⊢; omega
  have hwin_slot : RAMWindow (addr (a.out + 24 + 8 * idx)) 8 :=
    ramWindow_of_canRead8 hram _ hfit_slot fun j hj =>
      (hwr_perm _ (by dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]; simpa [Nat.add_assoc] using addr_within_sub (by unfold Fits at hout_fit; omega) (off := 24 + 8 * idx) (by omega) hj)).1
  have hadd0 : s.reg 28#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.out + 24 + 8 * idx) := by
    rw [hr28, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hwin_s : RAMWindow (s.reg 28#5 + (0#12 : BitVec 12).signExtend 64) 8 := by rw [hadd0]; exact hwin_slot
  have hal_s : (s.reg 28#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd0]; dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, show (a.out + 24 + 8 * idx) % 2 ^ 64 = a.out + 24 + 8 * idx from Nat.mod_eq_of_lt (by unfold Fits at hfit_slot; omega)]
    exact hal_slot
  -- Step 0x3a: sd t1 (x6), 0(t3 (x28))
  obtain ⟨m1, hm1, hbd1, hag1⟩ :=
    step_i_store8 ms s e.base 0x3a (by rw [bytes0_size_eq]; decide) (by decide)
      0x006e3023#32 rw_3a (by decide) 0#12 6#5 28#5 (dec_3a ms hbd.bare) hbd hag hpl him hpc hwin_s hal_s
  let s1 := cpuStep s i3a
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x3e := by
    simp only [s1, cpuStep, instBytes]; rw [cpuAdvance_withMem_pc, cpuAdvance_pc, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = store64Mem s.mem (addr (a.out + 24 + 8 * idx))
      (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a)) := by
    simp only [s1, cpuStep, instBytes]; rw [hadd0, hr6]
  have hs1_pl : CodePlaced e.base s1.mem := by
    rw [hs1_mem]
    exact codePlaced_store64 hpl (a.out + 24 + 8 * idx) _ (fun q hq hw => hdata_apart q (hwithin_slot q hw) hq) hfit_slot
  have hs1_reg : ∀ r, s1.reg r = s.reg r := fun _ => by simp only [s1, cpuStep, instBytes]; exact cpuAdvance_withMem_reg _ _ _ _
  -- Step 0x3e: c.addi t3 (x28), 8
  obtain ⟨m2, hm2, hbd2, hag2⟩ :=
    step_c_addi m1 s1 e.base 0x3e (by rw [bytes0_size_eq]; decide) (by decide)
      0x0e21#16 rh_3e (by decide) 8#6 28#5 (dec_3e m1 hbd1.bare) hbd1 hag1 hs1_pl him hs1_pc
  let s2 := cpuStep s1 i3e
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x40 := by
    simp only [s2, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by simp only [s2, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
  have hs2_pl : CodePlaced e.base s2.mem := by rw [hs2_mem]; exact hs1_pl
  have hs2_r28 : s2.reg 28#5 = addr (a.out + 24 + 8 * (idx + 1)) := by
    simp only [s2, cpuStep, instBytes]
    rw [cpuPut_reg_eq _ (by decide), hs1_reg 28#5, hr28]
    rw [show (8#6 : BitVec 6).signExtend 64 = 8#64 from by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]; congr 1
  have hs2_ne28 : ∀ r, r ≠ 28#5 → s2.reg r = s.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
    · simp only [s2, cpuStep, instBytes]; exact (cpuPut_cpuAdvance_reg_ne s1 2 h0 hr _).trans (hs1_reg r)
  -- Step 0x40: c.add t1 (x6), t0 (x5)
  obtain ⟨m3, hm3, hbd3, hag3⟩ :=
    step_c_add m2 s2 e.base 0x40 (by rw [bytes0_size_eq]; decide) (by decide)
      0x9316#16 rh_40 (by decide) 6#5 5#5 (dec_40 m2 hbd2.bare) hbd2 hag2 hs2_pl him hs2_pc
  let s3 := cpuStep s2 i40
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x42 := by
    simp only [s3, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s1.mem := by simp only [s3, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hs1_pl
  have hmul : (custodyGroups m a * idx + custodyGroupVal m a) + custodyGroups m a =
      custodyGroups m a * (idx + 1) + custodyGroupVal m a := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hs3_r6 : s3.reg 6#5 = BitVec.ofNat 64 (custodyGroups m a * (idx + 1) + custodyGroupVal m a) := by
    simp only [s3, cpuStep, instBytes]
    rw [cpuPut_reg_eq _ (by decide), hs2_ne28 6#5 (by decide), hs2_ne28 5#5 (by decide), hr6, hr5,
      ← BitVec.ofNat_add, hmul]
  have hs3_ne6 : ∀ r, r ≠ 6#5 → s3.reg r = s2.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
    · simp only [s3, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s2 2 h0 hr _
  -- Step 0x42: c.addi t2 (x7), -1
  obtain ⟨m4, hm4, hbd4, hag4⟩ :=
    step_c_addi m3 s3 e.base 0x42 (by rw [bytes0_size_eq]; decide) (by decide)
      0x13fd#16 rh_42 (by decide) 0x3f#6 7#5 (dec_42 m3 hbd3.bare) hbd3 hag3 hs3_pl him hs3_pc
  let s4 := cpuStep s3 i42
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x44 := by
    simp only [s4, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = s1.mem := by simp only [s4, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_pl : CodePlaced e.base s4.mem := by rw [hs4_mem]; exact hs1_pl
  have hse3f : (0x3f#6 : BitVec 6).signExtend 64 = -1#64 := by decide
  have hsub1 : BitVec.ofNat 64 (rem + 1) + (-1#64) = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show (1#64 : BitVec 64) + -1#64 = 0#64 from by decide,
      BitVec.add_zero]
  have hs4_r7 : s4.reg 7#5 = BitVec.ofNat 64 rem := by
    simp only [s4, cpuStep, instBytes]
    rw [cpuPut_reg_eq _ (by decide), hs3_ne6 7#5 (by decide), hs2_ne28 7#5 (by decide), hr7, hse3f, hsub1]
  have hs4_ne7 : ∀ r, r ≠ 7#5 → s4.reg r = s3.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
    · simp only [s4, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s3 2 h0 hr _
  -- Step 0x44: bnez t2 (x7), -10 (0x1ff6#13)
  obtain ⟨m5, hm5, hbd5, hag5⟩ :=
    step_i_bne m4 s4 e.base 0x44 (by rw [bytes0_size_eq]; decide) (by decide)
      0xfe039be3#32 rw_44 (by decide) 0x1ff6#13 0#5 7#5 (by decide)
      (dec_44 m4 hbd4.bare) hbd4 hag4 hs4_pl him hs4_pc
  let s5 := cpuStep s4 i44
  have hs5_mem : s5.mem = s1.mem := by
    simp only [s5, cpuStep, instBytes]; split
    · rw [cpuWithPc_mem, hs4_mem]
    · rw [cpuAdvance_mem, hs4_mem]
  have hs5_pl : CodePlaced e.base s5.mem := by rw [hs5_mem]; exact hs1_pl
  have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => by
    simp only [s5, cpuStep, instBytes]; split
    · exact cpuWithPc_reg _ _ _
    · exact cpuAdvance_reg _ _ _
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have ⟨_, _, _, h6, h7, _, h28, _⟩ := lp64d_preserved_ne hr
    rw [hs5_reg, hs4_ne7 _ h7, hs3_ne6 _ h6, hs2_ne28 _ h28]
    exact hpres r hr
  have hacc0 : dataAccesses s i3a = [⟨true, addr (a.out + 24 + 8 * idx), 8⟩] := by
    change ([{ write := true, address := s.reg 28#5 + (0#12 : BitVec 12).signExtend 64, bytes := 8 }] : List DataAccess) = _; rw [hadd0]
  have hacc1 : dataAccesses s1 i3e = [] := rfl
  have hacc2 : dataAccesses s2 i40 = [] := rfl
  have hacc3 : dataAccesses s3 i42 = [] := rfl
  have hacc4 : dataAccesses s4 i44 = [] := rfl
  have hs4_r0 : s4.reg 0#5 = 0#64 := cpu_reg_zero _
  have hrem_lt64 : rem < 2 ^ 64 := by
    have := Nat.div_le_self 128 (custodyGroups m a); omega
  have hs5_pc : s5.pc = (if rem = 0 then e.base + BitVec.ofNat 64 0x48 else e.base + BitVec.ofNat 64 0x3a) := by
    by_cases hrz : rem = 0
    · subst hrz
      have hcond : ¬(s4.reg 7#5 ≠ s4.reg 0#5) := by rw [hs4_r7, hs4_r0]; exact Decidable.not_not.mpr rfl
      simp only [s5, cpuStep, instBytes, hcond, ↓reduceIte, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    · have hnz_rem : BitVec.ofNat 64 rem ≠ 0#64 := by
        intro h0; have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt64, show (0#64 : Addr).toNat = 0 from rfl] at ht; omega
      have hcond : s4.reg 7#5 ≠ s4.reg 0#5 := by rw [hs4_r7, hs4_r0]; exact hnz_rem
      simp only [s5, cpuStep, eq_true hcond, ↓reduceIte, hs4_pc, BitVec.add_assoc, hrz]
      exact congrArg (fun off => e.base + off) (by decide)
  let evs5 : List Event :=
    [{ pc := s.pc, sp := s.reg 2#5, accesses := dataAccesses s i3a, target := none },
     { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 i3e, target := none },
     { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 i40, target := none },
     { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 i42, target := none },
     { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 i44, target := none }]
  refine ⟨m5, s5, evs5, ?_, rfl, ?_, rfl, ?_, hbd5, hag5, hs5_pl, hs5_pc, hs5_mem.trans hs1_mem, ?_, ?_, ?_, ?_, ?_, ?_, hs5_pres⟩
  · intro mf f tail htail
    exact .step rfl hm1 rfl hag1
      (.step rfl hm2 rfl hag2
        (.step rfl hm3 rfl hag3
          (.step rfl hm4 rfl hag4
            (.step rfl hm5 rfl hag5 htail))))
  · simp only [evs5, List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc1, hacc2, hacc3, hacc4]
  · intro ev hev
    simp only [evs5, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact hr2
    · rw [hs1_reg 2#5, hr2]
    · rw [hs2_ne28 2#5 (by decide), hr2]
    · rw [hs3_ne6 2#5 (by decide), hs2_ne28 2#5 (by decide), hr2]
    · rw [hs4_ne7 2#5 (by decide), hs3_ne6 2#5 (by decide), hs2_ne28 2#5 (by decide), hr2]
  · rw [hs5_reg, hs4_ne7 1#5 (by decide), hs3_ne6 1#5 (by decide), hs2_ne28 1#5 (by decide), hr1]
  · rw [hs5_reg, hs4_ne7 2#5 (by decide), hs3_ne6 2#5 (by decide), hs2_ne28 2#5 (by decide), hr2]
  · rw [hs5_reg, hs4_ne7 5#5 (by decide), hs3_ne6 5#5 (by decide), hs2_ne28 5#5 (by decide), hr5]
  · rw [hs5_reg, hs4_ne7 6#5 (by decide), hs3_r6]
  · rw [hs5_reg, hs4_r7]
  · rw [hs5_reg, hs4_ne7 28#5 (by decide), hs3_ne6 28#5 (by decide), hs2_r28]

private theorem run_loop_zero (e : Env)
    (him : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (m5 : SailMachine) (s5 : CPU)
    (hbd5 : ScalarBoard m5) (hag5 : StateAgrees e.canRead m5 s5)
    (hpl5 : CodePlaced e.base s5.mem)
    (hpc5 : s5.pc = e.base + BitVec.ofNat 64 0x48)
    (hr1 : s5.reg 1#5 = e.cpu.reg 1#5)
    (hr2 : s5.reg 2#5 = e.cpu.reg 2#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf f tail,
      SailWalk e.canRead m5 s5 mf f tail ∧
      tail.length = 2 ∧
      tail.flatMap Event.accesses = [] ∧
      Contract.calls e tail = [] ∧
      (∀ ev ∈ tail, ev.sp = e.cpu.reg 2#5) ∧
      f.pc = e.cpu.reg 1#5 ∧
      f.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.mem = s5.mem := by
  -- Step 0x48: c.li a0 (x10), 0
  obtain ⟨m6, hm6, hbd6, hag6⟩ :=
    step_c_li m5 s5 e.base 0x48 (by rw [bytes0_size_eq]; decide) (by decide)
      0x4501#16 rh_48 (by decide) 0#6 10#5 (dec_48 m5 hbd5.bare) hbd5 hag5 hpl5 him hpc5
  let s6 := cpuStep s5 i48
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x4a := by
    simp only [s6, cpuStep, instBytes]; rw [cpuPut_pc, cpuAdvance_pc, hpc5, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_mem : s6.mem = s5.mem := by simp only [s6, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
  have hs6_pl : CodePlaced e.base s6.mem := by rw [hs6_mem]; exact hpl5
  have hs6_r10 : s6.reg 10#5 = 0#64 := by
    simp only [s6, cpuStep, instBytes]; rw [cpuPut_reg_eq _ (by decide)]; rfl
  have hs6_ne10 : ∀ r, r ≠ 10#5 → s6.reg r = s5.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
    · simp only [s6, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s5 2 h0 hr _
  have hs6_r1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_ne10 1#5 (by decide), hr1]
  -- Step 0x4a: c.jr ra (x1)
  obtain ⟨mf, hmf, _, hagf⟩ :=
    step_c_jr_ra m6 s6 e.base 0x4a (by rw [bytes0_size_eq]; decide) (by decide)
      0x8082#16 rh_4a (by decide) (dec_4a m6 hbd6.bare) hbd6 hag6 hs6_pl him hs6_pc (by rw [hs6_r1]; exact hra_even)
  let f := cpuStep s6 i4a
  have hf_pc : f.pc = e.cpu.reg 1#5 := by
    simp only [f, cpuStep]; rw [hs6_r1, mask1_eq_of_even _ hra_even]
  have hf_mem : f.mem = s5.mem := by simp only [f, cpuStep]; rw [cpuWithPc_mem, hs6_mem]
  have hf_r10 : f.reg 10#5 = 0#64 := by simp only [f, cpuStep, cpuWithPc_reg]; exact hs6_r10
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have ⟨_, _, _, _, _, h10, _, _⟩ := lp64d_preserved_ne hr
    simp only [f, cpuStep, cpuWithPc_reg]
    rw [hs6_ne10 _ h10]
    exact hpres r hr
  let tail : List Event :=
    [{ pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccesses s5 i48, target := none },
     { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccesses s6 i4a, target := none }]
  have hwalk : SailWalk e.canRead m5 s5 mf f tail :=
    .step rfl hm6 rfl hag6 (.last rfl hmf rfl hagf)
  refine ⟨mf, f, tail, hwalk, rfl, rfl, rfl, ?_, hf_pc, hf_r10, hf_pres, hf_mem⟩
  intro ev hev
  simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl
  · exact hr2
  · rw [hs6_ne10 2#5 (by decide), hr2]

private theorem run_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hout_fit : Fits a.out (listSize m a.out))
    (hout_al : a.out % 8 = 0)
    (hram : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (him : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hdata_apart : ∀ p, spec.writable m a p → ¬Within e.base.toNat fetchTextBytes p)
    (hwr_perm : ∀ p, spec.writable m a p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (_hra_eq : e.cpu.reg 1#5 = e.cpu.reg 1#5)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ rem idx ms s,
      0 < rem →
      idx + rem = 128 / custodyGroups m a →
      ScalarBoard ms →
      StateAgrees e.canRead ms s →
      CodePlaced e.base s.mem →
      s.pc = e.base + BitVec.ofNat 64 0x3a →
      s.reg 1#5 = e.cpu.reg 1#5 →
      s.reg 2#5 = e.cpu.reg 2#5 →
      s.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a) →
      s.reg 6#5 = BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a) →
      s.reg 7#5 = BitVec.ofNat 64 rem →
      s.reg 28#5 = addr (a.out + 24 + 8 * idx) →
      (∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf f evs,
        SailWalk e.canRead ms s mf f evs ∧
        evs.length = 5 * rem + 2 ∧
        evs.flatMap Event.accesses = expectedLoopAccesses a idx rem ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        f.pc = e.cpu.reg 1#5 ∧
        f.reg 10#5 = 0#64 ∧
        (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ p, ¬Within (a.out + 24 + 8 * idx) (8 * rem) p → f.mem p = s.mem p) ∧
        (∀ j : Fin rem, readLE f.mem (a.out + 24 + 8 * (idx + j.val)) 8 =
          custodyGroups m a * (idx + j.val) + custodyGroupVal m a) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ rem ih =>
    intro idx ms s hpos hsum hbd hag hpl hpc hr1 hr2 hr5 hr6 hr7 hr28 hpres
    obtain ⟨m5, s5, evs5, hpre, hlen5, hacc5, hcalls5, hsp5, hbd5, hag5, hpl5, hpc5, hmem5,
        hr1_5, hr2_5, hr5_5, hr6_5, hr7_5, hr28_5, hpres5⟩ :=
      run_loop_step5 e m a hlt hlarge hout_fit hout_al hram him hdata_apart hwr_perm
        rem idx ms s hsum hbd hag hpl hpc hr1 hr2 hr5 hr6 hr7 hr28 hpres
    have hfit_slot : Fits (a.out + 24 + 8 * idx) 8 := by unfold Fits at hout_fit ⊢; omega
    have hval_lt : custodyGroups m a * idx + custodyGroupVal m a < 2 ^ 64 := by
      have hmul_le := Nat.mul_le_mul_left (custodyGroups m a) (Nat.succ_le_of_lt (by omega : idx < 128 / custodyGroups m a))
      have hdiv_le := Nat.mul_div_le 128 (custodyGroups m a)
      rw [Nat.mul_succ] at hmul_le
      omega
    cases rem with
    | zero =>
      simp only [↓reduceIte] at hpc5
      obtain ⟨mf, f, tail, hwalk_t, hlen_t, hacc_t, hcalls_t, hsp_t, hf_pc, hf_r10, hf_pres, hf_mem⟩ :=
        run_loop_zero e him hra_even m5 s5 hbd5 hag5 hpl5 hpc5 hr1_5 hr2_5 hpres5
      refine ⟨mf, f, evs5 ++ tail, hpre mf f tail hwalk_t, ?_, ?_, ?_, ?_, hf_pc, hf_r10, hf_pres, ?_, ?_⟩
      · rw [List.length_append, hlen5, hlen_t]
      · rw [List.flatMap_append, hacc5, hacc_t]; simp [expectedLoopAccesses]
      · unfold Contract.calls at hcalls5 hcalls_t ⊢; rw [List.filterMap_append, hcalls5, hcalls_t]; rfl
      · intro ev hev; rw [List.mem_append] at hev; rcases hev with h1 | h2
        · exact hsp5 ev h1
        · exact hsp_t ev h2
      · intro p hp
        rw [hf_mem, hmem5, store64Mem_outside s.mem (a.out + 24 + 8 * idx) _ hfit_slot p (by simpa using hp)]
      · intro ⟨jv, hjv⟩
        have hj0 : jv = 0 := by omega
        subst hj0
        simp only [Nat.add_zero]
        rw [hf_mem, hmem5]
        change u64At (store64Mem s.mem (addr (a.out + 24 + 8 * idx)) _) (a.out + 24 + 8 * idx) = _
        rw [u64At_store64Mem _ _ _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt]
    | succ rem' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc5
      obtain ⟨mf, f, evs_tail, hwalk_t, hlen_t, hacc_t, hcalls_t, hsp_t, hf_pc, hf_r10, hf_pres, hf_mem, hf_vals⟩ :=
        ih (idx + 1) m5 s5 (Nat.zero_lt_succ rem') (by omega) hbd5 hag5 hpl5 hpc5
          hr1_5 hr2_5 hr5_5 hr6_5 hr7_5 hr28_5 hpres5
      refine ⟨mf, f, evs5 ++ evs_tail, hpre mf f evs_tail hwalk_t, ?_, ?_, ?_, ?_, hf_pc, hf_r10, hf_pres, ?_, ?_⟩
      · rw [List.length_append, hlen5, hlen_t]; omega
      · rw [List.flatMap_append, hacc5, hacc_t]; simp [expectedLoopAccesses]
      · unfold Contract.calls at hcalls5 hcalls_t ⊢; rw [List.filterMap_append, hcalls5, hcalls_t]; rfl
      · intro ev hev; rw [List.mem_append] at hev; rcases hev with h1 | h2
        · exact hsp5 ev h1
        · exact hsp_t ev h2
      · intro p hp
        have hnw_t : ¬Within (a.out + 24 + 8 * (idx + 1)) (8 * (rem' + 1)) p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        have hnw_s : ¬Within (a.out + 24 + 8 * idx) 8 p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        rw [hf_mem p hnw_t, hmem5, store64Mem_outside s.mem (a.out + 24 + 8 * idx) _ hfit_slot p hnw_s]
      · intro ⟨jv, hjv⟩
        cases jv with
        | zero =>
          simp only [Nat.add_zero]
          have hnw_t : ∀ k < 8, ¬Within (a.out + 24 + 8 * (idx + 1)) (8 * (rem' + 1)) (addr (a.out + 24 + 8 * idx + k)) := by
            intro k hk hw; dsimp only [addr, Lantern.Reference.addr] at hw; unfold Within at hw
            have hk64 : a.out + 24 + 8 * idx + k < 2 ^ 64 := by unfold Fits at hfit_slot; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hw; omega
          have hag_slot : readLE f.mem (a.out + 24 + 8 * idx) 8 = readLE s5.mem (a.out + 24 + 8 * idx) 8 :=
            readLE_eq_of_agree _ _ _ 8 (fun k hk => hf_mem _ (hnw_t k hk))
          rw [hag_slot, hmem5]
          change u64At (store64Mem s.mem (addr (a.out + 24 + 8 * idx)) _) (a.out + 24 + 8 * idx) = _
          rw [u64At_store64Mem _ _ _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt]
        | succ j' =>
          have h := hf_vals ⟨j', by omega⟩
          simpa [show idx + 1 + j' = idx + (j' + 1) by omega] using h

/-! ### OK Path Guarantee Helper (`eval_ok_guarantee`) -/

private theorem eval_ok_guarantee (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit_cfg_field : Fits (a.config + 296) 8) (hcg_fit : Fits a.custodyGroup 8)
    (hfit_out8 : Fits a.out 8) (hfit8 : Fits (a.out + 8) 8) (hfit16 : Fits (a.out + 16) 8)
    (hout_fit : Fits a.out (listSize m a.out))
    (hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p)
    (hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p)
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hcols_lt64 : 128 / custodyGroups m a < 2 ^ 64)
    (hreads_ok3 : ∀ p,
      Within (a.config + 296) 8 p ∨ Within a.custodyGroup 8 p ∨ Within a.out 8 p →
      spec.readable m a p)
    (f : CPU) (s14mem : Lantern.Reference.Memory) (evs : List Event)
    (hs14_mem : s14mem = store64Mem (store64Mem m (addr (a.out + 8)) 24#64)
      (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a)))
    (hf_r10 : f.reg 10#5 = 0#64)
    (hf_out : ∀ p, ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p → f.mem p = s14mem p)
    (hf_vals : ∀ j : Fin (128 / custodyGroups m a), readLE f.mem (a.out + 24 + 8 * j.val) 8 =
      custodyGroups m a * j.val + custodyGroupVal m a)
    (hacc : evs.flatMap Event.accesses =
      expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
      expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out))
    (hcalls : Contract.calls e evs = [])
    (hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5)
    (hlen : evs.length = 17 + 5 * (128 / custodyGroups m a)) :
    spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) := by
  have hsmall : ¬(listSize m a.out < 24 + 8 * (128 / custodyGroups m a)) := by omega
  have hstatus : (Contract.project e f evs).status = Status.OK := by
    dsimp only [Contract.project]; exact congrArg BitVec.toNat hf_r10
  have hf_out_size : HoldsU64 f.mem a.out (listSize m a.out) := by
    refine ⟨ComputeColumnsForCustodyGroup.u64At_lt m a.out, ?_⟩
    change readLE f.mem a.out 8 = readLE m a.out 8
    apply readLE_eq_of_agree
    intro k hk
    have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + k)) := by
      intro h; dsimp only [addr, Lantern.Reference.addr] at h; unfold Within at h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)] at h; omega
    have hnot_16 : ¬Within (a.out + 16) 8 (addr (a.out + k)) := by
      intro h; dsimp only [addr, Lantern.Reference.addr] at h; unfold Within at h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)] at h; omega
    have hnot_8 : ¬Within (a.out + 8) 8 (addr (a.out + k)) := by
      intro h; dsimp only [addr, Lantern.Reference.addr] at h; unfold Within at h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)] at h; omega
    rw [hf_out _ hnot_mid, hs14_mem,
      store64Mem_outside _ (a.out + 16) _ hfit16 _ hnot_16,
      store64Mem_outside _ (a.out + 8) _ hfit8 _ hnot_8]
  have hf_offset : listOffset f.mem a.out = 24 := by
    change readLE f.mem (a.out + 8) 8 = 24
    have hag1 : readLE f.mem (a.out + 8) 8 = readLE s14mem (a.out + 8) 8 := by
      apply readLE_eq_of_agree; intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + 8 + k)) := by
        intro h; dsimp only [addr, Lantern.Reference.addr] at h; unfold Within at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)] at h; omega
      exact hf_out _ hnot_mid
    have hag2 : readLE s14mem (a.out + 8) 8 = readLE (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 8) 8 := by
      apply readLE_eq_of_agree; intro k hk
      have hnot_16 : ¬Within (a.out + 16) 8 (addr (a.out + 8 + k)) := by
        intro h; dsimp only [addr, Lantern.Reference.addr] at h; unfold Within at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)] at h; omega
      rw [hs14_mem]; exact store64Mem_outside _ (a.out + 16) _ hfit16 _ hnot_16
    rw [hag1, hag2]
    change u64At (store64Mem m (addr (a.out + 8)) 24#64) (a.out + 8) = 24
    rw [u64At_store64Mem _ _ _ hfit8]; rfl
  have hf_count : listCount f.mem a.out =
      (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length := by
    rw [expectedCols_length]
    change readLE f.mem (a.out + 16) 8 = 128 / custodyGroups m a
    have hag : readLE f.mem (a.out + 16) 8 = readLE s14mem (a.out + 16) 8 := by
      apply readLE_eq_of_agree; intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + 16 + k)) := by
        intro h; dsimp only [addr, Lantern.Reference.addr] at h; unfold Within at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)] at h; omega
      exact hf_out _ hnot_mid
    rw [hag, hs14_mem]
    change u64At (store64Mem (store64Mem m (addr (a.out + 8)) 24#64)
      (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a))) (a.out + 16) = _
    rw [u64At_store64Mem _ _ _ hfit16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt64]
  have hf_entries : ∀ i : Fin (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length,
      HoldsU64 f.mem (a.out + 24 + 8 * i.val)
        (expectedCols (custodyGroups m a) (custodyGroupVal m a))[i] := by
    intro i
    have hilt' : i.val < 128 / custodyGroups m a :=
      Nat.lt_of_lt_of_eq i.isLt (expectedCols_length (custodyGroups m a) (custodyGroupVal m a))
    have hget := expectedCols_getElem (groups := custodyGroups m a) (group := custodyGroupVal m a) i.val hilt'
    have hval_lt : custodyGroups m a * i.val + custodyGroupVal m a < 2 ^ 64 := by
      have hmul := Nat.mul_le_mul_left (custodyGroups m a) (Nat.succ_le_of_lt hilt')
      have hdiv := Nat.mul_div_le 128 (custodyGroups m a)
      rw [Nat.mul_succ] at hmul; omega
    refine ⟨?_, ?_⟩
    · rw [Fin.getElem_fin, hget]; exact hval_lt
    · rw [Fin.getElem_fin, hget]; exact hf_vals ⟨i.val, hilt'⟩
  refine
    { result := (result_ok hlt hlarge).mpr ⟨hstatus, hf_out_size, hf_offset, hf_count, hf_entries⟩
      writes := fun p hp => by
        dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
          List.mem_append] at hp
        rcases hp with ⟨⟨acc, ⟨hacc_in, hwl⟩, hp_addr⟩, _⟩
        rcases hacc_in with hr | hw
        · simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> simp at hwl
        · simp only [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
            hsmall, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with (rfl | rfl) | hloop
          · left; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨k, hk, rfl⟩
            apply hwithin_off8; unfold Within; dsimp only [addr, Lantern.Reference.addr]
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)]
            omega
          · left; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨k, hk, rfl⟩
            apply hwithin_off16; unfold Within; dsimp only [addr, Lantern.Reference.addr]
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)]
            omega
          · left
            exact expectedLoopAccesses_writes_subset a m hlt hlarge hout_fit 0 (128 / custodyGroups m a)
              acc (Nat.zero_add _) hloop p hp_addr
      reads := fun p hp => by
        dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
          List.mem_append] at hp
        rcases hp with ⟨⟨acc, ⟨hacc_in, hwl⟩, hp_addr⟩, _⟩
        rcases hacc_in with hr | hw
        · simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨j, hj, rfl⟩
            left; apply hreads_ok3; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
            unfold Fits at hfit_cfg_field
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
            omega
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨j, hj, rfl⟩
            left; apply hreads_ok3; right; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
            unfold Fits at hcg_fit
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
            omega
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨j, hj, rfl⟩
            left; apply hreads_ok3; right; right; unfold Within; dsimp only [addr, Lantern.Reference.addr]
            unfold Fits at hfit_out8
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
            omega
        · exfalso
          simp only [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
            hsmall, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with (rfl | rfl) | hloop
          · simp at hwl
          · simp at hwl
          · have : ∀ idx rem, acc ∈ expectedLoopAccesses a idx rem → acc.write = true := by
              intro idx rem; induction rem generalizing idx with
              | zero => intro h; simp [expectedLoopAccesses] at h
              | succ rem ih =>
                intro h; simp only [expectedLoopAccesses, List.mem_cons] at h
                rcases h with rfl | hrest
                · rfl
                · exact ih (idx + 1) hrest
            have := this 0 (128 / custodyGroups m a) hloop
            simp [this] at hwl
      unchanged := fun p hnw _ _ => by
        dsimp only [Contract.project]
        have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p := by
          intro h; apply hnw; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]
          unfold Within at h ⊢; omega
        have hnot_16 : ¬Within (a.out + 16) 8 p := fun h => hnw (hwithin_off16 p h)
        have hnot_8 : ¬Within (a.out + 8) 8 p := fun h => hnw (hwithin_off8 p h)
        rw [hf_out p hnot_mid, hs14_mem,
          store64Mem_outside _ (a.out + 16) _ hfit16 p hnot_16,
          store64Mem_outside _ (a.out + 8) _ hfit8 p hnot_8]
      rollback := fun hst _ _ => absurd hstatus hst
      noFailedEffects := fun hst => absurd hstatus hst
      calls := fun c hc => by dsimp only [Contract.project] at hc; rw [hcalls] at hc; cases hc
      stack := by
        dsimp only [Contract.project]
        exact stackUse_eq_zero_of_sp e evs hsp_all ▸ Nat.zero_le _
      steps := by
        dsimp only [Contract.project]; rw [hlen]; dsimp only [stepBound]; omega
      effects := rfl }

/-! ### Full Function Execution (`eval_fn`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ mf f evs,
      SailWalk e.canRead e.sail e.cpu mf f evs ∧
      evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
        expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      evs.length = expectedSteps (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  rcases hadm with ⟨⟨htb, heo, hview, hbd_full, hplaced_full, him_full, hwalk_full⟩, hadm_base⟩
  rcases hent with ⟨hfork, hcg_al, hcg_fit, hcfg_al, hcfg_fit, hout_al, hout_ge8, hout_fit, hap_cg, hap_cfg⟩
  have hbd : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hbd_full ▸ hadm_base.board
  have hboard0 := hbd.1
  have hram0 := hbd.2
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := hview ▸ hadm_base.view
  have hpl0 : CodePlaced e.base e.cpu.mem := hplaced_full ▸ hadm_base.placed
  have him0 : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true := him_full ▸ hadm_base.imageRead
  have hmem0 : e.cpu.mem = m := funext hadm_base.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0x00 := by rw [hadm_base.pc, heo]
  have hr10_0 : e.cpu.reg 10#5 = addr a.custodyGroup :=
    hadm_base.argRegs 0 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hr11_0 : e.cpu.reg 11#5 = addr a.config :=
    hadm_base.argRegs 1 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hr12_0 : e.cpu.reg 12#5 = addr a.out :=
    hadm_base.argRegs 2 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hra_even : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm_base.raEven
  have hfit_cfg_field : Fits (a.config + 296) 8 := by dsimp [Fits, configSize] at hcfg_fit ⊢; omega
  have hfit_out8 : Fits a.out 8 := by unfold Fits at hout_fit ⊢; omega
  have hwithin_cfg : ∀ p, Within (a.config + 296) 8 p → spec.readable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; left
    unfold Within at hp ⊢; dsimp only [configSize]; omega
  have hwithin_cg : ∀ p, Within a.custodyGroup 8 p → spec.readable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; left; exact hp
  have hwithin_out8 : ∀ p, Within a.out 8 p → spec.readable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; right; exact hp
  have hreads_ok3 : ∀ p, Within (a.config + 296) 8 p ∨ Within a.custodyGroup 8 p ∨ Within a.out 8 p →
      spec.readable m a p := by
    rintro p (h1 | h2 | h3)
    · exact hwithin_cfg p h1
    · exact hwithin_cg p h2
    · exact hwithin_out8 p h3
  have hcfg_add : e.cpu.reg 11#5 + (0x128#12 : BitVec 12).signExtend 64 = addr (a.config + 296) := by
    rw [hr11_0, show (0x128#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 296 from by decide,
      addr_add_nat a.config 296 (by unfold Fits at hfit_cfg_field; omega)]
  have hwin_cfg : RAMWindow (e.cpu.reg 11#5 + (0x128#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcfg_add]
    exact ramWindow_of_canRead8 hram0 _ hfit_cfg_field fun j hj =>
      hadm_base.readPerm _ (hwithin_cfg _ (addr_within_sub (by unfold Fits at hfit_cfg_field; omega) (off := 0) (by omega) hj))
  have hspan_cfg : canReadSpan e.canRead (e.cpu.reg 11#5 + (0x128#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hcfg_add]
    exact canReadSpan_8 _ fun j hj =>
      hadm_base.readPerm _ (hwithin_cfg _ (addr_within_sub (by unfold Fits at hfit_cfg_field; omega) (off := 0) (by omega) hj))
  have hal_cfg : (e.cpu.reg 11#5 + (0x128#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcfg_add]; dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, show (a.config + 296) % 2 ^ 64 = a.config + 296 from Nat.mod_eq_of_lt (by unfold Fits at hfit_cfg_field; omega)]; omega
  -- Step 0x00: ld t0 (x5), 0x128(a1 (x11))
  obtain ⟨m1, hm1, hbd1, hag1⟩ :=
    step_i_load8 e.sail e.cpu e.base 0x00 (by rw [bytes0_size_eq]; decide) (by decide)
      0x1285b283#32 rw_00 (by decide) 0x128#12 11#5 5#5 (dec_00 e.sail hboard0.bare) hboard0 hagree0 hpl0 him0 hpc0 hwin_cfg hal_cfg hspan_cfg
  let s1 := cpuStep e.cpu i00
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
    change (cpuAdvance e.cpu 4).pc = _; rw [cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := rfl
  have hs1_pl : CodePlaced e.base s1.mem := hpl0
  have hs1_r5 : s1.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a) := by
    change (cpuPut (cpuAdvance e.cpu 4) 5#5 (read64Mem e.cpu.mem _)).reg 5#5 = _
    rw [cpuPut_reg_eq _ (by decide), hcfg_add, hmem0, read64Mem_eq_ofNat_u64At m (a.config + 296) hfit_cfg_field]; rfl
  have hs1_ne5 : ∀ r, r ≠ 5#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
    · exact cpuPut_cpuAdvance_reg_ne _ _ h0 hr _
  -- Step 0x04: ld t1 (x6), 0(a0 (x10))
  have hcg_add : s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = addr a.custodyGroup := by
    rw [hs1_ne5 10#5 (by decide), hr10_0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hwin_cg : RAMWindow (s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcg_add]
    exact ramWindow_of_canRead8 hram0 _ hcg_fit fun j hj =>
      hadm_base.readPerm _ (hwithin_cg _ (addr_within_sub (by unfold Fits at hcg_fit; omega) (off := 0) (by omega) hj))
  have hspan_cg : canReadSpan e.canRead (s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hcg_add]
    exact canReadSpan_8 _ fun j hj =>
      hadm_base.readPerm _ (hwithin_cg _ (addr_within_sub (by unfold Fits at hcg_fit; omega) (off := 0) (by omega) hj))
  have hal_cg : (s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcg_add]; dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, show a.custodyGroup % 2 ^ 64 = a.custodyGroup from Nat.mod_eq_of_lt (by unfold Fits at hcg_fit; omega)]; omega
  obtain ⟨m2, hm2, hbd2, hag2⟩ :=
    step_i_load8 m1 s1 e.base 0x04 (by rw [bytes0_size_eq]; decide) (by decide)
      0x00053303#32 rw_04 (by decide) 0#12 10#5 6#5 (dec_04 m1 hbd1.bare) hbd1 hag1 hs1_pl him0 hs1_pc hwin_cg hal_cg hspan_cg
  let s2 := cpuStep s1 i04
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x08 := by
    change (cpuAdvance s1 4).pc = _; rw [cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = e.cpu.mem := rfl
  have hs2_pl : CodePlaced e.base s2.mem := hpl0
  have hs2_r6 : s2.reg 6#5 = BitVec.ofNat 64 (custodyGroupVal m a) := by
    change (cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem _)).reg 6#5 = _
    rw [cpuPut_reg_eq _ (by decide), hs1_mem, hcg_add, hmem0, read64Mem_eq_ofNat_u64At m a.custodyGroup hcg_fit]; rfl
  have hs2_ne6 : ∀ r, r ≠ 6#5 → s2.reg r = s1.reg r := fun r hr => by
    by_cases h0 : r = 0#5
    · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
    · exact cpuPut_cpuAdvance_reg_ne _ _ h0 hr _
  have hs2_r5 : s2.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a) := by
    rw [hs2_ne6 5#5 (by decide), hs1_r5]
  -- Step 0x08: bgeu t1 (x6), t0 (x5), +68 (-> 0x4c)
  obtain ⟨m3, hm3, hbd3, hag3⟩ :=
    step_i_bgeu m2 s2 e.base 0x08 (by rw [bytes0_size_eq]; decide) (by decide)
      0x04537263#32 rw_08 (by decide) 68#13 5#5 6#5 (by decide)
      (dec_08 m2 hbd2.bare) hbd2 hag2 hs2_pl him0 hs2_pc
  let s3 := cpuStep s2 i08
  have hs3_mem : s3.mem = e.cpu.mem := by
    simp only [s3, cpuStep, instBytes]; split
    · rw [cpuWithPc_mem, hs2_mem]
    · rw [cpuAdvance_mem, hs2_mem]
  have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hpl0
  have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => by
    simp only [s3, cpuStep, instBytes]; split
    · exact cpuWithPc_reg _ _ _
    · exact cpuAdvance_reg _ _ _
  have hacc0 : dataAccesses e.cpu i00 = [⟨false, addr (a.config + 296), 8⟩] := by
    change ([{ write := false, address := e.cpu.reg 11#5 + (0x128#12 : BitVec 12).signExtend 64, bytes := 8 }] : List DataAccess) = _; rw [hcfg_add]
  have hacc1 : dataAccesses s1 i04 = [⟨false, addr a.custodyGroup, 8⟩] := by
    change ([{ write := false, address := s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64, bytes := 8 }] : List DataAccess) = _; rw [hcg_add]
  have hacc2 : dataAccesses s2 i08 = [] := rfl
  have hcmp_nat : (s2.reg 5#5).toNat ≤ (s2.reg 6#5).toNat ↔ custodyGroups m a ≤ custodyGroupVal m a := by
    rw [hs2_r5, hs2_r6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (custodyGroups_lt m a), Nat.mod_eq_of_lt (custodyGroupVal_lt m a)]
  by_cases hlt : custodyGroupVal m a < custodyGroups m a
  · -- Branch: custodyGroupVal < custodyGroups
    have hge_f : ¬(s2.reg 5#5).toNat ≤ (s2.reg 6#5).toNat := by rw [hcmp_nat]; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0c := by
      simp only [s3, cpuStep, instBytes]; simp only [hge_f, ↓reduceIte, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    -- Step 0x0c: li t2 (x7), 0x80
    obtain ⟨m4, hm4, hbd4, hag4⟩ :=
      step_i_addi m3 s3 e.base 0x0c (by rw [bytes0_size_eq]; decide) (by decide)
        0x08000393#32 rw_0c (by decide) 0x080#12 0#5 7#5 (dec_0c m3 hbd3.bare) hbd3 hag3 hs3_pl him0 hs3_pc
    let s4 := cpuStep s3 i0c
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x10 := by
      change (cpuAdvance s3 4).pc = _; rw [cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = e.cpu.mem := by simp only [s4, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced e.base s4.mem := by rw [hs4_mem]; exact hpl0
    have hs4_r7 : s4.reg 7#5 = 128#64 := by
      simp only [s4, cpuStep, instBytes]
      have hr0 : s3.reg 0#5 = 0#64 := cpu_reg_zero _
      rw [cpuPut_reg_eq _ (by decide), hr0, BitVec.zero_add]; rfl
    have hs4_ne7 : ∀ r, r ≠ 7#5 → s4.reg r = s3.reg r := fun r hr => by
      by_cases h0 : r = 0#5
      · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
      · simp only [s4, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s3 4 h0 hr _
    have hs4_r5 : s4.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a) := by
      rw [hs4_ne7 5#5 (by decide), hs3_reg, hs2_r5]
    have hs4_r5_nz : s4.reg 5#5 ≠ 0#64 := by
      rw [hs4_r5]; intro h0; have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (custodyGroups_lt m a),
        show (0#64 : Addr).toNat = 0 from rfl] at ht; omega
    -- Step 0x10: divu t2 (x7), t2 (x7), t0 (x5)
    obtain ⟨m5, hm5, hbd5, hag5⟩ :=
      step_i_divu m4 s4 e.base 0x10 (by rw [bytes0_size_eq]; decide) (by decide)
        0x0253d3b3#32 rw_10 (by decide) 5#5 7#5 7#5 hs4_r5_nz (dec_10 m4 hbd4) hbd4 hag4 hs4_pl him0 hs4_pc
    let s5 := cpuStep s4 i10
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x14 := by
      change (cpuAdvance s4 4).pc = _; rw [cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = e.cpu.mem := by simp only [s5, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced e.base s5.mem := by rw [hs5_mem]; exact hpl0
    have hcols_lt64 : 128 / custodyGroups m a < 2 ^ 64 := by
      have := Nat.div_le_self 128 (custodyGroups m a); omega
    have hs5_r7 : s5.reg 7#5 = BitVec.ofNat 64 (128 / custodyGroups m a) := by
      simp only [s5, cpuStep, instBytes]
      rw [cpuPut_reg_eq _ (by decide)]
      simp only [hs4_r5_nz, ↓reduceIte]
      rw [hs4_r7, hs4_r5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 64), Nat.mod_eq_of_lt (custodyGroups_lt m a)]
    have hs5_ne7 : ∀ r, r ≠ 7#5 → s5.reg r = s4.reg r := fun r hr => by
      by_cases h0 : r = 0#5
      · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
      · simp only [s5, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s4 4 h0 hr _
    -- Step 0x14: ld t3 (x28), 0(a2 (x12))
    have hr12_5 : s5.reg 12#5 = addr a.out := by
      rw [hs5_ne7 12#5 (by decide), hs4_ne7 12#5 (by decide), hs3_reg,
        hs2_ne6 12#5 (by decide), hs1_ne5 12#5 (by decide), hr12_0]
    have hout_add : s5.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
      rw [hr12_5, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hwin_out : RAMWindow (s5.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
      rw [hout_add]
      exact ramWindow_of_canRead8 hram0 _ hfit_out8 fun j hj =>
        hadm_base.readPerm _ (hwithin_out8 _ (addr_within_sub (by unfold Fits at hfit_out8; omega) (off := 0) (by omega) hj))
    have hspan_out : canReadSpan e.canRead (s5.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [hout_add]
      exact canReadSpan_8 _ fun j hj =>
        hadm_base.readPerm _ (hwithin_out8 _ (addr_within_sub (by unfold Fits at hfit_out8; omega) (off := 0) (by omega) hj))
    have hal_out : (s5.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hout_add]; dsimp only [addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, show a.out % 2 ^ 64 = a.out from Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)]; omega
    obtain ⟨m6, hm6, hbd6, hag6⟩ :=
      step_i_load8 m5 s5 e.base 0x14 (by rw [bytes0_size_eq]; decide) (by decide)
        0x00063e03#32 rw_14 (by decide) 0#12 12#5 28#5 (dec_14 m5 hbd5.bare) hbd5 hag5 hs5_pl him0 hs5_pc hwin_out hal_out hspan_out
    let s6 := cpuStep s5 i14
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x18 := by
      change (cpuAdvance s5 4).pc = _; rw [cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_mem : s6.mem = e.cpu.mem := by simp only [s6, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced e.base s6.mem := by rw [hs6_mem]; exact hpl0
    have hs6_r28 : s6.reg 28#5 = BitVec.ofNat 64 (listSize m a.out) := by
      simp only [s6, cpuStep, instBytes]
      rw [cpuPut_reg_eq _ (by decide), hs5_mem, hout_add, hmem0, read64Mem_eq_ofNat_u64At m a.out hfit_out8]; rfl
    have hs6_ne28 : ∀ r, r ≠ 28#5 → s6.reg r = s5.reg r := fun r hr => by
      by_cases h0 : r = 0#5
      · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
      · simp only [s6, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s5 4 h0 hr _
    -- Step 0x18: c.li t4 (x29), 0x18
    obtain ⟨m7, hm7, hbd7, hag7⟩ :=
      step_c_li m6 s6 e.base 0x18 (by rw [bytes0_size_eq]; decide) (by decide)
        0x4ee1#16 rh_18 (by decide) 0x18#6 29#5 (dec_18 m6 hbd6.bare) hbd6 hag6 hs6_pl him0 hs6_pc
    let s7 := cpuStep s6 i18
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x1a := by
      change (cpuAdvance s6 2).pc = _; rw [cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs7_mem : s7.mem = e.cpu.mem := by simp only [s7, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced e.base s7.mem := by rw [hs7_mem]; exact hpl0
    have hs7_r29 : s7.reg 29#5 = 24#64 := by
      simp only [s7, cpuStep, instBytes]
      rw [cpuPut_reg_eq _ (by decide)]; rfl
    have hs7_ne29 : ∀ r, r ≠ 29#5 → s7.reg r = s6.reg r := fun r hr => by
      by_cases h0 : r = 0#5
      · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
      · simp only [s7, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s6 2 h0 hr _
    have hs7_r28 : s7.reg 28#5 = BitVec.ofNat 64 (listSize m a.out) := by
      rw [hs7_ne29 28#5 (by decide), hs6_r28]
    -- Step 0x1a: bltu t3 (x28), t4 (x29), +56 (-> 0x52)
    obtain ⟨m8, hm8, hbd8, hag8⟩ :=
      step_i_bltu m7 s7 e.base 0x1a (by rw [bytes0_size_eq]; decide) (by decide)
        0x03de6c63#32 rw_1a (by decide) 56#13 29#5 28#5 (by decide)
        (dec_1a m7 hbd7.bare) hbd7 hag7 hs7_pl him0 hs7_pc
    let s8 := cpuStep s7 i1a
    have hs8_mem : s8.mem = e.cpu.mem := by
      simp only [s8, cpuStep, instBytes]; split
      · rw [cpuWithPc_mem, hs7_mem]
      · rw [cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced e.base s8.mem := by rw [hs8_mem]; exact hpl0
    have hs8_reg : ∀ r, s8.reg r = s7.reg r := fun r => by
      simp only [s8, cpuStep, instBytes]; split
      · exact cpuWithPc_reg _ _ _
      · exact cpuAdvance_reg _ _ _
    have hacc3 : dataAccesses s2 i0c = [] := rfl
    have hacc4 : dataAccesses s3 i10 = [] := rfl
    have hacc5 : dataAccesses s5 i14 = [⟨false, addr a.out, 8⟩] := by
      change ([{ write := false, address := s5.reg 12#5 + (0#12 : BitVec 12).signExtend 64, bytes := 8 }] : List DataAccess) = _; rw [hout_add]
    have hacc6 : dataAccesses s6 i18 = [] := rfl
    have hacc7 : dataAccesses s7 i1a = [] := rfl
    have hls_lt : listSize m a.out < 2 ^ 64 := ComputeColumnsForCustodyGroup.u64At_lt m a.out
    have hlt24_iff : (s7.reg 28#5).toNat < (s7.reg 29#5).toNat ↔ listSize m a.out < 24 := by
      rw [hs7_r28, hs7_r29, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls_lt,
        show (24#64 : Addr).toNat = 24 from rfl]
    by_cases hlt24 : listSize m a.out < 24
    · -- Branch: listSize < 24 -> BUFFER_TOO_SMALL (10 steps)
      have hcond8 : (s7.reg 28#5).toNat < (s7.reg 29#5).toNat := hlt24_iff.mpr hlt24
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x52 := by
        simp only [s8, cpuStep, hcond8, ↓reduceIte, hs7_pc, BitVec.add_assoc]
        exact congrArg (fun off => e.base + off) (by decide)
      -- Step 0x52: c.li a0 (x10), 1
      obtain ⟨m9, hm9, hbd9, hag9⟩ :=
        step_c_li m8 s8 e.base 0x52 (by rw [bytes0_size_eq]; decide) (by decide)
          0x4505#16 rh_52 (by decide) 1#6 10#5 (dec_52 m8 hbd8.bare) hbd8 hag8 hs8_pl him0 hs8_pc
      let s9 := cpuStep s8 i52
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x54 := by
        change (cpuAdvance s8 2).pc = _; rw [cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_mem : s9.mem = e.cpu.mem := by simp only [s9, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs8_mem]
      have hs9_pl : CodePlaced e.base s9.mem := by rw [hs9_mem]; exact hpl0
      have hs9_r10 : s9.reg 10#5 = 1#64 := by
        simp only [s9, cpuStep, instBytes]; rw [cpuPut_reg_eq _ (by decide)]; rfl
      have hs9_ne10 : ∀ r, r ≠ 10#5 → s9.reg r = s8.reg r := fun r hr => by
        by_cases h0 : r = 0#5
        · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
        · simp only [s9, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s8 2 h0 hr _
      have hs9_r1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs9_ne10 1#5 (by decide), hs8_reg, hs7_ne29 1#5 (by decide), hs6_ne28 1#5 (by decide),
          hs5_ne7 1#5 (by decide), hs4_ne7 1#5 (by decide), hs3_reg, hs2_ne6 1#5 (by decide),
          hs1_ne5 1#5 (by decide)]
      -- Step 0x54: c.jr ra (x1)
      obtain ⟨mf, hmf, _, hagf⟩ :=
        step_c_jr_ra m9 s9 e.base 0x54 (by rw [bytes0_size_eq]; decide) (by decide)
          0x8082#16 rh_54 (by decide) (dec_4a m9 hbd9.bare) hbd9 hag9 hs9_pl him0 hs9_pc (by rw [hs9_r1]; exact hra_even)
      let f := cpuStep s9 i54
      have hf_pc : f.pc = e.cpu.reg 1#5 := by
        simp only [f, cpuStep]; rw [hs9_r1, mask1_eq_of_even _ hra_even]
      have hf_mem : f.mem = m := by simp only [f, cpuStep]; rw [cpuWithPc_mem, hs9_mem, hmem0]
      have hf_r10 : f.reg 10#5 = 1#64 := by simp only [f, cpuStep, cpuWithPc_reg]; exact hs9_r10
      have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        have ⟨_, _, h5, h6, h7, h10, h28, h29⟩ := lp64d_preserved_ne hr
        simp only [f, cpuStep, cpuWithPc_reg]
        rw [hs9_ne10 _ h10, hs8_reg, hs7_ne29 _ h29, hs6_ne28 _ h28, hs5_ne7 _ h7,
          hs4_ne7 _ h7, hs3_reg, hs2_ne6 _ h6, hs1_ne5 _ h5]
      let evs : List Event :=
        [{ pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := dataAccesses e.cpu i00, target := none },
         { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 i04, target := none },
         { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 i08, target := none },
         { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 i0c, target := none },
         { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 i10, target := none },
         { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccesses s5 i14, target := none },
         { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccesses s6 i18, target := none },
         { pc := s7.pc, sp := s7.reg 2#5, accesses := dataAccesses s7 i1a, target := none },
         { pc := s8.pc, sp := s8.reg 2#5, accesses := dataAccesses s8 i52, target := none },
         { pc := s9.pc, sp := s9.reg 2#5, accesses := dataAccesses s9 i54, target := none }]
      have hwalk : SailWalk e.canRead e.sail e.cpu mf f evs :=
        .step rfl hm1 rfl hag1
          (.step rfl hm2 rfl hag2
            (.step rfl hm3 rfl hag3
              (.step rfl hm4 rfl hag4
                (.step rfl hm5 rfl hag5
                  (.step rfl hm6 rfl hag6
                    (.step rfl hm7 rfl hag7
                      (.step rfl hm8 rfl hag8
                        (.step rfl hm9 rfl hag9
                          (.last rfl hmf rfl hagf)))))))))
      have hacc : evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
          expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
        have hacc3' : dataAccesses s3 i0c = [] := rfl
        have hacc4' : dataAccesses s4 i10 = [] := rfl
        have hacc8' : dataAccesses s8 i52 = [] := rfl
        have hacc9' : dataAccesses s9 i54 = [] := rfl
        simp [evs, hacc0, hacc1, hacc2, hacc3', hacc4', hacc5, hacc6, hacc7, hacc8', hacc9',
          expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
          show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega]
      have hcalls : Contract.calls e evs = [] := by simp [evs, Contract.calls]
      have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
        intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hs9_ne10 2#5 (by decide), hs8_reg, hs7_ne29 2#5 (by decide), hs6_ne28 2#5 (by decide),
            hs5_ne7 2#5 (by decide), hs4_ne7 2#5 (by decide), hs3_reg, hs2_ne6 2#5 (by decide),
            hs1_ne5 2#5 (by decide)]
      have hstatus : (Contract.project e f evs).status = Status.BUFFER_TOO_SMALL := by
        dsimp only [Contract.project]; exact congrArg BitVec.toNat hf_r10
      refine ⟨mf, f, evs, hwalk, hacc, hcalls, hsp_all, ?_, ?_, hf_pc, hf_pres⟩
      · simp [evs, expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24]
      · refine
          { result := (result_tooSmall hlt (by omega)).mpr hstatus
            writes := fun p hp => by
              dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
              simp [expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
                show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega] at hp
            reads := fun p hp => by
              dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
              simp only [expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
                show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega, ↓reduceIte, List.append_nil,
                List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
                List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with ⟨⟨acc, ⟨hacc_in, _⟩, hp_addr⟩, _⟩
              rcases hacc_in with rfl | rfl | rfl
              · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
                rcases hp_addr with ⟨j, hj, rfl⟩
                left; apply hreads_ok3; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
                unfold Fits at hfit_cfg_field
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega)]
                omega
              · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
                rcases hp_addr with ⟨j, hj, rfl⟩
                left; apply hreads_ok3; right; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
                unfold Fits at hcg_fit
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega)]
                omega
              · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
                rcases hp_addr with ⟨j, hj, rfl⟩
                left; apply hreads_ok3; right; right; unfold Within; dsimp only [addr, Lantern.Reference.addr]
                unfold Fits at hfit_out8
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega)]
                omega
            unchanged := fun p _ _ _ => by dsimp only [Contract.project]; rw [hf_mem]
            rollback := fun _ p hst => by cases hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by dsimp only [Contract.project] at hc; rw [hcalls] at hc; cases hc
            stack := by dsimp only [Contract.project]; exact stackUse_eq_zero_of_sp e evs hsp_all ▸ Nat.zero_le _
            steps := by dsimp only [Contract.project]; simp [evs, stepBound]; omega
            effects := rfl }
    · -- Branch: 24 ≤ listSize m a.out
      have hge24 : 24 ≤ listSize m a.out := Nat.le_of_not_lt hlt24
      have hcond8_f : ¬((s7.reg 28#5).toNat < (s7.reg 29#5).toNat) := by rw [hlt24_iff]; omega
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1e := by
        simp only [s8, cpuStep, instBytes]; simp only [hcond8_f, ↓reduceIte, cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      -- Step 0x1e: sub t3 (x28), t3 (x28), t4 (x29)
      obtain ⟨m9, hm9, hbd9, hag9⟩ :=
        step_i_sub m8 s8 e.base 0x1e (by rw [bytes0_size_eq]; decide) (by decide)
          0x41de0e33#32 rw_1e (by decide) 29#5 28#5 28#5 (dec_1e m8 hbd8.bare) hbd8 hag8 hs8_pl him0 hs8_pc
      let s9 := cpuStep s8 i1e
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x22 := by
        change (cpuAdvance s8 4).pc = _; rw [cpuAdvance_pc, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_mem : s9.mem = e.cpu.mem := by simp only [s9, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs8_mem]
      have hs9_pl : CodePlaced e.base s9.mem := by rw [hs9_mem]; exact hpl0
      have hs9_r28 : s9.reg 28#5 = BitVec.ofNat 64 (listSize m a.out - 24) := by
        simp only [s9, cpuStep, instBytes]
        rw [cpuPut_reg_eq _ (by decide), hs8_reg, hs8_reg, hs7_r28, hs7_r29]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hls_lt, show (24#64 : Addr).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega : listSize m a.out - 24 < 2 ^ 64)]
        omega
      have hs9_ne28 : ∀ r, r ≠ 28#5 → s9.reg r = s8.reg r := fun r hr => by
        by_cases h0 : r = 0#5
        · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
        · simp only [s9, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s8 4 h0 hr _
      -- Step 0x22: srli t3 (x28), t3 (x28), 3
      obtain ⟨m10, hm10, hbd10, hag10⟩ :=
        step_i_srli m9 s9 e.base 0x22 (by rw [bytes0_size_eq]; decide) (by decide)
          0x003e5e13#32 rw_22 (by decide) 3#6 28#5 28#5 (dec_22 m9 hbd9.bare) hbd9 hag9 hs9_pl him0 hs9_pc
      let s10 := cpuStep s9 i22
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x26 := by
        change (cpuAdvance s9 4).pc = _; rw [cpuAdvance_pc, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs10_mem : s10.mem = e.cpu.mem := by simp only [s10, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs9_mem]
      have hs10_pl : CodePlaced e.base s10.mem := by rw [hs10_mem]; exact hpl0
      have hs10_r28 : s10.reg 28#5 = BitVec.ofNat 64 ((listSize m a.out - 24) / 8) := by
        simp only [s10, cpuStep, instBytes]
        rw [cpuPut_reg_eq _ (by decide), hs9_r28]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : listSize m a.out - 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 6),
          Nat.mod_eq_of_lt (by omega : (listSize m a.out - 24) / 8 < 2 ^ 64),
          Nat.shiftRight_eq_div_pow]
      have hs10_ne28 : ∀ r, r ≠ 28#5 → s10.reg r = s9.reg r := fun r hr => by
        by_cases h0 : r = 0#5
        · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
        · simp only [s10, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s9 4 h0 hr _
      have hs10_r7 : s10.reg 7#5 = BitVec.ofNat 64 (128 / custodyGroups m a) := by
        rw [hs10_ne28 7#5 (by decide), hs9_ne28 7#5 (by decide), hs8_reg,
          hs7_ne29 7#5 (by decide), hs6_ne28 7#5 (by decide), hs5_r7]
      -- Step 0x26: bltu t3 (x28), t2 (x7), +44 (-> 0x52)
      obtain ⟨m11, hm11, hbd11, hag11⟩ :=
        step_i_bltu m10 s10 e.base 0x26 (by rw [bytes0_size_eq]; decide) (by decide)
          0x027e6663#32 rw_26 (by decide) 44#13 7#5 28#5 (by decide)
          (dec_26 m10 hbd10.bare) hbd10 hag10 hs10_pl him0 hs10_pc
      let s11 := cpuStep s10 i26
      have hs11_mem : s11.mem = e.cpu.mem := by
        simp only [s11, cpuStep, instBytes]; split
        · rw [cpuWithPc_mem, hs10_mem]
        · rw [cpuAdvance_mem, hs10_mem]
      have hs11_pl : CodePlaced e.base s11.mem := by rw [hs11_mem]; exact hpl0
      have hs11_reg : ∀ r, s11.reg r = s10.reg r := fun r => by
        simp only [s11, cpuStep, instBytes]; split
        · exact cpuWithPc_reg _ _ _
        · exact cpuAdvance_reg _ _ _
      have hcap_lt64 : (listSize m a.out - 24) / 8 < 2 ^ 64 := by omega
      have hcap_iff : (s10.reg 28#5).toNat < (s10.reg 7#5).toNat ↔
          listSize m a.out < 24 + 8 * (128 / custodyGroups m a) := by
        rw [hs10_r28, hs10_r7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcap_lt64, Nat.mod_eq_of_lt hcols_lt64]
        omega
      have hacc8' : dataAccesses s8 i1e = [] := rfl
      have hacc9' : dataAccesses s9 i22 = [] := rfl
      have hacc10' : dataAccesses s10 i26 = [] := rfl
      by_cases hsmall : listSize m a.out < 24 + 8 * (128 / custodyGroups m a)
      · -- Branch: 24 ≤ listSize < 24 + 8 * cols -> BUFFER_TOO_SMALL (13 steps)
        have hcond11 : (s10.reg 28#5).toNat < (s10.reg 7#5).toNat := hcap_iff.mpr hsmall
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x52 := by
          simp only [s11, cpuStep, hcond11, ↓reduceIte, hs10_pc, BitVec.add_assoc]
          exact congrArg (fun off => e.base + off) (by decide)
        -- Step 0x52: c.li a0 (x10), 1
        obtain ⟨m12, hm12, hbd12, hag12⟩ :=
          step_c_li m11 s11 e.base 0x52 (by rw [bytes0_size_eq]; decide) (by decide)
            0x4505#16 rh_52 (by decide) 1#6 10#5 (dec_52 m11 hbd11.bare) hbd11 hag11 hs11_pl him0 hs11_pc
        let s12 := cpuStep s11 i52
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x54 := by
          change (cpuAdvance s11 2).pc = _; rw [cpuAdvance_pc, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs12_mem : s12.mem = e.cpu.mem := by simp only [s12, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs11_mem]
        have hs12_pl : CodePlaced e.base s12.mem := by rw [hs12_mem]; exact hpl0
        have hs12_r10 : s12.reg 10#5 = 1#64 := by
          simp only [s12, cpuStep, instBytes]; rw [cpuPut_reg_eq _ (by decide)]; rfl
        have hs12_ne10 : ∀ r, r ≠ 10#5 → s12.reg r = s11.reg r := fun r hr => by
          by_cases h0 : r = 0#5
          · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
          · simp only [s12, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s11 2 h0 hr _
        have hs12_r1 : s12.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs12_ne10 1#5 (by decide), hs11_reg, hs10_ne28 1#5 (by decide), hs9_ne28 1#5 (by decide),
            hs8_reg, hs7_ne29 1#5 (by decide), hs6_ne28 1#5 (by decide), hs5_ne7 1#5 (by decide),
            hs4_ne7 1#5 (by decide), hs3_reg, hs2_ne6 1#5 (by decide), hs1_ne5 1#5 (by decide)]
        -- Step 0x54: c.jr ra (x1)
        obtain ⟨mf, hmf, _, hagf⟩ :=
          step_c_jr_ra m12 s12 e.base 0x54 (by rw [bytes0_size_eq]; decide) (by decide)
            0x8082#16 rh_54 (by decide) (dec_4a m12 hbd12.bare) hbd12 hag12 hs12_pl him0 hs12_pc (by rw [hs12_r1]; exact hra_even)
        let f := cpuStep s12 i54
        have hf_pc : f.pc = e.cpu.reg 1#5 := by
          simp only [f, cpuStep]; rw [hs12_r1, mask1_eq_of_even _ hra_even]
        have hf_mem : f.mem = m := by simp only [f, cpuStep]; rw [cpuWithPc_mem, hs12_mem, hmem0]
        have hf_r10 : f.reg 10#5 = 1#64 := by simp only [f, cpuStep, cpuWithPc_reg]; exact hs12_r10
        have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          have ⟨_, _, h5, h6, h7, h10, h28, h29⟩ := lp64d_preserved_ne hr
          simp only [f, cpuStep, cpuWithPc_reg]
          rw [hs12_ne10 _ h10, hs11_reg, hs10_ne28 _ h28, hs9_ne28 _ h28, hs8_reg, hs7_ne29 _ h29,
            hs6_ne28 _ h28, hs5_ne7 _ h7, hs4_ne7 _ h7, hs3_reg, hs2_ne6 _ h6, hs1_ne5 _ h5]
        let evs : List Event :=
          [{ pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := dataAccesses e.cpu i00, target := none },
           { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 i04, target := none },
           { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 i08, target := none },
           { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 i0c, target := none },
           { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 i10, target := none },
           { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccesses s5 i14, target := none },
           { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccesses s6 i18, target := none },
           { pc := s7.pc, sp := s7.reg 2#5, accesses := dataAccesses s7 i1a, target := none },
           { pc := s8.pc, sp := s8.reg 2#5, accesses := dataAccesses s8 i1e, target := none },
           { pc := s9.pc, sp := s9.reg 2#5, accesses := dataAccesses s9 i22, target := none },
           { pc := s10.pc, sp := s10.reg 2#5, accesses := dataAccesses s10 i26, target := none },
           { pc := s11.pc, sp := s11.reg 2#5, accesses := dataAccesses s11 i52, target := none },
           { pc := s12.pc, sp := s12.reg 2#5, accesses := dataAccesses s12 i54, target := none }]
        have hwalk : SailWalk e.canRead e.sail e.cpu mf f evs :=
          .step rfl hm1 rfl hag1
            (.step rfl hm2 rfl hag2
              (.step rfl hm3 rfl hag3
                (.step rfl hm4 rfl hag4
                  (.step rfl hm5 rfl hag5
                    (.step rfl hm6 rfl hag6
                      (.step rfl hm7 rfl hag7
                        (.step rfl hm8 rfl hag8
                          (.step rfl hm9 rfl hag9
                            (.step rfl hm10 rfl hag10
                              (.step rfl hm11 rfl hag11
                                (.step rfl hm12 rfl hag12
                                  (.last rfl hmf rfl hagf))))))))))))
        have hacc : evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
            expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
          have hacc3' : dataAccesses s3 i0c = [] := rfl
          have hacc4' : dataAccesses s4 i10 = [] := rfl
          have hacc11' : dataAccesses s11 i52 = [] := rfl
          have hacc12' : dataAccesses s12 i54 = [] := rfl
          simp [evs, hacc0, hacc1, hacc2, hacc3', hacc4', hacc5, hacc6, hacc7, hacc8', hacc9', hacc10',
            hacc11', hacc12', expectedReads, expectedWrites,
            show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall]
        have hcalls : Contract.calls e evs = [] := by simp [evs, Contract.calls]
        have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
          intro ev hev
          simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hs12_ne10 2#5 (by decide), hs11_reg, hs10_ne28 2#5 (by decide), hs9_ne28 2#5 (by decide),
              hs8_reg, hs7_ne29 2#5 (by decide), hs6_ne28 2#5 (by decide), hs5_ne7 2#5 (by decide),
              hs4_ne7 2#5 (by decide), hs3_reg, hs2_ne6 2#5 (by decide), hs1_ne5 2#5 (by decide)]
        have hstatus : (Contract.project e f evs).status = Status.BUFFER_TOO_SMALL := by
          dsimp only [Contract.project]; exact congrArg BitVec.toNat hf_r10
        refine ⟨mf, f, evs, hwalk, hacc, hcalls, hsp_all, ?_, ?_, hf_pc, hf_pres⟩
        · simp [evs, expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24, hsmall]
        · refine
            { result := (result_tooSmall hlt hsmall).mpr hstatus
              writes := fun p hp => by
                dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
                simp [expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall] at hp
              reads := fun p hp => by
                dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
                simp only [expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
                  hsmall, ↓reduceIte, List.append_nil, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                  List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with ⟨⟨acc, ⟨hacc_in, _⟩, hp_addr⟩, _⟩
                rcases hacc_in with rfl | rfl | rfl
                · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
                  rcases hp_addr with ⟨j, hj, rfl⟩
                  left; apply hreads_ok3; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
                  unfold Fits at hfit_cfg_field
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega)]
                  omega
                · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
                  rcases hp_addr with ⟨j, hj, rfl⟩
                  left; apply hreads_ok3; right; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
                  unfold Fits at hcg_fit
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega)]
                  omega
                · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
                  rcases hp_addr with ⟨j, hj, rfl⟩
                  left; apply hreads_ok3; right; right; unfold Within; dsimp only [addr, Lantern.Reference.addr]
                  unfold Fits at hfit_out8
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega)]
                  omega
              unchanged := fun p _ _ _ => by dsimp only [Contract.project]; rw [hf_mem]
              rollback := fun _ p hst => by cases hst
              noFailedEffects := fun _ => rfl
              calls := fun c hc => by dsimp only [Contract.project] at hc; rw [hcalls] at hc; cases hc
              stack := by dsimp only [Contract.project]; exact stackUse_eq_zero_of_sp e evs hsp_all ▸ Nat.zero_le _
              steps := by dsimp only [Contract.project]; simp [evs, stepBound]; omega
              effects := rfl }
      · -- Branch: 24 + 8 * cols ≤ listSize -> OK
        have hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out := Nat.le_of_not_lt hsmall
        have hcond11_f : ¬((s10.reg 28#5).toNat < (s10.reg 7#5).toNat) := by rw [hcap_iff]; omega
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x2a := by
          simp only [s11, cpuStep, instBytes]; simp only [hcond11_f, ↓reduceIte, cpuAdvance_pc, hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hfit8 : Fits (a.out + 8) 8 := by unfold Fits at hout_fit ⊢; omega
        have hfit16 : Fits (a.out + 16) 8 := by unfold Fits at hout_fit ⊢; omega
        have hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p := by
          intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]; unfold Within at hp ⊢; omega
        have hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
          intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]; unfold Within at hp ⊢; omega
        have hdata_apart : ∀ p, spec.writable m a p → ¬Within e.base.toNat fetchTextBytes p := by
          intro p hp hwin
          exact hadm_base.dataApart p hp (by change Within e.base.toNat e.textBytes p; rw [htb]; exact hwin)
        have hadd8 : s11.reg 12#5 + (8#12 : BitVec 12).signExtend 64 = addr (a.out + 8) := by
          rw [hs11_reg, hs10_ne28 12#5 (by decide), hs9_ne28 12#5 (by decide), hs8_reg,
            hs7_ne29 12#5 (by decide), hs6_ne28 12#5 (by decide), hr12_5,
            show (8#12 : BitVec 12).signExtend 64 = 8#64 from by decide,
            addr_add_nat a.out 8 (by unfold Fits at hfit8; omega)]
        have hwin8 : RAMWindow (s11.reg 12#5 + (8#12 : BitVec 12).signExtend 64) 8 := by
          rw [hadd8]
          exact ramWindow_of_canRead8 hram0 _ hfit8 fun j hj =>
            (hadm_base.writePerm _ (hwithin_off8 _ (addr_within_sub (by unfold Fits at hfit8; omega) (off := 0) (by omega) hj))).1
        have hal8 : (s11.reg 12#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [hadd8]; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; unfold Fits at hfit8; omega
        -- Step 0x2a: sd t4 (x29), 8(a2 (x12))
        obtain ⟨m12, hm12, hbd12, hag12⟩ :=
          step_i_store8 m11 s11 e.base 0x2a (by rw [bytes0_size_eq]; decide) (by decide)
            0x01d63423#32 rw_2a (by decide) 8#12 29#5 12#5 (dec_2a m11 hbd11.bare) hbd11 hag11 hs11_pl him0 hs11_pc hwin8 hal8
        let s12 := cpuStep s11 i2a
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x2e := by
          change (cpuAdvance s11 4).pc = _; rw [cpuAdvance_pc, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs12_mem : s12.mem = store64Mem m (addr (a.out + 8)) 24#64 := by
          change store64Mem s11.mem (s11.reg 12#5 + (8#12 : BitVec 12).signExtend 64) (s11.reg 29#5) = _
          rw [hadd8, hs11_reg, hs10_ne28 29#5 (by decide), hs9_ne28 29#5 (by decide), hs8_reg,
            hs7_r29, hs11_mem, hmem0]
        have hs12_pl : CodePlaced e.base s12.mem := by
          rw [hs12_mem]
          exact codePlaced_store64 (hmem0 ▸ hpl0) (a.out + 8) 24#64 (fun q hq hw => hdata_apart q (hwithin_off8 q hw) hq) hfit8
        have hs12_reg : ∀ r, s12.reg r = s11.reg r := fun _ => by simp only [s12, cpuStep, instBytes]; exact cpuAdvance_withMem_reg _ _ _ _
        -- Step 0x2e: sd t2 (x7), 16(a2 (x12))
        have hadd16 : s12.reg 12#5 + (16#12 : BitVec 12).signExtend 64 = addr (a.out + 16) := by
          rw [hs12_reg, hs11_reg, hs10_ne28 12#5 (by decide), hs9_ne28 12#5 (by decide), hs8_reg,
            hs7_ne29 12#5 (by decide), hs6_ne28 12#5 (by decide), hr12_5,
            show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide,
            addr_add_nat a.out 16 (by unfold Fits at hfit16; omega)]
        have hwin16 : RAMWindow (s12.reg 12#5 + (16#12 : BitVec 12).signExtend 64) 8 := by
          rw [hadd16]
          exact ramWindow_of_canRead8 hram0 _ hfit16 fun j hj =>
            (hadm_base.writePerm _ (hwithin_off16 _ (addr_within_sub (by unfold Fits at hfit16; omega) (off := 0) (by omega) hj))).1
        have hal16 : (s12.reg 12#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [hadd16]; simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; unfold Fits at hfit16; omega
        obtain ⟨m13, hm13, hbd13, hag13⟩ :=
          step_i_store8 m12 s12 e.base 0x2e (by rw [bytes0_size_eq]; decide) (by decide)
            0x00763823#32 rw_2e (by decide) 16#12 7#5 12#5 (dec_2e m12 hbd12.bare) hbd12 hag12 hs12_pl him0 hs12_pc hwin16 hal16
        let s13 := cpuStep s12 i2e
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x32 := by
          change (cpuAdvance s12 4).pc = _; rw [cpuAdvance_pc, hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs13_mem : s13.mem = store64Mem (store64Mem m (addr (a.out + 8)) 24#64)
            (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a)) := by
          change store64Mem s12.mem (s12.reg 12#5 + (16#12 : BitVec 12).signExtend 64) (s12.reg 7#5) = _
          rw [hadd16, hs12_reg, hs11_reg, hs10_r7, hs12_mem]
        have hs13_pl : CodePlaced e.base s13.mem := by
          rw [hs13_mem]
          exact codePlaced_store64 (by rw [← hs12_mem]; exact hs12_pl) (a.out + 16) _ (fun q hq hw => hdata_apart q (hwithin_off16 q hw) hq) hfit16
        have hs13_reg : ∀ r, s13.reg r = s12.reg r := fun _ => by simp only [s13, cpuStep, instBytes]; exact cpuAdvance_withMem_reg _ _ _ _
        -- Step 0x32: addi t3 (x28), a2 (x12), 0x18
        obtain ⟨m14, hm14, hbd14, hag14⟩ :=
          step_i_addi m13 s13 e.base 0x32 (by rw [bytes0_size_eq]; decide) (by decide)
            0x01860e13#32 rw_32 (by decide) 0x018#12 12#5 28#5 (dec_32 m13 hbd13.bare) hbd13 hag13 hs13_pl him0 hs13_pc
        let s14 := cpuStep s13 i32
        have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 0x36 := by
          change (cpuAdvance s13 4).pc = _; rw [cpuAdvance_pc, hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs14_mem : s14.mem = s13.mem := by simp only [s14, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem]
        have hs14_pl : CodePlaced e.base s14.mem := by rw [hs14_mem]; exact hs13_pl
        have hs14_r28 : s14.reg 28#5 = addr (a.out + 24) := by
          simp only [s14, cpuStep, instBytes]
          rw [cpuPut_reg_eq _ (by decide), hs13_reg, hs12_reg, hs11_reg, hs10_ne28 12#5 (by decide),
            hs9_ne28 12#5 (by decide), hs8_reg, hs7_ne29 12#5 (by decide), hs6_ne28 12#5 (by decide), hr12_5,
            show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from by decide]
          dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
        have hs14_ne28 : ∀ r, r ≠ 28#5 → s14.reg r = s13.reg r := fun r hr => by
          by_cases h0 : r = 0#5
          · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
          · simp only [s14, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s13 4 h0 hr _
        have hs14_r7 : s14.reg 7#5 = BitVec.ofNat 64 (128 / custodyGroups m a) := by
          rw [hs14_ne28 7#5 (by decide), hs13_reg, hs12_reg, hs11_reg, hs10_r7]
        -- Step 0x36: beqz t2 (x7), +18 (-> 0x48)
        obtain ⟨m15, hm15, hbd15, hag15⟩ :=
          step_i_beq m14 s14 e.base 0x36 (by rw [bytes0_size_eq]; decide) (by decide)
            0x00038963#32 rw_36 (by decide) 18#13 0#5 7#5 (by decide)
            (dec_36 m14 hbd14.bare) hbd14 hag14 hs14_pl him0 hs14_pc
        let s15 := cpuStep s14 i36
        have hs15_mem : s15.mem = s13.mem := by
          simp only [s15, cpuStep, instBytes]; split
          · rw [cpuWithPc_mem, hs14_mem]
          · rw [cpuAdvance_mem, hs14_mem]
        have hs15_pl : CodePlaced e.base s15.mem := by rw [hs15_mem]; exact hs13_pl
        have hs15_reg : ∀ r, s15.reg r = s14.reg r := fun r => by
          simp only [s15, cpuStep, instBytes]; split
          · exact cpuWithPc_reg _ _ _
          · exact cpuAdvance_reg _ _ _
        have hacc11' : dataAccesses s11 i2a = [⟨true, addr (a.out + 8), 8⟩] := by
          change ([{ write := true, address := s11.reg 12#5 + (8#12 : BitVec 12).signExtend 64, bytes := 8 }] : List DataAccess) = _; rw [hadd8]
        have hacc12' : dataAccesses s12 i2e = [⟨true, addr (a.out + 16), 8⟩] := by
          change ([{ write := true, address := s12.reg 12#5 + (16#12 : BitVec 12).signExtend 64, bytes := 8 }] : List DataAccess) = _; rw [hadd16]
        have hacc13' : dataAccesses s13 i32 = [] := rfl
        have hacc14' : dataAccesses s14 i36 = [] := rfl
        let pre : List Event :=
          [{ pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := dataAccesses e.cpu i00, target := none },
           { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 i04, target := none },
           { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 i08, target := none },
           { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 i0c, target := none },
           { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 i10, target := none },
           { pc := s5.pc, sp := s5.reg 2#5, accesses := dataAccesses s5 i14, target := none },
           { pc := s6.pc, sp := s6.reg 2#5, accesses := dataAccesses s6 i18, target := none },
           { pc := s7.pc, sp := s7.reg 2#5, accesses := dataAccesses s7 i1a, target := none },
           { pc := s8.pc, sp := s8.reg 2#5, accesses := dataAccesses s8 i1e, target := none },
           { pc := s9.pc, sp := s9.reg 2#5, accesses := dataAccesses s9 i22, target := none },
           { pc := s10.pc, sp := s10.reg 2#5, accesses := dataAccesses s10 i26, target := none },
           { pc := s11.pc, sp := s11.reg 2#5, accesses := dataAccesses s11 i2a, target := none },
           { pc := s12.pc, sp := s12.reg 2#5, accesses := dataAccesses s12 i2e, target := none },
           { pc := s13.pc, sp := s13.reg 2#5, accesses := dataAccesses s13 i32, target := none },
           { pc := s14.pc, sp := s14.reg 2#5, accesses := dataAccesses s14 i36, target := none }]
        have hexit48 : ∃ (mf : SailMachine) (f : CPU) (tail : List Event),
            SailWalk e.canRead m15 s15 mf f tail ∧
            tail.length = 2 + 5 * (128 / custodyGroups m a) ∧
            tail.flatMap Event.accesses = expectedLoopAccesses a 0 (128 / custodyGroups m a) ∧
            Contract.calls e tail = [] ∧
            (∀ ev ∈ tail, ev.sp = e.cpu.reg 2#5) ∧
            f.pc = e.cpu.reg 1#5 ∧
            f.reg 10#5 = 0#64 ∧
            (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
            (∀ p, ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p → f.mem p = s13.mem p) ∧
            (∀ j : Fin (128 / custodyGroups m a), readLE f.mem (a.out + 24 + 8 * j.val) 8 =
              custodyGroups m a * j.val + custodyGroupVal m a) := by
          have hs14_r0 : s14.reg 0#5 = 0#64 := cpu_reg_zero _
          by_cases hcols0 : 128 / custodyGroups m a = 0
          · have hz : s14.reg 7#5 = s14.reg 0#5 := by rw [hs14_r7, hs14_r0, hcols0]
            have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 0x48 := by
              simp only [s15, cpuStep, hz, ↓reduceIte, hs14_pc, BitVec.add_assoc]
              exact congrArg (fun off => e.base + off) (by decide)
            -- Step 0x48: c.li a0 (x10), 0
            obtain ⟨m16, hm16, hbd16, hag16⟩ :=
              step_c_li m15 s15 e.base 0x48 (by rw [bytes0_size_eq]; decide) (by decide)
                0x4501#16 rh_48 (by decide) 0#6 10#5 (dec_48 m15 hbd15.bare) hbd15 hag15 hs15_pl him0 hs15_pc
            let s16 := cpuStep s15 i48
            have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 0x4a := by
              change (cpuAdvance s15 2).pc = _; rw [cpuAdvance_pc, hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hs16_mem : s16.mem = s13.mem := by simp only [s16, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs15_mem]
            have hs16_pl : CodePlaced e.base s16.mem := by rw [hs16_mem]; exact hs13_pl
            have hs16_r10 : s16.reg 10#5 = 0#64 := by
              simp only [s16, cpuStep, instBytes]; rw [cpuPut_reg_eq _ (by decide)]; rfl
            have hs16_ne10 : ∀ r, r ≠ 10#5 → s16.reg r = s15.reg r := fun r hr => by
              by_cases h0 : r = 0#5
              · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
              · simp only [s16, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s15 2 h0 hr _
            have hs16_r1 : s16.reg 1#5 = e.cpu.reg 1#5 := by
              rw [hs16_ne10 1#5 (by decide), hs15_reg, hs14_ne28 1#5 (by decide), hs13_reg, hs12_reg,
                hs11_reg, hs10_ne28 1#5 (by decide), hs9_ne28 1#5 (by decide), hs8_reg,
                hs7_ne29 1#5 (by decide), hs6_ne28 1#5 (by decide), hs5_ne7 1#5 (by decide),
                hs4_ne7 1#5 (by decide), hs3_reg, hs2_ne6 1#5 (by decide), hs1_ne5 1#5 (by decide)]
            -- Step 0x4a: c.jr ra (x1)
            obtain ⟨mf, hmf, _, hagf⟩ :=
              step_c_jr_ra m16 s16 e.base 0x4a (by rw [bytes0_size_eq]; decide) (by decide)
                0x8082#16 rh_4a (by decide) (dec_4a m16 hbd16.bare) hbd16 hag16 hs16_pl him0 hs16_pc (by rw [hs16_r1]; exact hra_even)
            let f := cpuStep s16 i4a
            have hf_pc : f.pc = e.cpu.reg 1#5 := by
              simp only [f, cpuStep]; rw [hs16_r1, mask1_eq_of_even _ hra_even]
            have hf_mem : f.mem = s13.mem := by simp only [f, cpuStep]; rw [cpuWithPc_mem, hs16_mem]
            have hf_r10 : f.reg 10#5 = 0#64 := by simp only [f, cpuStep, cpuWithPc_reg]; exact hs16_r10
            have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr
              have ⟨_, _, h5, h6, h7, h10, h28, h29⟩ := lp64d_preserved_ne hr
              simp only [f, cpuStep, cpuWithPc_reg]
              rw [hs16_ne10 _ h10, hs15_reg, hs14_ne28 _ h28, hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 _ h28, hs9_ne28 _ h28, hs8_reg, hs7_ne29 _ h29, hs6_ne28 _ h28,
                hs5_ne7 _ h7, hs4_ne7 _ h7, hs3_reg, hs2_ne6 _ h6, hs1_ne5 _ h5]
            let tail : List Event :=
              [{ pc := s15.pc, sp := s15.reg 2#5, accesses := dataAccesses s15 i48, target := none },
               { pc := s16.pc, sp := s16.reg 2#5, accesses := dataAccesses s16 i4a, target := none }]
            have hwalk_t : SailWalk e.canRead m15 s15 mf f tail :=
              .step rfl hm16 rfl hag16 (.last rfl hmf rfl hagf)
            refine ⟨mf, f, tail, hwalk_t, by simp [tail, hcols0], ?_, by simp [tail, Contract.calls],
              ?_, hf_pc, hf_r10, hf_pres, fun _ _ => congrFun hf_mem _, fun j => by exfalso; have := j.isLt; omega⟩
            · have ha15 : dataAccesses s15 i48 = [] := rfl
              have ha16 : dataAccesses s16 i4a = [] := rfl
              simp [tail, ha15, ha16, hcols0, expectedLoopAccesses]
            · intro ev hev
              simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with rfl | rfl <;>
                simp [hs16_ne10 2#5 (by decide), hs15_reg, hs14_ne28 2#5 (by decide), hs13_reg, hs12_reg,
                  hs11_reg, hs10_ne28 2#5 (by decide), hs9_ne28 2#5 (by decide), hs8_reg,
                  hs7_ne29 2#5 (by decide), hs6_ne28 2#5 (by decide), hs5_ne7 2#5 (by decide),
                  hs4_ne7 2#5 (by decide), hs3_reg, hs2_ne6 2#5 (by decide), hs1_ne5 2#5 (by decide)]
          · have hcols_pos : 0 < 128 / custodyGroups m a := Nat.pos_of_ne_zero hcols0
            have hnz : s14.reg 7#5 ≠ s14.reg 0#5 := by
              rw [hs14_r7, hs14_r0]; intro h0; have ht := congrArg BitVec.toNat h0
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt64,
                show (0#64 : Addr).toNat = 0 from rfl] at ht; omega
            have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 0x3a := by
              simp only [s15, cpuStep, instBytes]; simp only [hnz, ↓reduceIte, cpuAdvance_pc, hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hs15_r1 : s15.reg 1#5 = e.cpu.reg 1#5 := by
              rw [hs15_reg, hs14_ne28 1#5 (by decide), hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 1#5 (by decide), hs9_ne28 1#5 (by decide), hs8_reg,
                hs7_ne29 1#5 (by decide), hs6_ne28 1#5 (by decide), hs5_ne7 1#5 (by decide),
                hs4_ne7 1#5 (by decide), hs3_reg, hs2_ne6 1#5 (by decide), hs1_ne5 1#5 (by decide)]
            have hs15_r2 : s15.reg 2#5 = e.cpu.reg 2#5 := by
              rw [hs15_reg, hs14_ne28 2#5 (by decide), hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 2#5 (by decide), hs9_ne28 2#5 (by decide), hs8_reg,
                hs7_ne29 2#5 (by decide), hs6_ne28 2#5 (by decide), hs5_ne7 2#5 (by decide),
                hs4_ne7 2#5 (by decide), hs3_reg, hs2_ne6 2#5 (by decide), hs1_ne5 2#5 (by decide)]
            have hs15_r5 : s15.reg 5#5 = BitVec.ofNat 64 (custodyGroups m a) := by
              rw [hs15_reg, hs14_ne28 5#5 (by decide), hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 5#5 (by decide), hs9_ne28 5#5 (by decide), hs8_reg,
                hs7_ne29 5#5 (by decide), hs6_ne28 5#5 (by decide), hs5_ne7 5#5 (by decide), hs4_r5]
            have hs15_r6 : s15.reg 6#5 = BitVec.ofNat 64 (custodyGroups m a * 0 + custodyGroupVal m a) := by
              rw [hs15_reg, hs14_ne28 6#5 (by decide), hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 6#5 (by decide), hs9_ne28 6#5 (by decide), hs8_reg,
                hs7_ne29 6#5 (by decide), hs6_ne28 6#5 (by decide), hs5_ne7 6#5 (by decide),
                hs4_ne7 6#5 (by decide), hs3_reg, hs2_r6, Nat.mul_zero, Nat.zero_add]
            have hs15_r7 : s15.reg 7#5 = BitVec.ofNat 64 (128 / custodyGroups m a) := by
              rw [hs15_reg, hs14_r7]
            have hs15_r28 : s15.reg 28#5 = addr (a.out + 24 + 8 * 0) := by
              rw [hs15_reg, hs14_r28, Nat.mul_zero, Nat.add_zero]
            have hs15_pres : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
              intro r hr
              have ⟨_, _, h5, h6, h7, _, h28, h29⟩ := lp64d_preserved_ne hr
              rw [hs15_reg, hs14_ne28 _ h28, hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 _ h28, hs9_ne28 _ h28, hs8_reg, hs7_ne29 _ h29, hs6_ne28 _ h28,
                hs5_ne7 _ h7, hs4_ne7 _ h7, hs3_reg, hs2_ne6 _ h6, hs1_ne5 _ h5]
            obtain ⟨mf, f, tail, hwalk_t, hlen_t, hacc_t, hcalls_t, hsp_t, hf_pc, hf_r10, hf_pres, hf_mem, hf_vals⟩ :=
              run_loop e m a hlt hlarge hout_fit hout_al hram0 him0 hdata_apart hadm_base.writePerm
                rfl hra_even (128 / custodyGroups m a) 0 m15 s15 hcols_pos (Nat.zero_add _)
                hbd15 hag15 hs15_pl hs15_pc hs15_r1 hs15_r2 hs15_r5 hs15_r6 hs15_r7 hs15_r28 hs15_pres
            refine ⟨mf, f, tail, hwalk_t, by rw [hlen_t, Nat.add_comm], by simpa using hacc_t, hcalls_t, hsp_t,
              hf_pc, hf_r10, hf_pres, ?_, ?_⟩
            · intro p hp; rw [hf_mem p (by simpa using hp), hs15_mem]
            · intro j; simpa using hf_vals j
        obtain ⟨mf, f, tail, hwalk_t, hlen_t, hacc_t, hcalls_t, hsp_t, hf_pc, hf_r10, hf_pres, hf_mem, hf_vals⟩ := hexit48
        have hwalk : SailWalk e.canRead e.sail e.cpu mf f (pre ++ tail) :=
          .step rfl hm1 rfl hag1
            (.step rfl hm2 rfl hag2
              (.step rfl hm3 rfl hag3
                (.step rfl hm4 rfl hag4
                  (.step rfl hm5 rfl hag5
                    (.step rfl hm6 rfl hag6
                      (.step rfl hm7 rfl hag7
                        (.step rfl hm8 rfl hag8
                          (.step rfl hm9 rfl hag9
                            (.step rfl hm10 rfl hag10
                              (.step rfl hm11 rfl hag11
                                (.step rfl hm12 rfl hag12
                                  (.step rfl hm13 rfl hag13
                                    (.step rfl hm14 rfl hag14
                                      (.step rfl hm15 rfl hag15 hwalk_t))))))))))))))
        have hacc : (pre ++ tail).flatMap Event.accesses =
            expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
            expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
          have hacc3' : dataAccesses s3 i0c = [] := rfl
          have hacc4' : dataAccesses s4 i10 = [] := rfl
          rw [List.flatMap_append, hacc_t]
          simp [pre, hacc0, hacc1, hacc2, hacc3', hacc4', hacc5, hacc6, hacc7, hacc8', hacc9', hacc10',
            hacc11', hacc12', hacc13', hacc14', expectedReads, expectedWrites,
            show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall]
        have hcalls : Contract.calls e (pre ++ tail) = [] := by
          unfold Contract.calls at hcalls_t ⊢; rw [List.filterMap_append, hcalls_t]; rfl
        have hsp_all : ∀ ev ∈ pre ++ tail, ev.sp = e.cpu.reg 2#5 := by
          intro ev hev
          rw [List.mem_append] at hev
          rcases hev with hpre | htl
          · simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hpre
            rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hs14_ne28 2#5 (by decide), hs13_reg, hs12_reg, hs11_reg,
                hs10_ne28 2#5 (by decide), hs9_ne28 2#5 (by decide), hs8_reg,
                hs7_ne29 2#5 (by decide), hs6_ne28 2#5 (by decide), hs5_ne7 2#5 (by decide),
                hs4_ne7 2#5 (by decide), hs3_reg, hs2_ne6 2#5 (by decide), hs1_ne5 2#5 (by decide)]
          · exact hsp_t ev htl
        have hlen : (pre ++ tail).length = 17 + 5 * (128 / custodyGroups m a) := by
          rw [List.length_append, hlen_t]; simp [pre]; omega
        have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f (pre ++ tail)) :=
          eval_ok_guarantee e m a hfit_cfg_field hcg_fit hfit_out8 hfit8 hfit16 hout_fit
            hwithin_off8 hwithin_off16 hlt hlarge hcols_lt64 hreads_ok3 f s13.mem (pre ++ tail)
            hs13_mem hf_r10 hf_mem hf_vals hacc hcalls hsp_all hlen
        refine ⟨mf, f, pre ++ tail, hwalk, hacc, hcalls, hsp_all, ?_, hguar, hf_pc, hf_pres⟩
        · rw [hlen]; simp [expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24, hsmall]
  · -- Branch: custodyGroups ≤ custodyGroupVal -> INVALID_CUSTODY_GROUP (5 steps)
    have hge : custodyGroups m a ≤ custodyGroupVal m a := Nat.le_of_not_lt hlt
    have hcond3 : (s2.reg 5#5).toNat ≤ (s2.reg 6#5).toNat := hcmp_nat.mpr hge
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x4c := by
      simp only [s3, cpuStep, hcond3, ↓reduceIte, hs2_pc, BitVec.add_assoc]
      exact congrArg (fun off => e.base + off) (by decide)
    -- Step 0x4c: li a0 (x10), 42
    obtain ⟨m4, hm4, hbd4, hag4⟩ :=
      step_i_addi m3 s3 e.base 0x4c (by rw [bytes0_size_eq]; decide) (by decide)
        0x02a00513#32 rw_4c (by decide) 0x02a#12 0#5 10#5 (dec_4c m3 hbd3.bare) hbd3 hag3 hs3_pl him0 hs3_pc
    let s4 := cpuStep s3 i4c
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x50 := by
      change (cpuAdvance s3 4).pc = _; rw [cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = e.cpu.mem := by simp only [s4, cpuStep, instBytes]; rw [cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced e.base s4.mem := by rw [hs4_mem]; exact hpl0
    have hs4_r10 : s4.reg 10#5 = 42#64 := by
      simp only [s4, cpuStep, instBytes]
      have hr0 : s3.reg 0#5 = 0#64 := cpu_reg_zero _
      rw [cpuPut_reg_eq _ (by decide), hr0, BitVec.zero_add]; rfl
    have hs4_ne10 : ∀ r, r ≠ 10#5 → s4.reg r = s3.reg r := fun r hr => by
      by_cases h0 : r = 0#5
      · subst h0; rw [cpu_reg_zero, cpu_reg_zero]
      · simp only [s4, cpuStep, instBytes]; exact cpuPut_cpuAdvance_reg_ne s3 4 h0 hr _
    have hs4_r1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_ne10 1#5 (by decide), hs3_reg, hs2_ne6 1#5 (by decide), hs1_ne5 1#5 (by decide)]
    -- Step 0x50: c.jr ra (x1)
    obtain ⟨mf, hmf, _, hagf⟩ :=
      step_c_jr_ra m4 s4 e.base 0x50 (by rw [bytes0_size_eq]; decide) (by decide)
        0x8082#16 rh_50 (by decide) (dec_4a m4 hbd4.bare) hbd4 hag4 hs4_pl him0 hs4_pc (by rw [hs4_r1]; exact hra_even)
    let f := cpuStep s4 i50
    have hf_pc : f.pc = e.cpu.reg 1#5 := by
      simp only [f, cpuStep]; rw [hs4_r1, mask1_eq_of_even _ hra_even]
    have hf_mem : f.mem = m := by simp only [f, cpuStep]; rw [cpuWithPc_mem, hs4_mem, hmem0]
    have hf_r10 : f.reg 10#5 = 42#64 := by simp only [f, cpuStep, cpuWithPc_reg]; exact hs4_r10
    have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have ⟨_, _, h5, h6, _, h10, _, _⟩ := lp64d_preserved_ne hr
      simp only [f, cpuStep, cpuWithPc_reg]
      rw [hs4_ne10 _ h10, hs3_reg, hs2_ne6 _ h6, hs1_ne5 _ h5]
    let evs : List Event :=
      [{ pc := e.cpu.pc, sp := e.cpu.reg 2#5, accesses := dataAccesses e.cpu i00, target := none },
       { pc := s1.pc, sp := s1.reg 2#5, accesses := dataAccesses s1 i04, target := none },
       { pc := s2.pc, sp := s2.reg 2#5, accesses := dataAccesses s2 i08, target := none },
       { pc := s3.pc, sp := s3.reg 2#5, accesses := dataAccesses s3 i4c, target := none },
       { pc := s4.pc, sp := s4.reg 2#5, accesses := dataAccesses s4 i50, target := none }]
    have hwalk : SailWalk e.canRead e.sail e.cpu mf f evs :=
      .step rfl hm1 rfl hag1
        (.step rfl hm2 rfl hag2
          (.step rfl hm3 rfl hag3
            (.step rfl hm4 rfl hag4
              (.last rfl hmf rfl hagf))))
    have hacc : evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
        expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
      have ha3 : dataAccesses s3 i4c = [] := rfl
      have ha4 : dataAccesses s4 i50 = [] := rfl
      simp [evs, hacc0, hacc1, hacc2, ha3, ha4, expectedReads, expectedWrites, hge]
    have hcalls : Contract.calls e evs = [] := by simp [evs, Contract.calls]
    have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [hs4_ne10 2#5 (by decide), hs3_reg, hs2_ne6 2#5 (by decide), hs1_ne5 2#5 (by decide)]
    have hstatus : (Contract.project e f evs).status = Status.INVALID_CUSTODY_GROUP := by
      dsimp only [Contract.project]; exact congrArg BitVec.toNat hf_r10
    refine ⟨mf, f, evs, hwalk, hacc, hcalls, hsp_all, ?_, ?_, hf_pc, hf_pres⟩
    · simp [evs, expectedSteps, hge]
    · refine
        { result := (result_invalid hge).mpr hstatus
          writes := fun p hp => by
            dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
            simp [expectedReads, expectedWrites, hge] at hp
          reads := fun p hp => by
            dsimp only [Contract.project, Contract.dataBytes] at hp; rw [hacc] at hp
            simp only [expectedReads, expectedWrites, hge, ↓reduceIte, List.append_nil,
              List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
              List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with ⟨⟨acc, ⟨hacc_in, _⟩, hp_addr⟩, _⟩
            rcases hacc_in with rfl | rfl
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
              rcases hp_addr with ⟨j, hj, rfl⟩
              left; apply hreads_ok3; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
              unfold Fits at hfit_cfg_field
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega)]
              omega
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
              rcases hp_addr with ⟨j, hj, rfl⟩
              left; apply hreads_ok3; right; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
              unfold Fits at hcg_fit
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega)]
              omega
          unchanged := fun p _ _ _ => by dsimp only [Contract.project]; rw [hf_mem]
          rollback := fun _ p hst => by cases hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [Contract.project] at hc; rw [hcalls] at hc; cases hc
          stack := by dsimp only [Contract.project]; exact stackUse_eq_zero_of_sp e evs hsp_all ▸ Nat.zero_le _
          steps := by dsimp only [Contract.project]; simp [evs, stepBound]; omega
          effects := rfl }

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨mf, f, evs, hwalk, _, _, _, _, hguar, hpc, hpres⟩ := eval_fn e m a hent hadm
  have hwf : e.execRun = SailWalk e.canRead := hadm.1.2.2.2.2.2.2
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, by simpa [hwf] using hwalk, rfl⟩⟩, ?_⟩
  intro ⟨mf', f'⟩ r' ⟨evs', hwalk', hproj⟩
  rw [hwf] at hwalk'
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, ⟨hpc, hpres⟩⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a ⟨mf₁, f₁⟩ ⟨mf₂, f₂⟩ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨mf1, f1', evs1, hwalk1, hacc1, hcalls1, _, hlen1, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨mf2, f2', evs2, hwalk2, hacc2, hcalls2, _, hlen2, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  rw [hadm1.1.2.2.2.2.2.2] at hwalk1'
  rw [hadm2.1.2.2.2.2.2.2] at hwalk2'
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  have hcg_eq : custodyGroupVal m₁ a = custodyGroupVal m₂ a := by
    unfold custodyGroupVal u64At
    apply readLE_eq_of_agree
    intro k hk
    have hr : spec.readable m₁ a (addr (a.custodyGroup + k)) := by
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; left
      unfold Within; dsimp only [addr, Lantern.Reference.addr]
      have hfit := hent1.2.2.1; unfold Fits at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hmem_agree _ hr id
  have hcfg_eq : custodyGroups m₁ a = custodyGroups m₂ a := by
    unfold custodyGroups u64At
    apply readLE_eq_of_agree
    intro k hk
    have hr : spec.readable m₁ a (addr (a.config + numberOfCustodyGroupsOffset + k)) := by
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; left
      unfold Within numberOfCustodyGroupsOffset configSize; dsimp only [addr, Lantern.Reference.addr]
      have hfit := hent1.2.2.2.2.1; unfold Fits configSize at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hmem_agree _ hr id
  have hsz_eq : listSize m₁ a.out = listSize m₂ a.out := by
    unfold listSize u64At
    apply readLE_eq_of_agree
    intro k hk
    have hr : spec.readable m₁ a (addr (a.out + k)) := by
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; right
      unfold Within; dsimp only [addr, Lantern.Reference.addr]
      have hout_fit := hent1.2.2.2.2.2.2.2.1; unfold Fits at hout_fit
      have hout_ge8 := hent1.2.2.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hmem_agree _ hr id
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hcg_eq, hcfg_eq, hsz_eq]
  have hpf : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  have hreads : (Contract.project e₁ f1' evs1).reads = (Contract.project e₂ f2' evs2).reads := by
    dsimp only [Contract.project]
    rw [dataBytes_eq_filter e₁ false evs1, dataBytes_eq_filter e₂ false evs2, hacc_eq, hpf]
  have hwrites : (Contract.project e₁ f1' evs1).writes = (Contract.project e₂ f2' evs2).writes := by
    dsimp only [Contract.project]
    rw [dataBytes_eq_filter e₁ true evs1, dataBytes_eq_filter e₂ true evs2, hacc_eq, hpf]
  have hcalls : (Contract.project e₁ f1' evs1).calls = (Contract.project e₂ f2' evs2).calls := by
    dsimp only [Contract.project]; rw [hcalls1, hcalls2]
  have hsteps : (Contract.project e₁ f1' evs1).steps = (Contract.project e₂ f2' evs2).steps := by
    dsimp only [Contract.project]; rw [hlen1, hlen2, hcg_eq, hcfg_eq, hsz_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

/-! ### Non-Vacuity Witness -/

namespace Witness

private def wArgs : Args :=
  { preset := .mainnet
    fork := .fulu
    custodyGroup := 0x80010000
    config := 0x80020000
    out := 0x80030000 }

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80008000#64

private def wCanRead (a : Addr) (n : Nat) : Bool :=
  (0x80001000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80001058) ||
  (0x80010000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80010008) ||
  (0x80020000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80020000 + configSize) ||
  (0x80030000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80030008)

private def wCanWrite (a : Addr) (n : Nat) : Bool :=
  0x80030000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80030008

private def wRefMem (p : Addr) : BitVec 8 :=
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001056 then
    rawByte (p.toNat - 0x80001000)
  else if p.toNat = 0x80030000 then 8#8
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (rawByte n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  (insertZeros (insertZeros (insertZeros (insertZeros (insertCode {} 0x80001000 86) 0x80001056 2)
    0x80010000 8) 0x80020000 configSize) 0x80030000 8).insert 0x80030000 8#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (rawByte (k - base)) else m[k]?
  | 0, k => by
    simp only [insertCode]; split
    · omega
    · rfl
  | n + 1, k => by
    rw [insertCode, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n = k
    · subst heq; simp [show base ≤ base + n ∧ base + n < base + (n + 1) by omega]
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
    simp only [insertZeros]; split
    · omega
    · rfl
  | n + 1, k => by
    rw [insertZeros, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n = k
    · subst heq; simp [show base ≤ base + n ∧ base + n < base + (n + 1) by omega]
    · have hne : (base + n == k) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [insertZeros_get m base n k]
      by_cases hk : base ≤ k ∧ k < base + n
      · simp [hk, show base ≤ k ∧ k < base + (n + 1) by omega]
      · simp [hk, show ¬(base ≤ k ∧ k < base + (n + 1)) by omega]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem[p.toNat]? = some (wRefMem p) := by
  dsimp only [wInitMem]
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases hp0 : p.toNat = 0x80030000
  · simp [hp0, wRefMem]
  · have hne : (0x80030000 == p.toNat) = false := beq_false_of_ne (Ne.symm hp0)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertCode_get]
    simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with ((hc | hcg) | hcfg) | hout
    · by_cases h86 : p.toNat < 0x80001056
      · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) := by omega
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize) := by unfold configSize; omega
        have h3 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010008) := by omega
        have h4 : ¬(0x80001056 ≤ p.toNat ∧ p.toNat < 0x80001058) := by omega
        have h5 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001056 := by omega
        simp [h1, h2, h3, h4, h5, wRefMem]
      · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) := by omega
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize) := by unfold configSize; omega
        have h3 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010008) := by omega
        have h4 : 0x80001056 ≤ p.toNat ∧ p.toNat < 0x80001058 := by omega
        have h5 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001056) := by omega
        simp [h1, h2, h3, h4, h5, wRefMem, hp0]
    · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) := by omega
      have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize) := by unfold configSize; omega
      have h3 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010008 := by omega
      have h4 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001056) := by omega
      simp [h1, h2, h3, h4, wRefMem, hp0]
    · have h1 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) := by unfold configSize at *; omega
      have h2 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize := by omega
      have h3 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001056) := by omega
      simp [h1, h2, h3, wRefMem, hp0]
    · have h1 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008 := by omega
      have h2 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001056) := by omega
      simp [h1, h2, wRefMem, hp0]

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.custodyGroup
  | 11#5 => addr wArgs.config
  | 12#5 => addr wArgs.out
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
    textBytes := 88
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
    placed := CodePlaced wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

private theorem w_listSize : listSize wRefMem wArgs.out = 8 := by
  unfold listSize u64At readLE byteAt wRefMem wArgs; dsimp only [addr, Lantern.Reference.addr]
  decide

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · have hls : listSize Witness.wRefMem Witness.wArgs.out = 8 := Witness.w_listSize
    refine ⟨Or.inl rfl, by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
      by decide, by rw [hls]; decide, by rw [hls]; unfold Fits; decide,
      by rw [hls]; unfold Apart; decide,
      by rw [hls]; unfold Apart configSize; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨Witness.wSail_board, fun q hq => by
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow configSize at *
          omega⟩
        view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = rawByte i
          have hhi : i < 86 := hi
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
          rw [fetchTextBytes_eq] at hq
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
          | 2 => rfl
          | n + 3 => exfalso; revert hi; simp [argsList, ComputeColumnsForCustodyGroup.argsList]
        argFit := fun x hx => by
          simp only [argsList, ComputeColumnsForCustodyGroup.argsList, Witness.wArgs,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, Witness.wSp,
            CPU.reg, spec, ComputeColumnsForCustodyGroup.spec, readable, writable,
            Within, Witness.wArgs, Contract.image, Witness.wBase, configSize] at hp ⊢
          rw [show listSize Witness.wRefMem 0x80030000 = 8 from Witness.w_listSize]
          have : (0x80008000#64 : Addr).toNat = 0x80008000 := by decide
          have : (0x80001000#64 : Addr).toNat = 0x80001000 := by decide
          omega
        dataApart := fun p hp => by
          simp only [spec, ComputeColumnsForCustodyGroup.spec, writable, Within,
            Witness.wArgs, Contract.image, Witness.wEnv, Witness.wBase] at hp ⊢
          rw [show listSize Witness.wRefMem 0x80030000 = 8 from Witness.w_listSize] at hp
          have : (0x80001000#64 : Addr).toNat = 0x80001000 := by decide
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, Witness.wSp,
            CPU.reg] at hp
          have : (0x80008000#64 : Addr).toNat = 0x80008000 := by decide
          omega
        readPerm := fun p hp => by
          simp only [spec, ComputeColumnsForCustodyGroup.spec, readable, Within,
            Witness.wArgs, Witness.wEnv, Witness.wCanRead,
            Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
          dsimp only [configSize] at hp ⊢
          omega
        writePerm := fun p hp => by
          simp only [spec, ComputeColumnsForCustodyGroup.spec, writable, Within,
            Witness.wArgs, Witness.wEnv, Witness.wCanRead, Witness.wCanWrite,
            Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
          rw [show listSize Witness.wRefMem 0x80030000 = 8 from Witness.w_listSize] at hp
          exact ⟨by omega, by omega⟩ }

end Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group

namespace Lantern.RISCV64.lantern_compute_columns_for_custody_group

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeColumnsForCustodyGroup.Args :=
  Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeColumnsForCustodyGroup.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group.stepBound

theorem equal :
    Lantern.Reference.ComputeColumnsForCustodyGroup.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group.equal

theorem publicTrace :
    Lantern.Reference.ComputeColumnsForCustodyGroup.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeColumnsForCustodyGroup.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compute_columns_for_custody_group.nonVacuity

end Lantern.RISCV64.lantern_compute_columns_for_custody_group

end
