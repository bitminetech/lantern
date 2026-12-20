import LanternReference.GetRandaoMix
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_randao_mixImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_get_randao_mix` (`<fork>.o`, phase0..gloas × 2 presets)
over the pinned `LeanRV64D` Sail model, reusing `LanternProofs.RISCV64.Helpers` and
`LanternProofs.RISCV64.SailDataHelpers` and covering all 7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_get_randao_mix

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_randao_mix
open Lantern.Reference
open Lantern.Reference.GetRandaoMix
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetRandaoMix.spec

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  match a.preset with
  | .mainnet => 19
  | .minimal => 18

/-! ## Preset Code Images & Concrete Decodes -/

def presetRawBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 60
  | .minimal => 58

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch at `0x38` (`minimal` ends at 58). -/
def fetchTextBytes (_ : Preset) : Nat := 60

def tailOff : Preset → Nat
  | .mainnet => 24
  | .minimal => 22

def rawByte (p : Preset) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (presetRawBytes p)[i]!.toNat

private abbrev rawHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawByte p (off + 1)).append (rawByte p off)

private abbrev rawWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawByte p (off + 3)).append (rawByte p (off + 2))).append
    (rawByte p (off + 1))).append (rawByte p off)

private theorem reloc_and_sizes :
    relocations0 = [] ∧ relocations1 = [] ∧ bytes0.size = 60 ∧ bytes1.size = 58 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem th_00 (p : Preset) : rawHalf p 0 = 0x6194#16 := by cases p <;> decide
private theorem mh_02 : rawHalf .mainnet 2 = 0x6741#16 := by decide
private theorem mh_04 : rawHalf .mainnet 4 = 0x177d#16 := by decide
private theorem mh_06 : rawHalf .mainnet 6 = 0x8ef9#16 := by decide
private theorem mw_08 : rawWord .mainnet 8 = 0x000808b7#32 := by decide
private theorem mw_12 : rawWord .mainnet 12 = 0x14888893#32 := by decide
private theorem mw_16 : rawWord .mainnet 16 = 0x01150733#32 := by decide
private theorem mh_20 : rawHalf .mainnet 20 = 0x0696#16 := by decide
private theorem mh_22 : rawHalf .mainnet 22 = 0x9736#16 := by decide

private theorem nw_02 : rawWord .minimal 2 = 0x03f00713#32 := by decide
private theorem nh_06 : rawHalf .minimal 6 = 0x8ef9#16 := by decide
private theorem nh_08 : rawHalf .minimal 8 = 0x6885#16 := by decide
private theorem nw_10 : rawWord .minimal 10 = 0x14888893#32 := by decide
private theorem nw_14 : rawWord .minimal 14 = 0x01150733#32 := by decide
private theorem nh_18 : rawHalf .minimal 18 = 0x0696#16 := by decide
private theorem nh_20 : rawHalf .minimal 20 = 0x9736#16 := by decide

private theorem tw_00 (p : Preset) : rawWord p (tailOff p + 0)  = 0x00073803#32 := by cases p <;> decide
private theorem tw_04 (p : Preset) : rawWord p (tailOff p + 4)  = 0x00873883#32 := by cases p <;> decide
private theorem tw_08 (p : Preset) : rawWord p (tailOff p + 8)  = 0x01063023#32 := by cases p <;> decide
private theorem tw_12 (p : Preset) : rawWord p (tailOff p + 12) = 0x01163423#32 := by cases p <;> decide
private theorem tw_16 (p : Preset) : rawWord p (tailOff p + 16) = 0x01073803#32 := by cases p <;> decide
private theorem tw_20 (p : Preset) : rawWord p (tailOff p + 20) = 0x01873883#32 := by cases p <;> decide
private theorem tw_24 (p : Preset) : rawWord p (tailOff p + 24) = 0x01063823#32 := by cases p <;> decide
private theorem tw_28 (p : Preset) : rawWord p (tailOff p + 28) = 0x01163c23#32 := by cases p <;> decide
private theorem th_32 (p : Preset) : rawHalf p (tailOff p + 32) = 0x4501#16 := by cases p <;> decide
private theorem th_34 (p : Preset) : rawHalf p (tailOff p + 34) = 0x8082#16 := by cases p <;> decide

private abbrev iCldEpoch : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev imClui10  : instruction := .Make_instruction_C (.C_LUI (0x10#6, .Regidx 14#5))
private abbrev imCaddiM1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 14#5))
private abbrev inAddi3f  : instruction := .Make_instruction_I (.ITYPE (0x03f#12, .Regidx 0#5, .Regidx 14#5, .ADDI))
private abbrev iCand     : instruction := .Make_instruction_C (.C_AND (.Cregidx 5#3, .Cregidx 6#3))
private abbrev imLui80   : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev inClui1   : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi148  : instruction := .Make_instruction_I (.ITYPE (0x148#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iAddA4    : instruction := .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 10#5, .Regidx 14#5, .ADD))
private abbrev iCslli5   : instruction := .Make_instruction_C (.C_SLLI (5#6, .Regidx 13#5))
private abbrev iCaddSrc  : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 13#5))

private abbrev it0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 14#5, .Regidx 16#5, false, 8))
private abbrev it1 : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 14#5, .Regidx 17#5, false, 8))
private abbrev it2 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))
private abbrev it3 : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8))
private abbrev it4 : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 14#5, .Regidx 16#5, false, 8))
private abbrev it5 : instruction := .Make_instruction_L (.LOAD (24#12, .Regidx 14#5, .Regidx 17#5, false, 8))
private abbrev it6 : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8))
private abbrev it7 : instruction := .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8))
private abbrev it8 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev it9 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_CldEpoch (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6194#16).run m = .ok iCldEpoch m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_imClui10 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6741#16).run m = .ok imClui10 m := by
  have hne : (regidx.Regidx 14#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

private theorem dec_imCaddiM1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x177d#16).run m = .ok imCaddiM1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_inAddi3f (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x03f00713#32).run m = .ok inAddi3f m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iCand (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8ef9#16).run m = .ok iCand m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_imLui80 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x000808b7#32).run m = .ok imLui80 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_inClui1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6885#16).run m = .ok inClui1 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddi148 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x14888893#32).run m = .ok iAddi148 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddA4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01150733#32).run m = .ok iAddA4 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iCslli5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x0696#16).run m = .ok iCslli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iCaddSrc (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x9736#16).run m = .ok iCaddSrc m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00073803#32).run m = .ok it0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00873883#32).run m = .ok it1 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063023#32).run m = .ok it2 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01163423#32).run m = .ok it3 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01073803#32).run m = .ok it4 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01873883#32).run m = .ok it5 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it6 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063823#32).run m = .ok it6 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it7 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01163c23#32).run m = .ok it7 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok it8 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_it9 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok it9 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Transitions & `GenericSailWalk` -/

def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = rawByte p i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 14#5, 8⟩]
  | .Make_instruction_L (.LOAD (8#12, .Regidx 14#5, .Regidx 17#5, false, 8)) =>
      [⟨false, s.reg 14#5 + 8#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5, 8⟩]
  | .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5 + 8#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 14#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (24#12, .Regidx 14#5, .Regidx 17#5, false, 8)) =>
      [⟨false, s.reg 14#5 + 24#64, 8⟩]
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5 + 16#64, 8⟩]
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5 + 24#64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LUI (0x10#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 0x10000#64
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xffffffffffffffff#64)
  | .Make_instruction_I (.ITYPE (0x03f#12, .Regidx 0#5, .Regidx 14#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 0#5 + 0x3f#64)
  | .Make_instruction_C (.C_AND (.Cregidx 5#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& s.reg 14#5)
  | .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x80000#64
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (0x148#12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x148#64)
  | .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 10#5, .Regidx 14#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 10#5 + s.reg 17#5)
  | .Make_instruction_C (.C_SLLI (5#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 5)
  | .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 13#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5))
  | .Make_instruction_L (.LOAD (8#12, .Regidx 14#5, .Regidx 17#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 14#5 + 8#64))
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 17#5) }
  | .Make_instruction_L (.LOAD (16#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5 + 16#64))
  | .Make_instruction_L (.LOAD (24#12, .Regidx 14#5, .Regidx 17#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 14#5 + 24#64))
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 16#64) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 24#64) (s.reg 17#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_iCldEpoch (s : CPU) : cpuStep s iCldEpoch = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_imClui10 (s : CPU) : cpuStep s imClui10 = cpuPut (cpuAdvance s 2) 14#5 0x10000#64 := rfl
private theorem cpuStep_imCaddiM1 (s : CPU) : cpuStep s imCaddiM1 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_inAddi3f (s : CPU) : cpuStep s inAddi3f = cpuPut (cpuAdvance s 4) 14#5 (s.reg 0#5 + 0x3f#64) := rfl
private theorem cpuStep_iCand (s : CPU) : cpuStep s iCand = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& s.reg 14#5) := rfl
private theorem cpuStep_imLui80 (s : CPU) : cpuStep s imLui80 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_inClui1 (s : CPU) : cpuStep s inClui1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_iAddi148 (s : CPU) : cpuStep s iAddi148 = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x148#64) := rfl
private theorem cpuStep_iAddA4 (s : CPU) : cpuStep s iAddA4 = cpuPut (cpuAdvance s 4) 14#5 (s.reg 10#5 + s.reg 17#5) := rfl
private theorem cpuStep_iCslli5 (s : CPU) : cpuStep s iCslli5 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 5) := rfl
private theorem cpuStep_iCaddSrc (s : CPU) : cpuStep s iCaddSrc = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 13#5) := rfl
private theorem cpuStep_it0 (s : CPU) : cpuStep s it0 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5)) := rfl
private theorem cpuStep_it1 (s : CPU) : cpuStep s it1 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 14#5 + 8#64)) := rfl
private theorem cpuStep_it2 (s : CPU) : cpuStep s it2 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) } := rfl
private theorem cpuStep_it3 (s : CPU) : cpuStep s it3 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 17#5) } := rfl
private theorem cpuStep_it4 (s : CPU) : cpuStep s it4 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5 + 16#64)) := rfl
private theorem cpuStep_it5 (s : CPU) : cpuStep s it5 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 14#5 + 24#64)) := rfl
private theorem cpuStep_it6 (s : CPU) : cpuStep s it6 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 16#64) (s.reg 16#5) } := rfl
private theorem cpuStep_it7 (s : CPU) : cpuStep s it7 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 24#64) (s.reg 17#5) } := rfl
private theorem cpuStep_it8 (s : CPU) : cpuStep s it8 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_it9 (s : CPU) : cpuStep s it9 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = presetTextBytes p ∧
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

/-! ## Address, Memory, Fetch, and BitVec Helpers -/

private theorem mix_bounds (p : Preset) :
    randaoMixesOffset p + 32 * epochsPerHistoricalVector p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem bv64_and_mask_mod (n k : Nat) (_hn : n < 2 ^ 64) (hk : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow]
  have hpow : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  by_cases hik : i < k
  · have htb : (2 ^ k - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
    simp [hik, htb]
  · have htb : (2 ^ k - 1).testBit i = false := by
      rw [Nat.testBit_two_pow_sub_one]; simp [hik]
    simp [hik, htb]

private theorem read64Mem_extractLsb_byte (mem : Lantern.Reference.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (read64Mem mem (addr s)).extractLsb' (8 * j) 8 = mem (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [read64Mem, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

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
    readValue mem (base + BitVec.ofNat 64 off) 2 = rawHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]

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
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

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

private theorem pc_align4_false {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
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

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_iCldEpoch {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (ha11 : s.reg 11#5 = addr a.epoch)
    (hfit_e : Fits a.epoch 8) (hal_e : a.epoch % 8 = 0)
    (hwin_e : RAMWindow (addr a.epoch) 8)
    (hspan_e : canReadSpan canRead (addr a.epoch) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldEpoch) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldEpoch) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6194#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_00 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldEpoch).run next = .ok (.ExecuteAs exp) next := rfl
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.epoch := by rw [hadd, ha11]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega : a.epoch < 2 ^ 64), hal_e]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 11#5))) := by
    exact hadd ▸ execute_LOAD8_RAM next s 11#5 13#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_e) hal_a (hea ▸ hspan_e)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldEpoch exp 13#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6194#16 hread2 (by decide) iCldEpoch (dec_CldEpoch m hboard.bare) hret, hb', hag'⟩

private theorem step_imClui10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2) :
    ∃ m', stepScalar.run m = .ok (some imClui10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imClui10) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6741#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans mh_02
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_U (.UTYPE ((0x10#6).signExtend 20, .Regidx 14#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported imClui10).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 14#5 0x10000#64) := by
    simpa [exp, show (((0x10#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x10000#64 from rfl] using
      exec_UTYPE_LUI next ((0x10#6).signExtend 20) 14#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 imClui10 exp 14#5 0x10000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6741#16 hread2 (by decide) imClui10 (dec_imClui10 m hboard.bare) hret, hb', hag'⟩

private theorem step_imCaddiM1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some imCaddiM1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imCaddiM1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x177d#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans mh_04
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x3f#6).signExtend 12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported imCaddiM1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 0xffffffffffffffff#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') ((0x3f#6).signExtend 12) 14#5 14#5 .ADDI
    simpa [exp, show (((0x3f#6 : BitVec 6).signExtend 12).signExtend 64) = 0xffffffffffffffff#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 imCaddiM1 exp 14#5 (s.reg 14#5 + 0xffffffffffffffff#64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x177d#16 hread2 (by decide) imCaddiM1 (dec_imCaddiM1 m hboard.bare) hret, hb', hag'⟩

private theorem step_inAddi3f {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2) :
    ∃ m', stepScalar.run m = .ok (some inAddi3f) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inAddi3f) := by
  have hread4 : readValue s.mem s.pc 4 = 0x03f00713#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_02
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
  have hexec : (executeSupported inAddi3f).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 0#5 + 0x3f#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x03f#12 0#5 14#5 .ADDI
    simpa [inAddi3f, show (0x03f#12 : BitVec 12).signExtend 64 = 0x3f#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inAddi3f 14#5 (s.reg 0#5 + 0x3f#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x03f00713#32 hread4 hnrvc inAddi3f (dec_inAddi3f m hboard.bare) hret, hb', hag'⟩

private theorem step_iCand {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some iCand) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCand) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8ef9#16 := by
    rw [hpc]; cases p
    · exact (code_readValue_2 hpl (by decide)).trans mh_06
    · exact (code_readValue_2 hpl (by decide)).trans nh_06
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, .AND))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCand).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 &&& s.reg 14#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 14#5 13#5 13#5 .AND
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCand exp 13#5 (s.reg 13#5 &&& s.reg 14#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8ef9#16 hread2 (by decide) iCand (dec_iCand m hboard.bare) hret, hb', hag'⟩

private theorem step_imLui80 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some imLui80) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imLui80) := by
  have hread4 : readValue s.mem s.pc 4 = 0x000808b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans mw_08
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
  have hexec : (executeSupported imLui80).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x80000#64) := by
    simpa [imLui80, show ((0x00080#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x80000#64 from rfl] using
      exec_UTYPE_LUI next 0x00080#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 imLui80 17#5 0x80000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x000808b7#32 hread4 hnrvc imLui80 (dec_imLui80 m hboard.bare) hret, hb', hag'⟩

private theorem step_inClui1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some inClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inClui1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans nh_08
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_U (.UTYPE ((1#6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inClui1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, show (((1#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x1000#64 from rfl] using
      exec_UTYPE_LUI next ((1#6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 inClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) inClui1 (dec_inClui1 m hboard.bare) hret, hb', hag'⟩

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

private def offAddi148 : Preset → Nat | .mainnet => 12 | .minimal => 10
private def offAddA4   : Preset → Nat | .mainnet => 16 | .minimal => 14
private def offCslli5  : Preset → Nat | .mainnet => 20 | .minimal => 18
private def offCaddSrc : Preset → Nat | .mainnet => 22 | .minimal => 20

private theorem step_iAddi148 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (offAddi148 p)) :
    ∃ m', stepScalar.run m = .ok (some iAddi148) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi148) := by
  have hle4 : offAddi148 p + 4 ≤ presetTextBytes p := by cases p <;> decide
  have hle2 : offAddi148 p + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hleF4 : offAddi148 p + 4 ≤ fetchTextBytes p := by cases p <;> decide
  have hleF2a : offAddi148 p + 2 ≤ fetchTextBytes p := by cases p <;> decide
  have hleF2b : offAddi148 p + 2 + 2 ≤ fetchTextBytes p := by cases p <;> decide
  have hev : offAddi148 p % 2 = 0 := by cases p <;> decide
  have hlt : offAddi148 p < fetchTextBytes p := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x14888893#32 := by
    rw [hpc]
    cases hp' : p
    · exact (code_readValue_4 (hp' ▸ hpl) (hp' ▸ hle4)).trans mw_12
    · exact (code_readValue_4 (hp' ▸ hpl) (hp' ▸ hle4)).trans nw_10
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl hle2, rawHalf_eq_rawWord_lo]
    cases hp' : p
    · rw [offAddi148, mw_12]; decide
    · rw [offAddi148, nw_10]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hleF4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 hlt
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF2a
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hleF2b
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iAddi148).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + 0x148#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x148#12 17#5 17#5 .ADDI
    simpa [iAddi148, show (0x148#12 : BitVec 12).signExtend 64 = 0x148#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddi148 17#5 (s.reg 17#5 + 0x148#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x14888893#32 hread4 hnrvc iAddi148 (dec_iAddi148 m hboard.bare) hret, hb', hag'⟩

private theorem step_iAddA4 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (offAddA4 p)) :
    ∃ m', stepScalar.run m = .ok (some iAddA4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddA4) := by
  have hle4 : offAddA4 p + 4 ≤ presetTextBytes p := by cases p <;> decide
  have hle2 : offAddA4 p + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hleF4 : offAddA4 p + 4 ≤ fetchTextBytes p := by cases p <;> decide
  have hleF2a : offAddA4 p + 2 ≤ fetchTextBytes p := by cases p <;> decide
  have hleF2b : offAddA4 p + 2 + 2 ≤ fetchTextBytes p := by cases p <;> decide
  have hev : offAddA4 p % 2 = 0 := by cases p <;> decide
  have hlt : offAddA4 p < fetchTextBytes p := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x01150733#32 := by
    rw [hpc]
    cases hp' : p
    · exact (code_readValue_4 (hp' ▸ hpl) (hp' ▸ hle4)).trans mw_16
    · exact (code_readValue_4 (hp' ▸ hpl) (hp' ▸ hle4)).trans nw_14
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl hle2, rawHalf_eq_rawWord_lo]
    cases hp' : p
    · rw [offAddA4, mw_16]; decide
    · rw [offAddA4, nw_14]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hleF4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 hlt
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF2a
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 hleF2b
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iAddA4).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 10#5 + s.reg 17#5)) := by
    simpa [iAddA4] using exec_RTYPE next s (hagree.regs.next pc') 17#5 10#5 14#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddA4 14#5 (s.reg 10#5 + s.reg 17#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x01150733#32 hread4 hnrvc iAddA4 (dec_iAddA4 m hboard.bare) hret, hb', hag'⟩

private theorem step_iCslli5 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (offCslli5 p)) :
    ∃ m', stepScalar.run m = .ok (some iCslli5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCslli5) := by
  have hle2 : offCslli5 p + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hleF2 : offCslli5 p + 2 ≤ fetchTextBytes p := by cases p <;> decide
  have hev : offCslli5 p % 2 = 0 := by cases p <;> decide
  have hlt : offCslli5 p < fetchTextBytes p := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x0696#16 := by
    rw [hpc]
    cases hp' : p
    · exact (code_readValue_2 (hp' ▸ hpl) (hp' ▸ hle2)).trans mh_20
    · exact (code_readValue_2 (hp' ▸ hpl) (hp' ▸ hle2)).trans nh_18
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hleF2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · exact hpc ▸ (hp' ▸ hpl.1).offset (by rw [hp']; decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 hlt
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · exact hpc ▸ code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by rw [hp']; decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (0x05#6, .Regidx 13#5, .Regidx 13#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCslli5).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 <<< 5)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 0x05#6 13#5 13#5 .SLLI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCslli5 exp 13#5 (s.reg 13#5 <<< 5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x0696#16 hread2 (by decide) iCslli5 (dec_iCslli5 m hboard.bare) hret, hb', hag'⟩

private theorem step_iCaddSrc {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (offCaddSrc p)) :
    ∃ m', stepScalar.run m = .ok (some iCaddSrc) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCaddSrc) := by
  have hle2 : offCaddSrc p + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hleF2 : offCaddSrc p + 2 ≤ fetchTextBytes p := by cases p <;> decide
  have hev : offCaddSrc p % 2 = 0 := by cases p <;> decide
  have hlt : offCaddSrc p < fetchTextBytes p := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x9736#16 := by
    rw [hpc]
    cases hp' : p
    · exact (code_readValue_2 (hp' ▸ hpl) (hp' ▸ hle2)).trans mh_22
    · exact (code_readValue_2 (hp' ▸ hpl) (hp' ▸ hle2)).trans nh_20
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hleF2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · exact hpc ▸ (hp' ▸ hpl.1).offset (by rw [hp']; decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 hlt
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · exact hpc ▸ code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by rw [hp']; decide)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 14#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCaddSrc).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + s.reg 13#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 13#5 14#5 14#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCaddSrc exp 14#5 (s.reg 14#5 + s.reg 13#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x9736#16 hread2 (by decide) iCaddSrc (dec_iCaddSrc m hboard.bare) hret, hb', hag'⟩

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

private theorem step_load_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : tailOff p + offPC + 4 ≤ presetTextBytes p)
    (word : BitVec 32) (hw : rawWord p (tailOff p + offPC) = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (dst : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx 14#5, .Regidx dst, false, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + offPC))
    (hmod : (tailOff p + offPC) % 2 = 0)
    (htarg : s.reg 14#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg 14#5 + imm64))) := by
  have hleF := presetText_le_fetchText p
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hw]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  have hea : s.reg 14#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 14#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hret : ∃ m', (retireScalar 4 inst).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg 14#5 + imm64))) := by
    subst hinst
    refine retire_gpr m s hagree hboard 4 _ dst (read64Mem s.mem (s.reg 14#5 + imm64)) ?_
    exact himm ▸ execute_LOAD8_RAM next s 14#5 dst imm
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_t) hal_a (hea ▸ hspan_t)
  obtain ⟨m', hret', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret', hb', hag'⟩

private theorem step_store_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : tailOff p + offPC + 4 ≤ presetTextBytes p)
    (word : BitVec 32) (hw : rawWord p (tailOff p + offPC) = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (src : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx 12#5, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + offPC))
    (hmod : (tailOff p + offPC) % 2 = 0)
    (htarg : s.reg 12#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + imm64) (s.reg src) } := by
  have hleF := presetText_le_fetchText p
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hw]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  have hea : s.reg 12#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 12#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8 m s hagree hboard src 12#5 imm (hea ▸ hwin_t) hal_a
  have hag'' : StateAgrees canRead m'
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + imm64) (s.reg src) } :=
    himm ▸ hag'
  subst hinst
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc _ hdec hret, hb', hag''⟩

private theorem step_it8 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 32)) :
    ∃ m', stepScalar.run m = .ok (some it8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it8) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_32 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it8).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 it8 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) it8 (dec_it8 m hboard.bare) hret, hb', hag'⟩

private theorem step_it9 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 34))
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some it9) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it9) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_34 p)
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
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported it9).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 it9
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) it9 (dec_it9 m hboard.bare) hret, hb', hag'⟩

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
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

/-! ## Prefix & Tail Execution -/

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

private def preEvents (base sp : Addr) (a : Args) : List Event :=
  ⟨base + BitVec.ofNat 64 0, sp, [⟨false, addr a.epoch, 8⟩], none⟩ ::
    (match a.preset with
    | .mainnet => [2,4,6,8,12,16,20,22]
    | .minimal => [2,6,8,10,14,18,20]).map fun i => ⟨base + BitVec.ofNat 64 i,sp,[],none⟩

private def footprint (base sp : Addr) (a : Args) (ep : Nat) : List Event :=
  let src := a.state + randaoMixesOffset a.preset + 32 * (ep % epochsPerHistoricalVector a.preset)
  preEvents base sp a ++ [
    ⟨base + BitVec.ofNat 64 (tailOff a.preset), sp, [⟨false, addr (src), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 4), sp, [⟨false, addr (src + 8), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 8), sp, [⟨true, addr (a.out), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 12), sp, [⟨true, addr (a.out + 8), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 16), sp, [⟨false, addr (src + 16), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 20), sp, [⟨false, addr (src + 24), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 24), sp, [⟨true, addr (a.out + 16), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 28), sp, [⟨true, addr (a.out + 24), 8⟩], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 32), sp, [], none⟩,
    ⟨base + BitVec.ofNat 64 (tailOff a.preset + 34), sp, [], none⟩]

private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mMid sMid pfxEvs,
      (∀ mf f tailEvs,
        SailWalk e.canRead mMid sMid mf f tailEvs →
        SailWalk e.canRead e.sail e.cpu mf f (pfxEvs ++ tailEvs)) ∧
      ScalarBoard mMid ∧
      StateAgrees e.canRead mMid sMid ∧
      sMid.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
      sMid.mem = m ∧
      sMid.reg 14#5 = addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) ∧
      sMid.reg 12#5 = addr a.out ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ pfxEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false pfxEvs =
        ((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      Contract.dataBytes e true pfxEvs = [] ∧
      Contract.calls e pfxEvs = [] ∧
      pfxEvs = preEvents e.base (e.cpu.reg 2#5) a ∧
      pfxEvs.length = (match a.preset with | .mainnet => 9 | .minimal => 8) := by
  rcases hImg with ⟨_hText, hEntOff, hViewProp, hBoardProp, hPlacedProp, hImgProp, _hExecRun⟩
  have hBoard0 : ScalarBoard e.sail := (hBoardProp ▸ hAdm.board).1
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hAdm.board).2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hAdm.view
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hPlacedProp ▸ hAdm.placed
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntOff]
  have hMem0 : e.cpu.mem = m := funext hAdm.memory
  have hA0 : e.cpu.reg 10#5 = addr a.state := by simpa [argsList, addr] using hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.epoch := by simpa [argsList, addr] using hAdm.argRegs 1 (by simp [argsList])
  have hA2 : e.cpu.reg 12#5 = addr a.out := by simpa [argsList, addr] using hAdm.argRegs 2 (by simp [argsList])
  obtain ⟨_, hSFits, hEAlign, hEFits, _⟩ := hEnt
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (by omega) hj)
  have hEpochCan : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (hEpochRead j hj)
  have hWinEpoch : RAMWindow (addr a.epoch) 8 := ramWindow_8_of_pointwise hRamAll _ hEFits hEpochCan
  have hSpanEpoch : canReadSpan e.canRead (addr a.epoch) 8 = true := canReadSpan_of_all _ 8 hEpochCan
  -- Step 0 (shared): c.ld a3, 0(a1)
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_iCldEpoch a.preset e.sail e.cpu e.base a hBoard0 hView0 hPl0 hIm0 hPc0 hA1 hEFits hEAlign hWinEpoch hSpanEpoch
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu iCldEpoch := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = m := by rw [hs1_def, cpuStep_iCldEpoch, cpuPut_mem, cpuAdvance_mem, hMem0]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1_mem, ← hMem0]; exact hPl0
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_eq _ (by decide), hMem0, hA1]
    exact read64Mem_eq_ofNat_u64At m a.epoch hEFits
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA2
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldEpoch, none⟩
  have hda0 : dataAccessesAt e.cpu iCldEpoch = [⟨false, addr a.epoch, 8⟩] := by
    simp [dataAccessesAt, iCldEpoch, hA1]
  cases hp : a.preset
  · -- MAINNET (8 more steps: 1..8)
    have hPlM : CodePlaced .mainnet e.base s1.mem := hp ▸ hs1_pl
    have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ hIm0
    -- Step 1: c.lui a4, 0x10
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_imClui10 m1 s1 e.base hb1 hv1 hPlM hImM hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 imClui10 := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = m := by rw [hs2_def, cpuStep_imClui10, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .mainnet e.base s2.mem := by rw [hs2_mem, ← hs1_mem]; exact hPlM
    have hs2_14 : s2.reg 14#5 = 0x10000#64 := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_eq _ (by decide)]
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_13
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_2
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs1_pr r hr
    -- Step 2: c.addi a4, -1
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_imCaddiM1 m2 s2 e.base hb2 hv2 hs2_pl hImM hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 imCaddiM1 := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = m := by rw [hs3_def, cpuStep_imCaddiM1, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .mainnet e.base s3.mem := by rw [hs3_mem, ← hs2_mem]; exact hs2_pl
    have hs3_14 : s3.reg 14#5 = 0xffff#64 := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_eq _ (by decide), hs2_14]; decide
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
    have hs3_12 : s3.reg 12#5 = addr a.out := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_2
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs2_pr r hr
    -- Step 3: c.and a3, a4
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_iCand .mainnet m3 s3 e.base hb3 hv3 hs3_pl hImM hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 iCand := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs4_def, cpuStep_iCand, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = m := by rw [hs4_def, cpuStep_iCand, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .mainnet e.base s4.mem := by rw [hs4_mem, ← hs3_mem]; exact hs3_pl
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 65536) := by
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_eq _ (by decide), hs3_13, hs3_14]
      simpa using bv64_and_mask_mod (u64At m a.epoch) 16 (Mem.u64At_lt m a.epoch) (by omega)
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
    have hs4_12 : s4.reg 12#5 = addr a.out := by
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_2
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs3_pr r hr
    -- Step 4: lui a7, 0x80
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_imLui80 m4 s4 e.base hb4 hv4 hs4_pl hImM hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 imLui80 := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = m := by rw [hs5_def, cpuStep_imLui80, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .mainnet e.base s5.mem := by rw [hs5_mem, ← hs4_mem]; exact hs4_pl
    have hs5_17 : s5.reg 17#5 = 0x80000#64 := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_eq _ (by decide)]
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 65536) := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
    have hs5_12 : s5.reg 12#5 = addr a.out := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_2
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs4_pr r hr
    -- Step 5: addi a7, a7, 0x148
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_iAddi148 .mainnet m5 s5 e.base hb5 hv5 hs5_pl hImM hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iAddi148 := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_def, cpuStep_iAddi148, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := by rw [hs6_mem, ← hs5_mem]; exact hs5_pl
    have hs6_17 : s6.reg 17#5 = 0x80148#64 := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_eq _ (by decide), hs5_17]; decide
    have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 65536) := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_13
    have hs6_10 : s6.reg 10#5 = addr a.state := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_10
    have hs6_12 : s6.reg 12#5 = addr a.out := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_12
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: add a4, a0, a7
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_iAddA4 .mainnet m6 s6 e.base hb6 hv6 hs6_pl hImM hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 iAddA4 := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = m := by rw [hs7_def, cpuStep_iAddA4, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := by rw [hs7_mem, ← hs6_mem]; exact hs6_pl
    have hs7_14 : s7.reg 14#5 = addr (a.state + 0x80148) := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_eq _ (by decide), hs6_10, hs6_17]
      exact (BitVec.ofNat_add a.state 0x80148).symm
    have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 65536) := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_13
    have hs7_12 : s7.reg 12#5 = addr a.out := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_12
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_2
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: c.slli a3, 5
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_iCslli5 .mainnet m7 s7 e.base hb7 hv7 hs7_pl hImM hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 iCslli5 := ⟨_, rfl⟩
    rw [← hs8_def] at hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_iCslli5, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced .mainnet e.base s8.mem := by rw [hs8_mem, ← hs7_mem]; exact hs7_pl
    have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % 65536)) := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_eq _ (by decide), hs7_13]
      apply BitVec.eq_of_toNat_eq
      have hmod : u64At m a.epoch % 65536 < 65536 := Nat.mod_lt _ (by decide)
      have hlt1 : u64At m a.epoch % 65536 < 2 ^ 64 := by omega
      have hlt2 : 32 * (u64At m a.epoch % 65536) < 2 ^ 64 := by omega
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt1, Nat.shiftLeft_eq, show 2 ^ 5 = 32 by decide,
        Nat.mul_comm _ 32, Nat.mod_eq_of_lt hlt2]
    have hs8_14 : s8.reg 14#5 = addr (a.state + 0x80148) := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_14
    have hs8_12 : s8.reg 12#5 = addr a.out := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_2
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs7_pr r hr
    -- Step 8: c.add a4, a3
    obtain ⟨m9, hs8, hb9, hv9⟩ := step_iCaddSrc .mainnet m8 s8 e.base hb8 hv8 hs8_pl hImM hs8_pc
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 iCaddSrc := ⟨_, rfl⟩
    rw [← hs9_def] at hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, hp, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = m := by rw [hs9_def, cpuStep_iCaddSrc, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_14 : s9.reg 14#5 = addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_eq _ (by decide), hs8_14, hs8_13, hp]
      exact (BitVec.ofNat_add (a.state + 0x80148) (32 * (u64At m a.epoch % 65536))).symm
    have hs9_12 : s9.reg 12#5 = addr a.out := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_2
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs8_pr r hr
    have hda1 : dataAccessesAt s1 imClui10 = [] := rfl
    have hda2 : dataAccessesAt s2 imCaddiM1 = [] := rfl
    have hda3 : dataAccessesAt s3 iCand = [] := rfl
    have hda4 : dataAccessesAt s4 imLui80 = [] := rfl
    have hda5 : dataAccessesAt s5 iAddi148 = [] := rfl
    have hda6 : dataAccessesAt s6 iAddA4 = [] := rfl
    have hda7 : dataAccessesAt s7 iCslli5 = [] := rfl
    have hda8 : dataAccessesAt s8 iCaddSrc = [] := rfl
    let pfxEvs : List Event := [
      ev0,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 imClui10, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 imCaddiM1, none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iCand, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 imLui80, none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iAddi148, none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iAddA4, none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCslli5, none⟩,
      ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCaddSrc, none⟩]
    refine ⟨m9, s9, pfxEvs, fun mf f tailEvs hT =>
      .step rfl hs0 hs1_def hv1
        (.step rfl hs1 hs2_def hv2
          (.step rfl hs2 hs3_def hv3
            (.step rfl hs3 hs4_def hv4
              (.step rfl hs4 hs5_def hv5
                (.step rfl hs5 hs6_def hv6
                  (.step rfl hs6 hs7_def hv7
                    (.step rfl hs7 hs8_def hv8
                      (.step rfl hs8 hs9_def hv9 hT)))))))),
      hb9, hv9, hp ▸ hs9_pc, hs9_mem, hp ▸ hs9_14, hs9_12, hs9_1, hs9_2, hs9_pr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [pfxEvs, ev0, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_2 | exact hs2_2 | exact hs3_2 | exact hs4_2 | exact hs5_2 | exact hs6_2 | exact hs7_2 | exact hs8_2
    · simp only [Contract.dataBytes, pfxEvs, ev0, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, ↓reduceIte]
      rfl
    · simp only [Contract.dataBytes, pfxEvs, ev0, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · simp [Contract.calls, pfxEvs, ev0]
    · simp only [preEvents,hp,pfxEvs,ev0,hPc0,hda0,
        hs1_pc,hs1_2,hda1,
        hs2_pc,hs2_2,hda2,
        hs3_pc,hs3_2,hda3,
        hs4_pc,hs4_2,hda4,
        hs5_pc,hs5_2,hda5,
        hs6_pc,hs6_2,hda6,
        hs7_pc,hs7_2,hda7,
        hs8_pc,hs8_2,hda8]
      rfl
    · simp [pfxEvs]
  · -- MINIMAL (7 more steps: 1..7)
    have hPlN : CodePlaced .minimal e.base s1.mem := hp ▸ hs1_pl
    have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ hIm0
    -- Step 1: addi a4, zero, 0x3f
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_inAddi3f m1 s1 e.base hb1 hv1 hPlN hImN hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 inAddi3f := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = m := by rw [hs2_def, cpuStep_inAddi3f, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_pl : CodePlaced .minimal e.base s2.mem := by rw [hs2_mem, ← hs1_mem]; exact hPlN
    have hs2_14 : s2.reg 14#5 = 0x3f#64 := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_eq _ (by decide),
        show s1.reg 0#5 = 0#64 from rfl]
      decide
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_13
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
    have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_1
    have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_2
    have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs1_pr r hr
    -- Step 2: c.and a3, a4
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_iCand .minimal m2 s2 e.base hb2 hv2 hs2_pl hImN hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iCand := ⟨_, rfl⟩
    rw [← hs3_def] at hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs3_def, cpuStep_iCand, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = m := by rw [hs3_def, cpuStep_iCand, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .minimal e.base s3.mem := by rw [hs3_mem, ← hs2_mem]; exact hs2_pl
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 64) := by
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_eq _ (by decide), hs2_13, hs2_14]
      simpa using bv64_and_mask_mod (u64At m a.epoch) 6 (Mem.u64At_lt m a.epoch) (by omega)
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
    have hs3_12 : s3.reg 12#5 = addr a.out := by
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_2
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs2_pr r hr
    -- Step 3: c.lui a7, 1
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_inClui1 m3 s3 e.base hb3 hv3 hs3_pl hImN hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 inClui1 := ⟨_, rfl⟩
    rw [← hs4_def] at hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = m := by rw [hs4_def, cpuStep_inClui1, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .minimal e.base s4.mem := by rw [hs4_mem, ← hs3_mem]; exact hs3_pl
    have hs4_17 : s4.reg 17#5 = 0x1000#64 := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_eq _ (by decide)]
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 64) := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
    have hs4_12 : s4.reg 12#5 = addr a.out := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_2
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr
    -- Step 4: addi a7, a7, 0x148
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_iAddi148 .minimal m4 s4 e.base hb4 hv4 hs4_pl hImN hs4_pc
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iAddi148 := ⟨_, rfl⟩
    rw [← hs5_def] at hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = m := by rw [hs5_def, cpuStep_iAddi148, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .minimal e.base s5.mem := by rw [hs5_mem, ← hs4_mem]; exact hs4_pl
    have hs5_17 : s5.reg 17#5 = 0x1148#64 := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_eq _ (by decide), hs4_17]; decide
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 64) := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
    have hs5_12 : s5.reg 12#5 = addr a.out := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_2
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs4_pr r hr
    -- Step 5: add a4, a0, a7
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_iAddA4 .minimal m5 s5 e.base hb5 hv5 hs5_pl hImN hs5_pc
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iAddA4 := ⟨_, rfl⟩
    rw [← hs6_def] at hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_def, cpuStep_iAddA4, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .minimal e.base s6.mem := by rw [hs6_mem, ← hs5_mem]; exact hs5_pl
    have hs6_14 : s6.reg 14#5 = addr (a.state + 0x1148) := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_eq _ (by decide), hs5_10, hs5_17]
      exact (BitVec.ofNat_add a.state 0x1148).symm
    have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch % 64) := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_13
    have hs6_12 : s6.reg 12#5 = addr a.out := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_12
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: c.slli a3, 5
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_iCslli5 .minimal m6 s6 e.base hb6 hv6 hs6_pl hImN hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 iCslli5 := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = m := by rw [hs7_def, cpuStep_iCslli5, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced .minimal e.base s7.mem := by rw [hs7_mem, ← hs6_mem]; exact hs6_pl
    have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % 64)) := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_eq _ (by decide), hs6_13]
      apply BitVec.eq_of_toNat_eq
      have hmod : u64At m a.epoch % 64 < 64 := Nat.mod_lt _ (by decide)
      have hlt1 : u64At m a.epoch % 64 < 2 ^ 64 := by omega
      have hlt2 : 32 * (u64At m a.epoch % 64) < 2 ^ 64 := by omega
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt1, Nat.shiftLeft_eq, show 2 ^ 5 = 32 by decide,
        Nat.mul_comm _ 32, Nat.mod_eq_of_lt hlt2]
    have hs7_14 : s7.reg 14#5 = addr (a.state + 0x1148) := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_14
    have hs7_12 : s7.reg 12#5 = addr a.out := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_12
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_2
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: c.add a4, a3
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_iCaddSrc .minimal m7 s7 e.base hb7 hv7 hs7_pl hImN hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 iCaddSrc := ⟨_, rfl⟩
    rw [← hs8_def] at hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, hp, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_iCaddSrc, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_14 : s8.reg 14#5 = addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_eq _ (by decide), hs7_14, hs7_13, hp]
      exact (BitVec.ofNat_add (a.state + 0x1148) (32 * (u64At m a.epoch % 64))).symm
    have hs8_12 : s8.reg 12#5 = addr a.out := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_2
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs7_pr r hr
    have hda1 : dataAccessesAt s1 inAddi3f = [] := rfl
    have hda2 : dataAccessesAt s2 iCand = [] := rfl
    have hda3 : dataAccessesAt s3 inClui1 = [] := rfl
    have hda4 : dataAccessesAt s4 iAddi148 = [] := rfl
    have hda5 : dataAccessesAt s5 iAddA4 = [] := rfl
    have hda6 : dataAccessesAt s6 iCslli5 = [] := rfl
    have hda7 : dataAccessesAt s7 iCaddSrc = [] := rfl
    let pfxEvs : List Event := [
      ev0,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inAddi3f, none⟩,
      ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iCand, none⟩,
      ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inClui1, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iAddi148, none⟩,
      ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iAddA4, none⟩,
      ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCslli5, none⟩,
      ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCaddSrc, none⟩]
    refine ⟨m8, s8, pfxEvs, fun mf f tailEvs hT =>
      .step rfl hs0 hs1_def hv1
        (.step rfl hs1 hs2_def hv2
          (.step rfl hs2 hs3_def hv3
            (.step rfl hs3 hs4_def hv4
              (.step rfl hs4 hs5_def hv5
                (.step rfl hs5 hs6_def hv6
                  (.step rfl hs6 hs7_def hv7
                    (.step rfl hs7 hs8_def hv8 hT))))))),
      hb8, hv8, hp ▸ hs8_pc, hs8_mem, hp ▸ hs8_14, hs8_12, hs8_1, hs8_2, hs8_pr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [pfxEvs, ev0, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_2 | exact hs2_2 | exact hs3_2 | exact hs4_2 | exact hs5_2 | exact hs6_2 | exact hs7_2
    · simp only [Contract.dataBytes, pfxEvs, ev0, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, ↓reduceIte]
      rfl
    · simp only [Contract.dataBytes, pfxEvs, ev0, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · simp [Contract.calls, pfxEvs, ev0]
    · simp only [preEvents,hp,pfxEvs,ev0,hPc0,hda0,
        hs1_pc,hs1_2,hda1,
        hs2_pc,hs2_2,hda2,
        hs3_pc,hs3_2,hda3,
        hs4_pc,hs4_2,hda4,
        hs5_pc,hs5_2,hda5,
        hs6_pc,hs6_2,hda6,
        hs7_pc,hs7_2,hda7]
      rfl
    · simp [pfxEvs]

private theorem codePlaced_store64 {p : Preset} {e : Env} {m : Lantern.Reference.Memory}
    {mem : Lantern.Reference.Memory} {a : Args}
    (hPl0 : CodePlaced p e.base e.cpu.mem)
    (hText : e.textBytes = presetTextBytes p)
    (_hMem : e.cpu.mem = m)
    (hDataApart : ∀ q, Within a.out 32 q → ¬Within e.base.toNat e.textBytes q)
    (hMemPl : CodePlaced p e.base mem)
    (baseOff : Nat) (hRange : baseOff + 8 ≤ 32) (hFit : Fits (a.out + baseOff) 8)
    (val : Addr) :
    CodePlaced p e.base (store64Mem mem (addr (a.out + baseOff)) val) := by
  refine ⟨hPl0.1, hPl0.2.1, fun i hi => ?_⟩
  have hnw : ¬Within (a.out + baseOff) 8 (e.base + BitVec.ofNat 64 i) := by
    intro hw
    have hw32 : Within a.out 32 (e.base + BitVec.ofNat 64 i) := by
      unfold Within at hw ⊢; omega
    apply hDataApart _ hw32
    show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
    rw [hText]
    have hno := hPl0.1.noWrap
    have hi64 : i < 2 ^ 64 := by cases p <;> simp [presetTextBytes] at hi <;> omega
    have hsum : e.base.toNat + i < 2 ^ 64 := by
      cases p <;> simp [presetTextBytes] at hi <;> simp [fetchTextBytes] at hno <;> omega
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
    omega
  rw [store64Mem_outside mem (a.out + baseOff) val hFit _ hnw]
  exact hMemPl.2.2 i hi

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs, e.execRun e.sail e.cpu mf f evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Returned e ⟨mf, f⟩ ∧
      evs = footprint e.base (e.cpu.reg 2#5) a (u64At m a.epoch) ∧
      (Contract.project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (Contract.project e f evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).effects = [] ∧
      (Contract.project e f evs).steps = stepBound m a := by
  have hEntCopy := hEnt
  have hImgCopy := hImg
  rcases hImg with ⟨hText, _hEntOff, _hViewProp, hBoardProp, hPlacedProp, hImgProp, hExecRun⟩
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hAdm.board).2
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hPlacedProp ▸ hAdm.placed
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  obtain ⟨hSAlign, hSFits, _hEAlign, _hEFits, hOAlign, hOFits, hOutDisj, _hOutEpDisj⟩ := hEnt
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit8 : Fits (a.out + 8) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit16 : Fits (a.out + 16) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit24 : Fits (a.out + 24) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutAlign0 : a.out % 8 = 0 := hOAlign
  have hOutAlign8 : (a.out + 8) % 8 = 0 := by omega
  have hOutAlign16 : (a.out + 16) % 8 = 0 := by omega
  have hOutAlign24 : (a.out + 24) % 8 = 0 := by omega
  let src : Nat := a.state + randaoMixesOffset a.preset +
    32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)
  have hsrc_range : randaoMixesOffset a.preset +
      32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 32 ≤
      beaconStateMinBytes a.preset := by
    have hlt : u64At m a.epoch % epochsPerHistoricalVector a.preset < epochsPerHistoricalVector a.preset :=
      Nat.mod_lt _ (by cases a.preset <;> decide)
    cases a.preset <;> simp [randaoMixesOffset, epochsPerHistoricalVector, beaconStateMinBytes] at hlt ⊢ <;> omega
  have hsrc_fit : Fits src 32 := by
    unfold Fits at hSFits ⊢; dsimp only [src]; omega
  have hsrc_fit0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit8 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit16 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit24 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_align0 : src % 8 = 0 := by
    dsimp only [src]; cases a.preset <;> simp [randaoMixesOffset] <;> omega
  have hsrc_align8 : (src + 8) % 8 = 0 := by omega
  have hsrc_align16 : (src + 16) % 8 = 0 := by omega
  have hsrc_align24 : (src + 24) % 8 = 0 := by omega
  have hSrcRead : ∀ k < 32, spec.readable m a (addr (src + k)) := fun k hk => by
    refine Or.inl ?_
    show Within a.state (beaconStateMinBytes a.preset) (addr (src + k))
    have hlt : src + k < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [src]; omega
  have hSrcCan0 : ∀ j < 8, e.canRead (addr src + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]
    exact hAdm.readPerm _ (hSrcRead j (by omega))
  have hSrcCan8 : ∀ j < 8, e.canRead (addr (src + 8) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]
    exact hAdm.readPerm _ (hSrcRead (8 + j) (by omega))
  have hSrcCan16 : ∀ j < 8, e.canRead (addr (src + 16) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
    exact hAdm.readPerm _ (hSrcRead (16 + j) (by omega))
  have hSrcCan24 : ∀ j < 8, e.canRead (addr (src + 24) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
    exact hAdm.readPerm _ (hSrcRead (24 + j) (by omega))
  have hWinSrc0 : RAMWindow (addr src) 8 := ramWindow_8_of_pointwise hRamAll _ hsrc_fit0 hSrcCan0
  have hWinSrc8 : RAMWindow (addr (src + 8)) 8 := ramWindow_8_of_pointwise hRamAll _ hsrc_fit8 hSrcCan8
  have hWinSrc16 : RAMWindow (addr (src + 16)) 8 := ramWindow_8_of_pointwise hRamAll _ hsrc_fit16 hSrcCan16
  have hWinSrc24 : RAMWindow (addr (src + 24)) 8 := ramWindow_8_of_pointwise hRamAll _ hsrc_fit24 hSrcCan24
  have hSpanSrc0 : canReadSpan e.canRead (addr src) 8 = true := canReadSpan_of_all _ 8 hSrcCan0
  have hSpanSrc8 : canReadSpan e.canRead (addr (src + 8)) 8 = true := canReadSpan_of_all _ 8 hSrcCan8
  have hSpanSrc16 : canReadSpan e.canRead (addr (src + 16)) 8 = true := canReadSpan_of_all _ 8 hSrcCan16
  have hSpanSrc24 : canReadSpan e.canRead (addr (src + 24)) 8 = true := canReadSpan_of_all _ 8 hSrcCan24
  have hOutWrite : ∀ k < 32, spec.writable m a (addr (a.out + k)) := fun k hk => by
    show Within a.out 32 (addr (a.out + k))
    have hlt : a.out + k < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hOutCan0 : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat a.out j (by unfold Fits at hOFits; omega)]
    exact (hAdm.writePerm _ (hOutWrite j (by omega))).1
  have hOutCan8 : ∀ j < 8, e.canRead (addr (a.out + 8) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega), show a.out + 8 + j = a.out + (8 + j) by omega]
    exact (hAdm.writePerm _ (hOutWrite (8 + j) (by omega))).1
  have hOutCan16 : ∀ j < 8, e.canRead (addr (a.out + 16) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega), show a.out + 16 + j = a.out + (16 + j) by omega]
    exact (hAdm.writePerm _ (hOutWrite (16 + j) (by omega))).1
  have hOutCan24 : ∀ j < 8, e.canRead (addr (a.out + 24) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega), show a.out + 24 + j = a.out + (24 + j) by omega]
    exact (hAdm.writePerm _ (hOutWrite (24 + j) (by omega))).1
  have hWinOut0 : RAMWindow (addr a.out) 8 := ramWindow_8_of_pointwise hRamAll _ hOutFit0 hOutCan0
  have hWinOut8 : RAMWindow (addr (a.out + 8)) 8 := ramWindow_8_of_pointwise hRamAll _ hOutFit8 hOutCan8
  have hWinOut16 : RAMWindow (addr (a.out + 16)) 8 := ramWindow_8_of_pointwise hRamAll _ hOutFit16 hOutCan16
  have hWinOut24 : RAMWindow (addr (a.out + 24)) 8 := ramWindow_8_of_pointwise hRamAll _ hOutFit24 hOutCan24
  obtain ⟨mMid, sMid, pfxEvs, hPfxWalk, hbMid, hvMid, hMidPc, hMidMem, hMid14, hMid12,
      hMid1, hMid2, hMidPr, hpfxSp, hpfxRd, hpfxWr, hpfxCl, hpfxEq, hpfxLen⟩ :=
    eval_prefix e m a hEntCopy hImgCopy hAdm
  have hMem0 : e.cpu.mem = m := funext hAdm.memory
  have hMidPl : CodePlaced a.preset e.base sMid.mem := by
    rw [hMidMem, ← hMem0]; exact hPl0
  have hMid14' : sMid.reg 14#5 = addr src := hMid14
  have htailMod : ∀ (k : Nat), k % 2 = 0 → (tailOff a.preset + k) % 2 = 0 := fun k hk => by
    cases a.preset <;> simp [tailOff] <;> omega
  have htailBound : ∀ (k : Nat), k + 4 ≤ 36 → tailOff a.preset + k + 4 ≤ presetTextBytes a.preset := fun k hk => by
    cases a.preset <;> simp [tailOff, presetTextBytes] <;> omega
  have hsrcAddr8 : addr src + 8#64 = addr (src + 8) := addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
  have hsrcAddr16 : addr src + 16#64 = addr (src + 16) := addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
  have hsrcAddr24 : addr src + 24#64 = addr (src + 24) := addr_add_nat src 24 (by unfold Fits at hsrc_fit; omega)
  have houtAddr8 : addr a.out + 8#64 = addr (a.out + 8) := addr_add_nat a.out 8 (by unfold Fits at hOFits; omega)
  have houtAddr16 : addr a.out + 16#64 = addr (a.out + 16) := addr_add_nat a.out 16 (by unfold Fits at hOFits; omega)
  have houtAddr24 : addr a.out + 24#64 = addr (a.out + 24) := addr_add_nat a.out 24 (by unfold Fits at hOFits; omega)
  let v0 : Addr := read64Mem m (addr src)
  let v1 : Addr := read64Mem m (addr (src + 8))
  let v2 : Addr := read64Mem m (addr (src + 16))
  let v3 : Addr := read64Mem m (addr (src + 24))
  -- Tail 0: ld a6, 0(a4)
  obtain ⟨mt0, hst0, hbt0, hvt0⟩ := step_load_off a.preset mMid sMid e.base 0 (htailBound 0 (by omega))
    0x00073803#32 (tw_00 a.preset) (by decide) 0#12 0#64 rfl 16#5 src it0 rfl (dec_it0 mMid hbMid.bare)
    hbMid hvMid hMidPl hIm0 hMidPc (htailMod 0 (by decide))
    (by rw [hMid14', BitVec.add_zero]) hsrc_fit0 hsrc_align0 hWinSrc0 hSpanSrc0
  obtain ⟨st1, hst1_def⟩ : ∃ st1, st1 = cpuStep sMid it0 := ⟨_, rfl⟩
  have hv_t1 : StateAgrees e.canRead mt0 st1 := by
    rw [hst1_def, cpuStep_it0]; simpa only [BitVec.add_zero] using hvt0
  have hst1_pc : st1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hst1_def, cpuStep_it0, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hMidPc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst1_mem : st1.mem = m := by rw [hst1_def, cpuStep_it0, cpuPut_mem, cpuAdvance_mem, hMidMem]
  have hst1_pl : CodePlaced a.preset e.base st1.mem := by rw [hst1_mem, ← hMidMem]; exact hMidPl
  have hst1_16 : st1.reg 16#5 = v0 := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_eq _ (by decide), hMidMem, hMid14']
  have hst1_14 : st1.reg 14#5 = addr src := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hMid14'
  have hst1_12 : st1.reg 12#5 = addr a.out := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hMid12
  have hst1_1 : st1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hMid1
  have hst1_2 : st1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hMid2
  have hst1_pr : ∀ r ∈ lp64dPreservedRegs, st1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hMidPr r hr
  -- Tail 1: ld a7, 8(a4)
  obtain ⟨mt1, hst1, hbt1, hvt1⟩ := step_load_off a.preset mt0 st1 e.base 4 (htailBound 4 (by omega))
    0x00873883#32 (tw_04 a.preset) (by decide) 8#12 8#64 (by decide) 17#5 (src + 8) it1 rfl (dec_it1 mt0 hbt0.bare)
    hbt0 hv_t1 hst1_pl hIm0 hst1_pc (htailMod 4 (by decide))
    (by rw [hst1_14, hsrcAddr8]) hsrc_fit8 hsrc_align8 hWinSrc8 hSpanSrc8
  obtain ⟨st2, hst2_def⟩ : ∃ st2, st2 = cpuStep st1 it1 := ⟨_, rfl⟩
  have hvt1' : StateAgrees e.canRead mt1 st2 := by rw [hst2_def, cpuStep_it1]; exact hvt1
  have hst2_pc : st2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hst2_def, cpuStep_it1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst2_mem : st2.mem = m := by rw [hst2_def, cpuStep_it1, cpuPut_mem, cpuAdvance_mem, hst1_mem]
  have hst2_pl : CodePlaced a.preset e.base st2.mem := by rw [hst2_mem, ← hst1_mem]; exact hst1_pl
  have hst2_17 : st2.reg 17#5 = v1 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_eq _ (by decide), hst1_mem, hst1_14, hsrcAddr8]
  have hst2_16 : st2.reg 16#5 = v0 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_16
  have hst2_14 : st2.reg 14#5 = addr src := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_14
  have hst2_12 : st2.reg 12#5 = addr a.out := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_12
  have hst2_1 : st2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_1
  have hst2_2 : st2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_2
  have hst2_pr : ∀ r ∈ lp64dPreservedRegs, st2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hst1_pr r hr
  -- Tail 2: sd a6, 0(a2)
  let mem1a : Lantern.Reference.Memory := store64Mem m (addr a.out) v0
  obtain ⟨mt2, hst2, hbt2, hvt2⟩ := step_store_off a.preset mt1 st2 e.base 8 (htailBound 8 (by omega))
    0x01063023#32 (tw_08 a.preset) (by decide) 0#12 0#64 rfl 16#5 a.out it2 rfl (dec_it2 mt1 hbt1.bare)
    hbt1 hvt1' hst2_pl hIm0 hst2_pc (htailMod 8 (by decide))
    (by rw [hst2_12, BitVec.add_zero]) hOutFit0 hOutAlign0 hWinOut0
  obtain ⟨st3, hst3_def⟩ : ∃ st3, st3 = cpuStep st2 it2 := ⟨_, rfl⟩
  have hv_t3 : StateAgrees e.canRead mt2 st3 := by
    rw [hst3_def, cpuStep_it2]; simpa only [BitVec.add_zero] using hvt2
  have hst3_pc : st3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
    rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance]; rw [hst2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst3_mem : st3.mem = mem1a := by
    rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance]; rw [hst2_mem, hst2_12, hst2_16]
  have hst3_pl : CodePlaced a.preset e.base st3.mem := by
    rw [hst3_mem]
    exact codePlaced_store64 hPl0 hText hMem0 hAdm.dataApart (hMem0 ▸ hPl0) 0 (by omega) hOutFit0 v0
  have hst3_17 : st3.reg 17#5 = v1 := by rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance, CPU.reg]; exact hst2_17
  have hst3_14 : st3.reg 14#5 = addr src := by rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance, CPU.reg]; exact hst2_14
  have hst3_12 : st3.reg 12#5 = addr a.out := by rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance, CPU.reg]; exact hst2_12
  have hst3_1 : st3.reg 1#5 = e.cpu.reg 1#5 := by rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance, CPU.reg]; exact hst2_1
  have hst3_2 : st3.reg 2#5 = e.cpu.reg 2#5 := by rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance, CPU.reg]; exact hst2_2
  have hst3_pr : ∀ r ∈ lp64dPreservedRegs, st3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance, CPU.reg]; exact hst2_pr r hr
  -- Tail 3: sd a7, 8(a2)
  let mem1 : Lantern.Reference.Memory := store64Mem mem1a (addr (a.out + 8)) v1
  obtain ⟨mt3, hst3, hbt3, hvt3⟩ := step_store_off a.preset mt2 st3 e.base 12 (htailBound 12 (by omega))
    0x01163423#32 (tw_12 a.preset) (by decide) 8#12 8#64 (by decide) 17#5 (a.out + 8) it3 rfl (dec_it3 mt2 hbt2.bare)
    hbt2 hv_t3 hst3_pl hIm0 hst3_pc (htailMod 12 (by decide))
    (by rw [hst3_12, houtAddr8]) hOutFit8 hOutAlign8 hWinOut8
  obtain ⟨st4, hst4_def⟩ : ∃ st4, st4 = cpuStep st3 it3 := ⟨_, rfl⟩
  have hvt3' : StateAgrees e.canRead mt3 st4 := by rw [hst4_def, cpuStep_it3]; exact hvt3
  have hst4_pc : st4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
    rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance]; rw [hst3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst4_mem : st4.mem = mem1 := by
    rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance]; rw [hst3_mem, hst3_12, houtAddr8, hst3_17]
  have hst4_pl : CodePlaced a.preset e.base st4.mem := by
    rw [hst4_mem]
    exact codePlaced_store64 hPl0 hText hMem0 hAdm.dataApart (hst3_mem ▸ hst3_pl) 8 (by omega) hOutFit8 v1
  have hst4_14 : st4.reg 14#5 = addr src := by rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance, CPU.reg]; exact hst3_14
  have hst4_12 : st4.reg 12#5 = addr a.out := by rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance, CPU.reg]; exact hst3_12
  have hst4_1 : st4.reg 1#5 = e.cpu.reg 1#5 := by rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance, CPU.reg]; exact hst3_1
  have hst4_2 : st4.reg 2#5 = e.cpu.reg 2#5 := by rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance, CPU.reg]; exact hst3_2
  have hst4_pr : ∀ r ∈ lp64dPreservedRegs, st4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance, CPU.reg]; exact hst3_pr r hr
  have hMem1AgreeSrc : ∀ k < 32, mem1 (addr (src + k)) = m (addr (src + k)) := fun k hk => by
    have hltS : src + k < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    have hInS : Within a.state (beaconStateMinBytes a.preset) (addr (src + k)) := by
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltS]
      dsimp only [src]; omega
    have hSAddr : (addr (src + k)).toNat = src + k := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltS]
    have hnw0 : ¬Within a.out 8 (addr (src + k)) := by
      unfold Apart at hOutDisj; unfold Within; rw [hSAddr]; dsimp only [src]; omega
    have hnw8 : ¬Within (a.out + 8) 8 (addr (src + k)) := by
      unfold Apart at hOutDisj; unfold Within; rw [hSAddr]; dsimp only [src]; omega
    dsimp only [mem1, mem1a]
    rw [store64Mem_outside _ (a.out + 8) v1 hOutFit8 _ hnw8,
      store64Mem_outside m a.out v0 hOutFit0 _ hnw0]
  have hRead16 : read64Mem mem1 (addr (src + 16)) = v2 := by
    have hb : ∀ j < 8, mem1 (addr (src + 16) + BitVec.ofNat 64 j) = m (addr (src + 16) + BitVec.ofNat 64 j) := fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega),
        show src + 16 + j = src + (16 + j) by omega]
      exact hMem1AgreeSrc (16 + j) (by omega)
    dsimp only [v2, read64Mem]
    have h0 := hb 0 (by decide); simp only [BitVec.add_zero] at h0
    rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  have hRead24 : read64Mem mem1 (addr (src + 24)) = v3 := by
    have hb : ∀ j < 8, mem1 (addr (src + 24) + BitVec.ofNat 64 j) = m (addr (src + 24) + BitVec.ofNat 64 j) := fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega),
        show src + 24 + j = src + (24 + j) by omega]
      exact hMem1AgreeSrc (24 + j) (by omega)
    dsimp only [v3, read64Mem]
    have h0 := hb 0 (by decide); simp only [BitVec.add_zero] at h0
    rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  -- Tail 4: ld a6, 16(a4)
  obtain ⟨mt4, hst4, hbt4, hvt4⟩ := step_load_off a.preset mt3 st4 e.base 16 (htailBound 16 (by omega))
    0x01073803#32 (tw_16 a.preset) (by decide) 16#12 16#64 (by decide) 16#5 (src + 16) it4 rfl (dec_it4 mt3 hbt3.bare)
    hbt3 hvt3' hst4_pl hIm0 hst4_pc (htailMod 16 (by decide))
    (by rw [hst4_14, hsrcAddr16]) hsrc_fit16 hsrc_align16 hWinSrc16 hSpanSrc16
  obtain ⟨st5, hst5_def⟩ : ∃ st5, st5 = cpuStep st4 it4 := ⟨_, rfl⟩
  have hvt4' : StateAgrees e.canRead mt4 st5 := by rw [hst5_def, cpuStep_it4]; exact hvt4
  have hst5_pc : st5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
    rw [hst5_def, cpuStep_it4, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst5_mem : st5.mem = mem1 := by rw [hst5_def, cpuStep_it4, cpuPut_mem, cpuAdvance_mem, hst4_mem]
  have hst5_pl : CodePlaced a.preset e.base st5.mem := by rw [hst5_mem, ← hst4_mem]; exact hst4_pl
  have hst5_16 : st5.reg 16#5 = v2 := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_eq _ (by decide), hst4_mem, hst4_14, hsrcAddr16, hRead16]
  have hst5_14 : st5.reg 14#5 = addr src := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_14
  have hst5_12 : st5.reg 12#5 = addr a.out := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_12
  have hst5_1 : st5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_1
  have hst5_2 : st5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_2
  have hst5_pr : ∀ r ∈ lp64dPreservedRegs, st5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hst4_pr r hr
  -- Tail 5: ld a7, 24(a4)
  obtain ⟨mt5, hst5, hbt5, hvt5⟩ := step_load_off a.preset mt4 st5 e.base 20 (htailBound 20 (by omega))
    0x01873883#32 (tw_20 a.preset) (by decide) 24#12 24#64 (by decide) 17#5 (src + 24) it5 rfl (dec_it5 mt4 hbt4.bare)
    hbt4 hvt4' hst5_pl hIm0 hst5_pc (htailMod 20 (by decide))
    (by rw [hst5_14, hsrcAddr24]) hsrc_fit24 hsrc_align24 hWinSrc24 hSpanSrc24
  obtain ⟨st6, hst6_def⟩ : ∃ st6, st6 = cpuStep st5 it5 := ⟨_, rfl⟩
  have hvt5' : StateAgrees e.canRead mt5 st6 := by rw [hst6_def, cpuStep_it5]; exact hvt5
  have hst6_pc : st6.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 24) := by
    rw [hst6_def, cpuStep_it5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst6_mem : st6.mem = mem1 := by rw [hst6_def, cpuStep_it5, cpuPut_mem, cpuAdvance_mem, hst5_mem]
  have hst6_pl : CodePlaced a.preset e.base st6.mem := by rw [hst6_mem, ← hst5_mem]; exact hst5_pl
  have hst6_17 : st6.reg 17#5 = v3 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_eq _ (by decide), hst5_mem, hst5_14, hsrcAddr24, hRead24]
  have hst6_16 : st6.reg 16#5 = v2 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_16
  have hst6_12 : st6.reg 12#5 = addr a.out := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_12
  have hst6_1 : st6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_1
  have hst6_2 : st6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_2
  have hst6_pr : ∀ r ∈ lp64dPreservedRegs, st6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hst5_pr r hr
  -- Tail 6: sd a6, 16(a2)
  let mem2a : Lantern.Reference.Memory := store64Mem mem1 (addr (a.out + 16)) v2
  obtain ⟨mt6, hst6, hbt6, hvt6⟩ := step_store_off a.preset mt5 st6 e.base 24 (htailBound 24 (by omega))
    0x01063823#32 (tw_24 a.preset) (by decide) 16#12 16#64 (by decide) 16#5 (a.out + 16) it6 rfl (dec_it6 mt5 hbt5.bare)
    hbt5 hvt5' hst6_pl hIm0 hst6_pc (htailMod 24 (by decide))
    (by rw [hst6_12, houtAddr16]) hOutFit16 hOutAlign16 hWinOut16
  obtain ⟨st7, hst7_def⟩ : ∃ st7, st7 = cpuStep st6 it6 := ⟨_, rfl⟩
  have hvt6' : StateAgrees e.canRead mt6 st7 := by rw [hst7_def, cpuStep_it6]; exact hvt6
  have hst7_pc : st7.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 28) := by
    rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance]; rw [hst6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst7_mem : st7.mem = mem2a := by
    rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance]; rw [hst6_mem, hst6_12, houtAddr16, hst6_16]
  have hst7_pl : CodePlaced a.preset e.base st7.mem := by
    rw [hst7_mem]
    exact codePlaced_store64 hPl0 hText hMem0 hAdm.dataApart (hst6_mem ▸ hst6_pl) 16 (by omega) hOutFit16 v2
  have hst7_17 : st7.reg 17#5 = v3 := by rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance, CPU.reg]; exact hst6_17
  have hst7_12 : st7.reg 12#5 = addr a.out := by rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance, CPU.reg]; exact hst6_12
  have hst7_1 : st7.reg 1#5 = e.cpu.reg 1#5 := by rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance, CPU.reg]; exact hst6_1
  have hst7_2 : st7.reg 2#5 = e.cpu.reg 2#5 := by rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance, CPU.reg]; exact hst6_2
  have hst7_pr : ∀ r ∈ lp64dPreservedRegs, st7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance, CPU.reg]; exact hst6_pr r hr
  -- Tail 7: sd a7, 24(a2)
  let mem2 : Lantern.Reference.Memory := store64Mem mem2a (addr (a.out + 24)) v3
  obtain ⟨mt7, hst7, hbt7, hvt7⟩ := step_store_off a.preset mt6 st7 e.base 28 (htailBound 28 (by omega))
    0x01163c23#32 (tw_28 a.preset) (by decide) 24#12 24#64 (by decide) 17#5 (a.out + 24) it7 rfl (dec_it7 mt6 hbt6.bare)
    hbt6 hvt6' hst7_pl hIm0 hst7_pc (htailMod 28 (by decide))
    (by rw [hst7_12, houtAddr24]) hOutFit24 hOutAlign24 hWinOut24
  obtain ⟨st8, hst8_def⟩ : ∃ st8, st8 = cpuStep st7 it7 := ⟨_, rfl⟩
  have hvt7' : StateAgrees e.canRead mt7 st8 := by rw [hst8_def, cpuStep_it7]; exact hvt7
  have hst8_pc : st8.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 32) := by
    rw [hst8_def, cpuStep_it7]; dsimp only [cpuAdvance]; rw [hst7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst8_mem : st8.mem = mem2 := by
    rw [hst8_def, cpuStep_it7]; dsimp only [cpuAdvance]; rw [hst7_mem, hst7_12, houtAddr24, hst7_17]
  have hst8_pl : CodePlaced a.preset e.base st8.mem := by
    rw [hst8_mem]
    exact codePlaced_store64 hPl0 hText hMem0 hAdm.dataApart (hst7_mem ▸ hst7_pl) 24 (by omega) hOutFit24 v3
  have hst8_1 : st8.reg 1#5 = e.cpu.reg 1#5 := by rw [hst8_def, cpuStep_it7]; dsimp only [cpuAdvance, CPU.reg]; exact hst7_1
  have hst8_2 : st8.reg 2#5 = e.cpu.reg 2#5 := by rw [hst8_def, cpuStep_it7]; dsimp only [cpuAdvance, CPU.reg]; exact hst7_2
  have hst8_pr : ∀ r ∈ lp64dPreservedRegs, st8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst8_def, cpuStep_it7]; dsimp only [cpuAdvance, CPU.reg]; exact hst7_pr r hr
  -- Tail 8: c.li a0, 0
  obtain ⟨mt8, hst8, hbt8, hvt8⟩ := step_it8 a.preset mt7 st8 e.base hbt7 hvt7' hst8_pl hIm0 hst8_pc
  obtain ⟨st9, hst9_def⟩ : ∃ st9, st9 = cpuStep st8 it8 := ⟨_, rfl⟩
  have hvt8' : StateAgrees e.canRead mt8 st9 := by rw [hst9_def, cpuStep_it8]; exact hvt8
  have hst9_pc : st9.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 34) := by
    rw [hst9_def, cpuStep_it8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst9_mem : st9.mem = mem2 := by rw [hst9_def, cpuStep_it8, cpuPut_mem, cpuAdvance_mem, hst8_mem]
  have hst9_pl : CodePlaced a.preset e.base st9.mem := by rw [hst9_mem, ← hst8_mem]; exact hst8_pl
  have hst9_10 : st9.reg 10#5 = 0#64 := by rw [hst9_def, cpuStep_it8, cpuPut_reg_eq _ (by decide)]
  have hst9_1 : st9.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst8_1
  have hst9_2 : st9.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst8_2
  have hst9_pr : ∀ r ∈ lp64dPreservedRegs, st9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, hne10, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hst9_def, cpuStep_it8, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]; exact hst8_pr r hr
  -- Tail 9: c.jr ra
  obtain ⟨mf, hst9, _hbf, hvf⟩ :=
    step_it9 a.preset mt8 st9 e.base hbt8 hvt8' hst9_pl hIm0 hst9_pc (by rw [hst9_1]; exact hAdm.raEven)
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep st9 it9 := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  let tailEvs : List Event := [
    ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid it0, none⟩,
    ⟨st1.pc, st1.reg 2#5, dataAccessesAt st1 it1, none⟩,
    ⟨st2.pc, st2.reg 2#5, dataAccessesAt st2 it2, none⟩,
    ⟨st3.pc, st3.reg 2#5, dataAccessesAt st3 it3, none⟩,
    ⟨st4.pc, st4.reg 2#5, dataAccessesAt st4 it4, none⟩,
    ⟨st5.pc, st5.reg 2#5, dataAccessesAt st5 it5, none⟩,
    ⟨st6.pc, st6.reg 2#5, dataAccessesAt st6 it6, none⟩,
    ⟨st7.pc, st7.reg 2#5, dataAccessesAt st7 it7, none⟩,
    ⟨st8.pc, st8.reg 2#5, dataAccessesAt st8 it8, none⟩,
    ⟨st9.pc, st9.reg 2#5, dataAccessesAt st9 it9, none⟩
  ]
  have hTailWalk : SailWalk e.canRead mMid sMid mf f tailEvs :=
    .step rfl hst0 hst1_def hv_t1
      (.step rfl hst1 hst2_def hvt1'
        (.step rfl hst2 hst3_def hv_t3
          (.step rfl hst3 hst4_def hvt3'
            (.step rfl hst4 hst5_def hvt4'
              (.step rfl hst5 hst6_def hvt5'
                (.step rfl hst6 hst7_def hvt6'
                  (.step rfl hst7 hst8_def hvt7'
                    (.step rfl hst8 hst9_def hvt8'
                      (.last rfl hst9 hf_def hvf)))))))))
  let evs := pfxEvs ++ tailEvs
  have hWalk : SailWalk e.canRead e.sail e.cpu mf f evs := hPfxWalk mf f tailEvs hTailWalk
  have hExec : e.execRun e.sail e.cpu mf f evs := hExecRun ▸ hWalk
  have hStat : (f.reg 10#5).toNat = Status.OK := by
    rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; change (st9.reg 10#5).toNat = Status.OK; rw [hst9_10]; rfl
  have hMemF : f.mem = mem2 := by rw [hf_def, cpuStep_it9]; exact hst9_mem
  have hHold : HoldsBytes f.mem a.out (randaoMixBytes m a) := by
    intro i
    have hi : i.val < 32 := by rw [← randaoMixBytes_size m a]; exact i.isLt
    have hOutAddrLt : ∀ k < 32, (addr (a.out + k)).toNat = a.out + k := fun k hk => by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOFits; omega : a.out + k < 2 ^ 64)]
    have hr : (randaoMixBytes m a)[i] = byteAt m (src + i.val) :=
      randaoMixBytes_get m a ⟨i.val, hi⟩
    rw [hMemF, hr]
    simp only [byteAt]
    apply congrArg UInt8.ofBitVec
    by_cases h8 : i.val < 8
    · have hnw8 : ¬Within (a.out + 8) 8 (addr (a.out + i.val)) := by
        unfold Within; rw [hOutAddrLt i.val hi]; omega
      have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
        unfold Within; rw [hOutAddrLt i.val hi]; omega
      have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
        unfold Within; rw [hOutAddrLt i.val hi]; omega
      dsimp only [mem2, mem2a, mem1, mem1a]
      rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 _ hnw24,
        store64Mem_outside _ (a.out + 16) v2 hOutFit16 _ hnw16,
        store64Mem_outside _ (a.out + 8) v1 hOutFit8 _ hnw8,
        store64Mem_byte m a.out v0 hOutFit0 i.val h8]
      exact read64Mem_extractLsb_byte m src hsrc_fit0 i.val h8
    · by_cases h16 : i.val < 16
      · have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
          unfold Within; rw [hOutAddrLt i.val hi]; omega
        have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          unfold Within; rw [hOutAddrLt i.val hi]; omega
        dsimp only [mem2, mem2a, mem1]
        rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 _ hnw24,
          store64Mem_outside _ (a.out + 16) v2 hOutFit16 _ hnw16,
          show a.out + i.val = (a.out + 8) + (i.val - 8) by omega,
          store64Mem_byte mem1a (a.out + 8) v1 hOutFit8 (i.val - 8) (by omega),
          show src + i.val = (src + 8) + (i.val - 8) by omega]
        exact read64Mem_extractLsb_byte m (src + 8) hsrc_fit8 (i.val - 8) (by omega)
      · by_cases h24 : i.val < 24
        · have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
            unfold Within; rw [hOutAddrLt i.val hi]; omega
          dsimp only [mem2, mem2a]
          rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 _ hnw24,
            show a.out + i.val = (a.out + 16) + (i.val - 16) by omega,
            store64Mem_byte mem1 (a.out + 16) v2 hOutFit16 (i.val - 16) (by omega),
            show src + i.val = (src + 16) + (i.val - 16) by omega]
          exact read64Mem_extractLsb_byte m (src + 16) hsrc_fit16 (i.val - 16) (by omega)
        · dsimp only [mem2]
          rw [show a.out + i.val = (a.out + 24) + (i.val - 24) by omega,
            store64Mem_byte mem2a (a.out + 24) v3 hOutFit24 (i.val - 24) (by omega),
            show src + i.val = (src + 24) + (i.val - 24) by omega]
          exact read64Mem_extractLsb_byte m (src + 24) hsrc_fit24 (i.val - 24) (by omega)
  have hUnch : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem p = m p := by
    intro p hnw _
    have hnw' : ¬Within a.out 32 p := hnw
    have hnw0 : ¬Within a.out 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    have hnw8 : ¬Within (a.out + 8) 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    have hnw16 : ¬Within (a.out + 16) 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    have hnw24 : ¬Within (a.out + 24) 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    rw [hMemF]
    dsimp only [mem2, mem2a, mem1, mem1a]
    rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 p hnw24,
      store64Mem_outside _ (a.out + 16) v2 hOutFit16 p hnw16,
      store64Mem_outside _ (a.out + 8) v1 hOutFit8 p hnw8,
      store64Mem_outside _ a.out v0 hOutFit0 p hnw0]
  have hRet : Returned e ⟨mf, f⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hf_def, cpuStep_it9]
      change st9.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hst9_1]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; exact hst9_pr r hr
  have hdat0 : dataAccessesAt sMid it0 = [⟨false, addr src, 8⟩] := by
    simp [dataAccessesAt, it0, hMid14']
  have hdat1 : dataAccessesAt st1 it1 = [⟨false, addr (src + 8), 8⟩] := by
    simp [dataAccessesAt, it1, hst1_14, hsrcAddr8]
  have hdat2 : dataAccessesAt st2 it2 = [⟨true, addr a.out, 8⟩] := by
    simp [dataAccessesAt, it2, hst2_12]
  have hdat3 : dataAccessesAt st3 it3 = [⟨true, addr (a.out + 8), 8⟩] := by
    simp [dataAccessesAt, it3, hst3_12, houtAddr8]
  have hdat4 : dataAccessesAt st4 it4 = [⟨false, addr (src + 16), 8⟩] := by
    simp [dataAccessesAt, it4, hst4_14, hsrcAddr16]
  have hdat5 : dataAccessesAt st5 it5 = [⟨false, addr (src + 24), 8⟩] := by
    simp [dataAccessesAt, it5, hst5_14, hsrcAddr24]
  have hdat6 : dataAccessesAt st6 it6 = [⟨true, addr (a.out + 16), 8⟩] := by
    simp [dataAccessesAt, it6, hst6_12, houtAddr16]
  have hdat7 : dataAccessesAt st7 it7 = [⟨true, addr (a.out + 24), 8⟩] := by
    simp [dataAccessesAt, it7, hst7_12, houtAddr24]
  have hdat8 : dataAccessesAt st8 it8 = [] := rfl
  have hdat9 : dataAccessesAt st9 it9 = [] := rfl
  have hTailReads : Contract.dataBytes e false tailEvs =
      ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    rw [dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp only [tailEvs, hdat0, hdat1, hdat2, hdat3, hdat4, hdat5, hdat6, hdat7,
      hdat8, hdat9, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp [DataAccess.addresses, List.append_assoc]
  have hReadsEq : (Contract.project e f evs).reads =
      ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e false (pfxEvs ++ tailEvs) = _
    rw [dataBytes_append, hpfxRd, hTailReads]
    simp only [← List.filter_append, List.append_assoc]
  have hTailWrites : Contract.dataBytes e true tailEvs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    rw [dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp only [tailEvs, hdat0, hdat1, hdat2, hdat3, hdat4, hdat5, hdat6, hdat7,
      hdat8, hdat9, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp [DataAccess.addresses, List.append_assoc]
  have hWritesEq : (Contract.project e f evs).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e true (pfxEvs ++ tailEvs) = _
    rw [dataBytes_append, hpfxWr, List.nil_append, hTailWrites]
  have hCallsEq : (Contract.project e f evs).calls = [] := by
    change Contract.calls e (pfxEvs ++ tailEvs) = []
    rw [calls_append, hpfxCl]; simp [Contract.calls, tailEvs]
  have hStackEq : (Contract.project e f evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    dsimp only [evs] at hev
    rcases List.mem_append.mp hev with hmp | hmt
    · exact hpfxSp ev hmp
    · simp only [tailEvs, List.mem_cons, List.not_mem_nil, or_false] at hmt
      rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hMid2 | exact hst1_2 | exact hst2_2 | exact hst3_2 | exact hst4_2 |
          exact hst5_2 | exact hst6_2 | exact hst7_2 | exact hst8_2 | exact hst9_2
  have hLenEq : (Contract.project e f evs).steps = stepBound m a := by
    change (pfxEvs ++ tailEvs).length = stepBound m a
    rw [List.length_append, hpfxLen]
    cases hp : a.preset <;> simp [hp, stepBound, tailEvs]
  have shape : evs = footprint e.base (e.cpu.reg 2#5) a (u64At m a.epoch) := by
    simp only [src,evs,footprint,hpfxEq,tailEvs,hMidPc,hMid2,hdat0,
      hst1_pc,hst1_2,hdat1,
      hst2_pc,hst2_2,hdat2,
      hst3_pc,hst3_2,hdat3,
      hst4_pc,hst4_2,hdat4,
      hst5_pc,hst5_2,hdat5,
      hst6_pc,hst6_2,hdat6,
      hst7_pc,hst7_2,hdat7,
      hst8_pc,hst8_2,hdat8,
      hst9_pc,hst9_2,hdat9]
  refine ⟨mf, f, evs, hExec, ?_, hRet, shape, hReadsEq, hWritesEq, hCallsEq, rfl, hLenEq⟩
  refine
    { result := ⟨hStat, hHold⟩
      writes := fun p hp => by
        rw [hWritesEq] at hp
        simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
        · exact Or.inl (by rw [addr_add_nat a.out j (by unfold Fits at hOFits; omega)]; exact hOutWrite j (by omega))
        · exact Or.inl (by rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega), show a.out + 8 + j = a.out + (8 + j) by omega]; exact hOutWrite (8 + j) (by omega))
        · exact Or.inl (by rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega), show a.out + 16 + j = a.out + (16 + j) by omega]; exact hOutWrite (16 + j) (by omega))
        · exact Or.inl (by rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega), show a.out + 24 + j = a.out + (24 + j) by omega]; exact hOutWrite (24 + j) (by omega))
      reads := fun p hp => by
        rw [hReadsEq] at hp
        simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
        · exact Or.inl (Or.inr (by simpa using addr_within_sub _hEFits (off := 0) (by omega) hj))
        · exact Or.inl (by rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]; exact hSrcRead j (by omega))
        · exact Or.inl (by rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]; exact hSrcRead (8 + j) (by omega))
        · exact Or.inl (by rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]; exact hSrcRead (16 + j) (by omega))
        · exact Or.inl (by rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]; exact hSrcRead (24 + j) (by omega))
      unchanged := fun p hnw _ hns => hUnch p hnw hns
      rollback := fun _ p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCallsEq] at hc; simp at hc
      stack := by rw [hStackEq]; exact Nat.zero_le _
      steps := by rw [hLenEq]; exact Nat.le_refl _
      effects := rfl }

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hImg, hAdm⟩
  obtain ⟨mf, f, evs, hExec, hGuar, hRet, _⟩ := eval_fn e m a hent hImg hAdm
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hExec, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  rw [hImg.2.2.2.2.2.2] at hExec hExec'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hExec hExec'
  exact ⟨hGuar, hRet⟩

theorem pairedEvents {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {u v : SailMachine} {s t : CPU} {l k : List Event}
    (he : spec.entry m a) (hf : spec.entry n a)
    (ha : machine.admissible e m a) (hb : machine.admissible d n a)
    (base : e.base = d.base) (sp : e.cpu.reg 2#5 = d.cpu.reg 2#5)
    (ep : u64At m a.epoch = u64At n a.epoch)
    (x : SailWalk e.canRead e.sail e.cpu u s l)
    (y : SailWalk d.canRead d.sail d.cpu v t k) : l = k := by
  obtain ⟨_,_,_,w,_,_,p,_⟩ := eval_fn e m a he ha.1 ha.2
  obtain ⟨_,_,_,w',_,_,q,_⟩ := eval_fn d n a hf hb.1 hb.2
  rw [ha.1.2.2.2.2.2.2] at w
  rw [hb.1.2.2.2.2.2.2] at w'
  rw [(SailWalk.unique x w).2.2,(SailWalk.unique y w').2.2,p,q,base,sp,ep]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub hsame hex1 hex2
  obtain ⟨mf1, f1', evs1', hEx1', _, _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hImg1 hAdm1
  obtain ⟨mf2, f2', evs2', hEx2', _, _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hImg2 hAdm2
  rcases hex1 with ⟨evs1, hEx1, rfl⟩
  rcases hex2 with ⟨evs2, hEx2, rfl⟩
  rw [hImg1.2.2.2.2.2.2] at hEx1 hEx1'
  rw [hImg2.2.2.2.2.2.2] at hEx2 hEx2'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx1' hEx1
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx2' hEx2
  have hpf := pubFilter_eq hpub
  have heq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    have hbytes : ∀ j < 8, byteAt m₁ (a.epoch + j) = byteAt m₂ (a.epoch + j) := fun j hj => by
      have hp_pub : spec.readable m₁ a (addr (a.epoch + j)) := Or.inr (by
        change entry m₁ a at hent1; unfold entry Fits at hent1
        have hlt : a.epoch + j < 2 ^ 64 := by omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
      have hm := hsame _ hp_pub id
      simp only [byteAt]; rw [hm]
    simp only [u64At, readLE]
    have b0 := hbytes 0 (by omega); simp only [Nat.add_zero] at b0; have b1 := hbytes 1 (by omega)
    have b2 := hbytes 2 (by omega); have b3 := hbytes 3 (by omega)
    have b4 := hbytes 4 (by omega); have b5 := hbytes 5 (by omega)
    have b6 := hbytes 6 (by omega); have b7 := hbytes 7 (by omega)
    simp only [b0, b1, b2, b3, b4, b5, b6, b7]
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, hstp1.trans hstp2.symm⟩
  · rw [hrds1, hrds2, hpf, heq]
  · rw [hwrs1, hwrs2, hpf]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80030000, 0x80040000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80021be8) ||
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) ||
      (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040020)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040020)
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103a then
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
  insertZeros (insertZeros (insertZeros (insertZeros (insertCode {} 0x80001000 58) 0x8000103a 2)
    0x80010000 0x11be8) 0x80030000 8) 0x80040000 32

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (rawByte .minimal (k - base)) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((hCode | hState) | hEpoch) | hOut
  · have h4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32) := by omega
    have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    have h2 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x11be8) := by omega
    by_cases h58 : p.toNat < 0x8000103a
    · have h1 : ¬(0x8000103a ≤ p.toNat ∧ p.toNat < 0x8000103a + 2) := by omega
      have h0 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 58 := by omega
      simp only [h4, h3, h2, h1, h0, and_self, ↓reduceIte]
      dsimp only [wRefMem]
      simp only [hCode.1, h58, and_self, ↓reduceDIte]
    · have h1 : 0x8000103a ≤ p.toNat ∧ p.toNat < 0x8000103a + 2 := by omega
      simp only [h4, h3, h2, h1, and_self, ↓reduceIte]
      dsimp only [wRefMem]
      simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103a) by omega, ↓reduceDIte]
  · have h4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32) := by omega
    have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    have h2 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x11be8 := hState
    simp only [h4, h3, h2, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103a) by omega, ↓reduceDIte]
  · have h4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32) := by omega
    have h3 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 := hEpoch
    simp only [h4, h3, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103a) by omega, ↓reduceDIte]
  · have h4 : 0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32 := hOut
    simp only [h4, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103a) by omega, ↓reduceDIte]

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.epoch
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
    textBytes := 58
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
  · refine ⟨by decide, by simp [Fits, beaconStateMinBytes, Witness.wArgs], by decide,
      by simp [Fits, Witness.wArgs], by decide, by simp [Fits, Witness.wArgs],
      by simp [Apart, Witness.wArgs, beaconStateMinBytes],
      by simp [Apart, Witness.wArgs]⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨Witness.wSail_board, fun q hq => by
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow
          omega⟩
        view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = rawByte .minimal i
          have hhi : i < 58 := hi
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
          simp only [Within, Witness.wBase, fetchTextBytes,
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
          | n + 3 => exfalso; revert hi; simp [argsList]
        argFit := fun x hx => by
          simp only [argsList, Witness.wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        dataApart := fun p hw hi => by
          change Within Witness.wArgs.out 32 p at hw
          simp only [Within, Contract.image, Witness.wEnv, Witness.wBase, Witness.wArgs,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hw hi
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        readPerm := fun p hp => by
          change Within Witness.wArgs.state (beaconStateMinBytes Witness.wArgs.preset) p ∨
            Within Witness.wArgs.epoch 8 p at hp
          simp only [Within, Witness.wArgs, beaconStateMinBytes] at hp
          change Witness.wCanRead p 1 = true
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq]; omega
        writePerm := fun p hp => by
          change Within Witness.wArgs.out 32 p at hp
          simp only [Within, Witness.wArgs] at hp
          change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
          simp only [Witness.wCanRead, Witness.wCanWrite, Bool.or_eq_true, decide_eq_true_eq]; omega }

end Lantern.RISCV64.lantern_get_randao_mix
